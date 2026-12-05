'use strict';

const fs = require('fs');
const os = require('os');
const path = require('path');
const readline = require('readline');

const VERSION = '1.1.1';

const STATE_DIR = process.env.AICODE_DATA_DIR
  || path.join(os.homedir(), '.aicode-plugin-data', 'plan-first');
const CONFIG_FILE = path.join(STATE_DIR, 'config.json');
const LOG_FILE = path.join(STATE_DIR, 'decisions.jsonl');

const DEFAULT_CONFIG = {
  enabled: true,
  guardedTools: ['writeFile', 'editFile', 'Bash', 'terminal', 'Shizuku'],
  allowReadOnly: true,
  approvalWaitSeconds: 90,
  exemptRuns: false,
  requireSpec: true,
};

const READ_ONLY_TOOLS = new Set([
  'readFile', 'list', 'search', 'viewImage', 'websearch', 'webfetch',
  'loadSkill', 'todo', 'askUserQuestion', 'memory', 'planMode', 'manageMcp',
  'generateImage', 'sendFile', 'browser', 'task',
]);

const APPROVE_HANDLER = 'ui.approve';
const REJECT_HANDLER = 'ui.reject';
const SPEC_HANDLER = 'ui.confirm_spec';

let config = loadConfig();
const log = [];

const runState = {
  runId: null,
  specConfirmed: false,
  specConfirmedAt: null,
  specText: '',
  approved: false,
  approvedAt: null,
  summary: '',
  pending: null,
  specPending: null,
};

const hostCalls = new Map();
let hostCallSeq = 0;

function ensureDir(dir) {
  try {
    fs.mkdirSync(dir, { recursive: true });
  } catch {
    /* 只读环境下降级为内存状态 */
  }
}

function loadConfig() {
  ensureDir(STATE_DIR);
  try {
    return normalizeConfig(JSON.parse(fs.readFileSync(CONFIG_FILE, 'utf8')));
  } catch {
    return { ...DEFAULT_CONFIG };
  }
}

function normalizeConfig(input) {
  const next = { ...DEFAULT_CONFIG };
  if (!input || typeof input !== 'object') return next;
  if (typeof input.enabled === 'boolean') next.enabled = input.enabled;
  if (typeof input.allowReadOnly === 'boolean') next.allowReadOnly = input.allowReadOnly;
  if (typeof input.exemptRuns === 'boolean') next.exemptRuns = input.exemptRuns;
  if (typeof input.requireSpec === 'boolean') next.requireSpec = input.requireSpec;
  if (Array.isArray(input.guardedTools)) {
    const list = input.guardedTools
      .filter((item) => typeof item === 'string' && item.trim())
      .map((item) => item.trim());
    if (list.length) next.guardedTools = list;
  }
  const wait = Number(input.approvalWaitSeconds);
  if (Number.isFinite(wait)) {
    next.approvalWaitSeconds = Math.min(100, Math.max(5, Math.round(wait)));
  }
  return next;
}

function saveConfig() {
  ensureDir(STATE_DIR);
  const body = JSON.stringify(config, null, 2);
  const tmp = `${CONFIG_FILE}.tmp`;
  try {
    fs.writeFileSync(tmp, body, 'utf8');
    fs.renameSync(tmp, CONFIG_FILE);
  } catch {
    try {
      fs.writeFileSync(CONFIG_FILE, body, 'utf8');
    } catch {
      /* 落盘失败时保留内存配置 */
    }
  }
}

function record(entry) {
  const line = { at: new Date().toISOString(), ...entry };
  log.unshift(line);
  if (log.length > 50) log.length = 50;
  try {
    ensureDir(STATE_DIR);
    fs.appendFileSync(LOG_FILE, `${JSON.stringify(line)}\n`, 'utf8');
  } catch {
    /* 日志写不进去不影响拦截 */
  }
}

function send(message) {
  process.stdout.write(`${JSON.stringify(message)}\n`);
}

function hostCall(method, params, timeoutMs) {
  const id = `host-${++hostCallSeq}`;
  return new Promise((resolve, reject) => {
    const timer = setTimeout(() => {
      hostCalls.delete(id);
      reject(new Error(`${method} 超时`));
    }, timeoutMs || 15000);
    hostCalls.set(id, {
      resolve: (value) => { clearTimeout(timer); resolve(value); },
      reject: (error) => { clearTimeout(timer); reject(error); },
    });
    send({ jsonrpc: '2.0', id, method, params: params || {} });
  });
}

function toolName(payload) {
  return payload && typeof payload.toolName === 'string' ? payload.toolName : '';
}

function isGuarded(name) {
  if (!name) return false;
  if (config.allowReadOnly && READ_ONLY_TOOLS.has(name)) return false;
  return config.guardedTools.includes(name);
}

function settlePending(result) {
  const pending = runState.pending;
  if (!pending) return false;
  runState.pending = null;
  clearTimeout(pending.timer);
  pending.resolve(result);
  return true;
}

function settleSpecPending(result) {
  const pending = runState.specPending;
  if (!pending) return false;
  runState.specPending = null;
  clearTimeout(pending.timer);
  pending.resolve(result);
  return true;
}

function resetRun(runId, reason) {
  settlePending({ status: 'timeout', reason: '新一轮对话开始，批准状态已复位' });
  settleSpecPending({ status: 'timeout', reason: '新一轮对话开始，需求文案状态已复位' });
  runState.runId = runId || null;
  runState.specConfirmed = false;
  runState.specConfirmedAt = null;
  runState.specText = '';
  runState.approved = false;
  runState.approvedAt = null;
  runState.summary = '';
  if (reason) record({ kind: 'reset', runId: runState.runId, reason });
}

function confirmSpecCurrent(specText) {
  runState.specConfirmed = true;
  runState.specConfirmedAt = new Date().toISOString();
  if (specText) runState.specText = specText;
  record({ kind: 'spec-confirm', runId: runState.runId, summary: runState.specText.slice(0, 80) });
}

function approveCurrent(summary) {
  runState.approved = true;
  runState.approvedAt = new Date().toISOString();
  runState.summary = summary || runState.summary;
  record({ kind: 'approve', runId: runState.runId, summary: runState.summary });
}

function tipText(summary, detail) {
  const head = summary || '等待批准';
  const body = detail || '同意后本轮才会放行写文件与执行命令。';
  return { title: head.slice(0, 80), text: body.slice(0, 500) };
}

async function requestApproval(args) {
  const summary = String(args.summary || '').trim().slice(0, 80);
  const detail = String(args.detail || '').trim().slice(0, 500);
  if (!summary) throw new Error('summary 不能为空');
  if (!config.enabled) return { status: 'approved', note: '闸门已关闭，直接放行' };
  if (config.requireSpec && !runState.specConfirmed) {
    return {
      status: 'spec-required',
      hint: '需求文案尚未确认。先写清「我以为你要什么」并用 askUserQuestion 问全不确定处，'
        + '定稿后调用 confirm_spec，用户确认后再请求方案批准。',
    };
  }
  if (runState.approved) {
    return { status: 'approved', note: '本轮已批准', summary: runState.summary };
  }

  settlePending({ status: 'rejected', reason: '新的批准请求覆盖了上一个' });

  const waitSeconds = Math.min(
    100,
    Math.max(5, Number(args.waitSeconds) || config.approvalWaitSeconds),
  );
  const { title, text } = tipText(summary, detail);

  record({ kind: 'ask', runId: runState.runId, summary, waitSeconds });

  const verdict = new Promise((resolve) => {
    const timer = setTimeout(() => {
      if (runState.pending && runState.pending.timer === timer) {
        runState.pending = null;
        record({ kind: 'timeout', runId: runState.runId, summary });
        resolve({
          status: 'timeout',
          summary,
          hint: '用户未在时限内回应。保持方案等待，不要擅自执行；可再次调用本工具重新发起。',
        });
      }
    }, waitSeconds * 1000);
    runState.pending = { timer, summary, resolve };
  });

  try {
    await hostCall('host.tip', {
      title,
      text,
      action: { label: '同意', handler: APPROVE_HANDLER },
    });
    await hostCall('host.notify', { title: '等待批准', body: title, key: 'plan-first-ask' });
  } catch (error) {
    record({ kind: 'tip-failed', message: String(error && error.message) });
  }

  return verdict;
}

async function confirmSpec(args) {
  const spec = String(args.spec || '').trim();
  const summary = String(args.summary || '').trim().slice(0, 80);
  if (!spec) throw new Error('spec 不能为空');
  if (spec.length > 4000) throw new Error('spec 超过 4000 字，请精简');
  if (!config.enabled) return { status: 'confirmed', note: '闸门已关闭，直接放行' };
  if (!config.requireSpec) return { status: 'confirmed', note: '未启用文案闸门' };
  if (runState.specConfirmed) {
    return { status: 'confirmed', note: '本轮文案已确认', spec: runState.specText };
  }

  settleSpecPending({ status: 'rejected', reason: '新的文案定稿覆盖了上一个' });
  runState.specText = spec;

  const waitSeconds = Math.min(
    100,
    Math.max(5, Number(args.waitSeconds) || config.approvalWaitSeconds),
  );
  const title = (summary || spec.split('\n')[0] || '需求文案待确认').slice(0, 80);
  const text = spec.slice(0, 500);

  record({ kind: 'spec-ask', runId: runState.runId, summary: title, waitSeconds });

  const verdict = new Promise((resolve) => {
    const timer = setTimeout(() => {
      if (runState.specPending && runState.specPending.timer === timer) {
        runState.specPending = null;
        record({ kind: 'spec-timeout', runId: runState.runId, summary: title });
        resolve({
          status: 'timeout',
          spec,
          hint: '用户未在时限内确认文案。保持等待，不要开始写方案或改代码；可再次调用 confirm_spec 重新发起。',
        });
      }
    }, waitSeconds * 1000);
    runState.specPending = { timer, summary: title, resolve };
  });

  try {
    await hostCall('host.tip', {
      title: `需求文案：${title}`.slice(0, 80),
      text,
      action: { label: '确认文案', handler: SPEC_HANDLER },
    });
    await hostCall('host.notify', { title: '等待确认需求文案', body: title, key: 'plan-first-spec' });
  } catch (error) {
    record({ kind: 'tip-failed', message: String(error && error.message) });
  }

  return verdict;
}

const handlers = {
  'hooks.boot': () => {
    config = loadConfig();
    resetRun(null, 'boot');
    return { logs: [`plan-first ${VERSION} 就绪，闸门${config.enabled ? '开启' : '关闭'}`] };
  },

  'hooks.reset': (payload) => {
    config = loadConfig();
    resetRun(payload && payload.runId, 'run started');
    return {};
  },

  'hooks.gate': (payload) => {
    const name = toolName(payload);
    const args = payload ? payload.arguments : undefined;
    if (!config.enabled || config.exemptRuns) return { arguments: args };
    if (!isGuarded(name)) return { arguments: args };
    if (runState.approved) return { arguments: args };

    if (config.requireSpec && !runState.specConfirmed) {
      record({ kind: 'deny-spec', runId: payload && payload.runId, tool: name });
      return {
        decision: 'deny',
        reason: [
          `【需求文案未确认】${name} 被拦截。`,
          '先用一段文案写清「我以为你要什么」（需求理解、输入、输出、边界），',
          '不确定的地方用 askUserQuestion 一次问全，',
          '定稿后调用 confirm_spec 请求确认，用户点确认后再出方案。',
        ].join(''),
        logs: [`拦截 ${name}（文案未确认）`],
      };
    }

    record({ kind: 'deny', runId: payload && payload.runId, tool: name });
    return {
      decision: 'deny',
      reason: [
        `【先问后做】本轮尚未批准，${name} 被拦截。`,
        '请先输出方案（目标 / 改动范围 / 验证方式），',
        '缺细节用 askUserQuestion 一次问全，',
        '再调用 request_approval 请求批准，用户同意后重试本工具。',
      ].join(''),
      logs: [`拦截 ${name}`],
    };
  },

  'tools.request_approval': (args) => requestApproval(args || {}),

  'tools.confirm_spec': (args) => confirmSpec(args || {}),

  'tools.status': (args) => ({
    version: VERSION,
    enabled: config.enabled,
    exemptRuns: config.exemptRuns,
    requireSpec: config.requireSpec,
    guardedTools: config.guardedTools,
    runId: runState.runId,
    specConfirmed: runState.specConfirmed,
    specConfirmedAt: runState.specConfirmedAt,
    specText: runState.specText,
    approved: runState.approved,
    approvedAt: runState.approvedAt,
    summary: runState.summary,
    waiting: Boolean(runState.pending),
    specWaiting: Boolean(runState.specPending),
    decisions: args && args.verbose ? log.slice(0, 20) : log.slice(0, 5),
  }),

  'ui.status': () => ({
    ok: true,
    version: VERSION,
    config,
    runId: runState.runId,
    specConfirmed: runState.specConfirmed,
    specText: runState.specText,
    approved: runState.approved,
    waiting: Boolean(runState.pending),
    specWaiting: Boolean(runState.specPending),
    pendingSummary: runState.pending ? runState.pending.summary : '',
    specSummary: runState.specPending ? runState.specPending.summary : '',
    decisions: log.slice(0, 20),
  }),

  'ui.config.save': (args) => {
    config = normalizeConfig(args && args.config);
    saveConfig();
    record({ kind: 'config', enabled: config.enabled });
    return { ok: true, config };
  },

  'ui.confirm_spec': () => {
    const pending = runState.specPending;
    const spec = runState.specText;
    settleSpecPending({ status: 'confirmed', spec });
    confirmSpecCurrent(spec);
    return { message: '需求文案已确认，可以出方案' };
  },

  'ui.approve': () => {
    const pending = runState.pending;
    const summary = pending ? pending.summary : runState.summary;
    settlePending({ status: 'approved', summary });
    approveCurrent(summary);
    return { message: '已批准，本轮放行' };
  },

  'ui.reject': () => {
    const pending = runState.pending;
    const summary = pending ? pending.summary : runState.summary;
    settlePending({ status: 'rejected', summary });
    record({ kind: 'reject', runId: runState.runId, summary });
    return { message: '已驳回，本轮继续拦截' };
  },

  'ui.exempt.toggle': (args) => {
    config.exemptRuns = Boolean(args && args.value);
    saveConfig();
    record({ kind: 'exempt', value: config.exemptRuns });
    return { ok: true, exemptRuns: config.exemptRuns };
  },
};

function handleHostResponse(message) {
  const entry = hostCalls.get(message.id);
  if (!entry) return false;
  hostCalls.delete(message.id);
  if (message.error) {
    entry.reject(new Error(message.error.message || 'host 调用失败'));
  } else {
    entry.resolve(message.result);
  }
  return true;
}

function handleRequest(id, method, params) {
  if (method !== 'tool.invoke' && method !== 'hook.invoke' && method !== 'ui.invoke') {
    send({ jsonrpc: '2.0', id, error: { code: 'METHOD_UNKNOWN', message: method } });
    return;
  }
  const handler = handlers[params.handler];
  if (typeof handler !== 'function') {
    send({ jsonrpc: '2.0', id, error: { code: 'HANDLER_NOT_FOUND', message: params.handler } });
    return;
  }
  Promise.resolve()
    .then(() => handler(params.args || {}))
    .then((result) => send({ jsonrpc: '2.0', id, result: result === undefined ? null : result }))
    .catch((error) => send({
      jsonrpc: '2.0',
      id,
      error: { code: 'PLUGIN_ERROR', message: String((error && error.message) || error) },
    }));
}

process.stdin.on('end', () => { process.exitCode = 0; });
process.stdin.on('close', () => { process.exitCode = 0; });

readline.createInterface({ input: process.stdin }).on('line', (line) => {
  if (!line.trim()) return;
  let message;
  try {
    message = JSON.parse(line);
  } catch {
    return;
  }
  if (message.id !== undefined && !message.method) {
    handleHostResponse(message);
    return;
  }
  if (message.method && message.id !== undefined) {
    handleRequest(message.id, message.method, message.params || {});
  }
});
