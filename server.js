'use strict';
/*
 * 阿瓦隆联机版服务端
 * 零依赖：只用 Node 内置模块。启动：node server.js（端口取环境变量 PORT，默认 3000）
 * 通信：动作走 POST /api/...，状态推送走 SSE（GET /api/events?room=&token=）
 * 服务端权威状态；推给每个玩家的状态都单独计算，身份/夜晚信息只发给本人。
 */
const http = require('http');
const fs = require('fs');
const path = require('path');
const crypto = require('crypto');

const PORT = process.env.PORT || 3000;
const HOST = '0.0.0.0';
const DIR = __dirname;

// ---------- 游戏常量 ----------
// 身份配置（按人数）
const ROLE_SETS = {
  5:  ['merlin', 'percival', 'loyal', 'morgana', 'assassin'],
  6:  ['merlin', 'percival', 'loyal', 'loyal', 'morgana', 'assassin'],
  7:  ['merlin', 'percival', 'loyal', 'loyal', 'morgana', 'assassin', 'oberon'],
  8:  ['merlin', 'percival', 'loyal', 'loyal', 'loyal', 'morgana', 'assassin', 'minion'],
  9:  ['merlin', 'percival', 'loyal', 'loyal', 'loyal', 'loyal', 'morgana', 'assassin', 'mordred'],
  10: ['merlin', 'percival', 'loyal', 'loyal', 'loyal', 'loyal', 'morgana', 'assassin', 'mordred', 'oberon'],
};
const EVIL = new Set(['morgana', 'assassin', 'mordred', 'minion', 'oberon']);
// 房间设置默认值：局内打字、湖中仙女、派西维尔+莫甘娜、奥伯伦、莫德雷德全开；仆从默认关
const DEFAULT_SETTINGS = { chat: true, lady: true, percivalMorgana: true, oberon: true, mordred: true, servant: false };
const SETTING_KEYS = Object.keys(DEFAULT_SETTINGS);
const IDENTITY_SETTING_KEYS = SETTING_KEYS.filter((k) => k !== 'chat');
// 按设置生成身份配置（好/坏人数不变，关掉的特殊身份用忠臣/爪牙补位）
function buildRoleSet(n, settings) {
  const roles = ROLE_SETS[n].map((role) => {
    if (!settings.percivalMorgana && role === 'percival') return 'loyal';
    if (!settings.percivalMorgana && role === 'morgana') return 'minion';
    if (!settings.oberon && role === 'oberon') return 'minion';
    if (!settings.mordred && role === 'mordred') return 'minion';
    return role;
  });
  // 仆从开启：把一个忠臣名额换成仆从（好人阵营，但梅林看他像坏人）
  if (settings.servant) {
    const i = roles.indexOf('loyal');
    if (i >= 0) roles[i] = 'servant';
  }
  return roles;
}
// 每轮任务人数（第 1–5 轮）
const QUEST_SIZES = {
  5: [2, 3, 2, 3, 3],
  6: [2, 3, 4, 3, 4],
  7: [2, 3, 3, 4, 4],
  8: [3, 4, 4, 5, 5],
  9: [3, 4, 4, 5, 5],
  10: [3, 4, 4, 5, 5],
};
// 房间号字符集（避开易混淆的 I/O/0/1）
const CODE_CHARS = 'ABCDEFGHJKLMNPQRSTUVWXYZ23456789';
const CODE_LEN = 5;
// 轮流发言每人秒数
const SPEAK_SECONDS = 60;

// ---------- 工具 ----------
function shuffle(arr) {
  const a = arr.slice();
  for (let i = a.length - 1; i > 0; i--) {
    const j = crypto.randomInt(i + 1);
    [a[i], a[j]] = [a[j], a[i]];
  }
  return a;
}
function newId() { return crypto.randomBytes(8).toString('hex'); }
function newToken() { return crypto.randomBytes(24).toString('hex'); }
function cleanName(name) {
  if (typeof name !== 'string') return null;
  const n = name.trim();
  if (!n || [...n].length > 12) return null;
  return n;
}
// 房间密码：4–12 位数字/字母；空值表示无密码。原文只存服务端内存，绝不下发。
function parseRoomPassword(value) {
  if (value === undefined || value === null || value === '') return { password: null };
  if (typeof value !== 'string' || !/^[A-Za-z0-9]{4,12}$/.test(value)) {
    return { error: '房间密码需为 4–12 位数字或字母' };
  }
  return { password: value };
}

// ---------- 房间状态 ----------
const rooms = new Map(); // code -> room

function newRoomCode() {
  for (;;) {
    let code = '';
    for (let i = 0; i < CODE_LEN; i++) code += CODE_CHARS[crypto.randomInt(CODE_CHARS.length)];
    if (!rooms.has(code)) return code;
  }
}

function createRoom(hostName, password) {
  const host = { id: newId(), token: newToken(), name: hostName, role: null, nightInfo: null, ladyChecks: [], defected: false, ready: false, voice: { joined: false, muted: false }, lastChatAt: 0 };
  const room = {
    code: newRoomCode(),
    hostId: host.id,
    players: [host],
    openSeats: 10,       // 开放座位 5–10，房主大厅可改；人数达到即满员
    password: password || null, // 房间密码原文只在服务端内存，状态/列表只下发 hasPassword
    createdAt: Date.now(),
    settings: Object.assign({}, DEFAULT_SETTINGS),
    ladyHolderId: null,   // 湖中仙女当前持有者（公开）
    ladyHistory: [],      // 历任持有者 id（公开，含当前持有者）
    phase: 'lobby', // lobby | propose | vote | quest | lady | recruit | assassinate | end
    gameSize: 0,
    leaderIndex: 0,
    questIndex: 0,
    questResults: [null, null, null, null, null],
    rejectCount: 0,
    proposedTeam: null,
    votes: new Map(),
    questCards: new Map(),
    lastVote: null,
    lastQuest: null,
    winner: null,      // 'good' | 'evil'
    endReason: null,   // 'quests' | 'rejects' | 'assassination' | 'assassination-failed'
    assassinTargetId: null,
    earlyAssassin: null, // null | { proposedBy, votes: Map }（私密，只给投票坏人看）
    earlyAssassinRejectedQuest: -1, // 提议被否决的轮次，本轮内不能再发起
    earlyAssassination: false, // 本次刺杀是否为提前刺杀（区分终局文案）
    recruitOutcome: null, // null | 'success' | 'failed'（私密，只给坏人看；失败好人全程无感）
    servantDefected: false, // 仆从已倒戈（公开广播事件，不点名是谁）
    assassinSuggestions: new Map(), // 刺杀建议 playerId -> targetId（私密，只给坏人看）
    chatHistory: [],   // 最近 100 条局内打字；刺杀阶段消息带 audienceIds，只下发给当时坏人
    speaking: null,    // null | { currentId, orderIds, deadline, perSeconds }（公开信息）
    speakTimer: null,  // 服务端内部计时器，不下发
    connections: new Set(), // { res, playerId }
  };
  rooms.set(room.code, room);
  return { room, player: host };
}

function nameOf(room, id) {
  const p = room.players.find((x) => x.id === id);
  return p ? p.name : '?';
}
// 大厅准备：非房主全员准备才能开局
function unreadyCount(room) {
  return room.players.filter((p) => p.id !== room.hostId && !p.ready).length;
}
function isOnline(room, playerId) {
  for (const c of room.connections) if (c.playerId === playerId) return true;
  return false;
}
function failsNeeded(room) {
  // 7 人及以上，第 4 轮任务需要 2 张失败牌
  return room.gameSize >= 7 && room.questIndex === 3 ? 2 : 1;
}

// ---------- 个性化状态（私密信息只给本人） ----------
// 当前阵营：仆从被招募倒戈后按坏人算
function isEvilNow(room, p) {
  return EVIL.has(p.role) || !!p.defected;
}
// 提前刺杀投票人：全部坏人（含奥伯伦、莫德雷德），全体同意才通过
function earlyAssassinVoters(room) {
  return room.players.filter((p) => EVIL.has(p.role));
}
function earlyAssassinInfoFor(room, me) {
  // 好人返回 null，状态里连字段都不出现，不留任何痕迹
  if (!EVIL.has(me.role)) return null;
  const voters = earlyAssassinVoters(room);
  const ea = room.earlyAssassin;
  let agreed = 0;
  if (ea) {
    for (const v of ea.votes.values()) if (v) agreed += 1;
  }
  const rejectedThisQuest = room.earlyAssassinRejectedQuest === room.questIndex;
  // 保密：只给已同意人数/总人数，不给提议者 id 和投票明细，
  // 奥伯伦只能知道「刺客提议提前刺杀」，认不出谁是队友
  return {
    active: !!ea,
    needed: voters.length,
    agreed,
    yourVote: ea && ea.votes.has(me.id) ? ea.votes.get(me.id) : null,
    canPropose: me.role === 'assassin' && !ea && !rejectedThisQuest &&
      (room.phase === 'propose' || room.phase === 'vote'),
    rejectedThisQuest,
  };
}
// 招募结果与刺杀建议：只给坏人（含倒戈仆从），好人状态里连字段都不出现
function evilInfoFor(room, me) {
  if (!isEvilNow(room, me)) return null;
  if (room.phase !== 'recruit' && room.phase !== 'assassinate') return null;
  return {
    recruitOutcome: room.recruitOutcome,
    suggestions: [...room.assassinSuggestions.entries()].map(([pid, tid]) => ({
      playerId: pid,
      playerName: nameOf(room, pid),
      targetId: tid,
      targetName: nameOf(room, tid),
    })),
    yourSuggestion: room.assassinSuggestions.get(me.id) || null,
  };
}

// 局内打字可见性：普通消息全员可见；招募/刺杀阶段消息只给发送当时在坏人频道的人，
// 之后倒戈的仆从也看不到倒戈前坏人聊了什么，终局不回补给好人。
function canSeeChatMessage(player, msg) {
  return !msg.evilOnly || (Array.isArray(msg.audienceIds) && msg.audienceIds.includes(player.id));
}
function publicChatMessage(msg) {
  return {
    id: msg.id,
    playerId: msg.playerId,
    name: msg.name,
    text: msg.text,
    ts: msg.ts,
    phase: msg.phase,
    evilOnly: !!msg.evilOnly,
  };
}
function chatHistoryFor(room, me) {
  return room.chatHistory.filter((msg) => canSeeChatMessage(me, msg)).map(publicChatMessage);
}

function stateFor(room, me) {
  const n = room.players.length;
  const inGame = room.phase !== 'lobby';
  const ended = room.phase === 'end';
  const earlyInfo = inGame && !ended &&
    (room.phase === 'propose' || room.phase === 'vote') ? earlyAssassinInfoFor(room, me) : null;
  const evilInfo = inGame && !ended ? evilInfoFor(room, me) : null;
  // 招募子阶段对好人伪装成刺杀阶段：招募目标与失败结果好人全程无感
  const displayPhase = room.phase === 'recruit' && !isEvilNow(room, me) ? 'assassinate' : room.phase;
  return {
    room: room.code,
    phase: displayPhase,
    playerCount: n,
    openSeats: room.openSeats,
    hasPassword: !!room.password,
    you: {
      id: me.id,
      name: me.name,
      isHost: room.hostId === me.id,
      role: inGame ? me.role : null,
      faction: inGame ? (isEvilNow(room, me) ? 'evil' : 'good') : null,
      defected: inGame ? !!me.defected : false,
      nightInfo: inGame && me.nightInfo ? {
        kind: me.nightInfo.kind,
        players: me.nightInfo.playerIds.map((id) => ({ id, name: nameOf(room, id) })),
      } : null,
      // 湖中仙女查验记录只给查验者本人，绝不进其他人状态
      ladyChecks: (me.ladyChecks || []).map((c) => ({
        targetId: c.targetId, targetName: c.targetName, faction: c.faction,
      })),
      // 提前刺杀提议只出现在投票坏人的私有状态里
      ...(earlyInfo ? { earlyAssassin: earlyInfo } : {}),
      // 招募结果与刺杀建议只出现在坏人（含倒戈仆从）的私有状态里
      ...(evilInfo ? { evilInfo } : {}),
    },
    settings: Object.assign({}, room.settings),
    // 聊天历史按可见性过滤后下发，供断线重连补齐；好人拿不到刺杀阶段消息
    chatHistory: chatHistoryFor(room, me),
    // 本局身份种类清单（含数量，如忠臣出现两次），只给种类不给归属，供介绍页展示
    roleList: inGame ? buildRoleSet(room.gameSize, room.settings) : null,
    ladyHolderId: room.ladyHolderId,
    ladyHistory: room.ladyHistory.slice(),
    // 仆从倒戈是公开事件（不点名）；招募失败时保持 false，好人无感
    servantDefected: room.servantDefected,
    players: room.players.map((p, i) => ({
      id: p.id,
      name: p.name,
      isHost: room.hostId === p.id,
      isLeader: inGame && !ended && i === room.leaderIndex,
      online: isOnline(room, p.id),
      ready: !!p.ready,
      voice: {
        joined: !!(p.voice && p.voice.joined),
        // 刺杀讨论只有坏人能开麦：该阶段好人一律标注静音，防前端绕过
        // 轮流发言只有当前发言人能开麦：发言进行中非发言人（含队长/房主）一律标注静音
        // 只钳制下发标注、不覆盖玩家自己的手动静音状态，发言结束自动恢复
        muted: !!(p.voice && p.voice.muted) ||
          ((room.phase === 'recruit' || room.phase === 'assassinate') && !isEvilNow(room, p)) ||
          (!!room.speaking && room.speaking.currentId !== p.id),
      },
      // 身份只在终局公开；倒戈标记也只在终局点名，局中公开广播不点名
      role: ended ? p.role : null,
      faction: ended ? (isEvilNow(room, p) ? 'evil' : 'good') : null,
      defected: ended ? !!p.defected : false,
    })),
    questSizes: inGame ? QUEST_SIZES[room.gameSize] : null,
    questIndex: room.questIndex,
    questResults: room.questResults,
    failsNeeded: inGame ? failsNeeded(room) : null,
    rejectCount: room.rejectCount,
    proposedTeam: room.proposedTeam,
    vote: room.phase === 'vote' ? {
      votedCount: room.votes.size,
      total: n,
      yourVote: room.votes.has(me.id) ? room.votes.get(me.id) : null,
    } : null,
    lastVote: room.lastVote,
    quest: room.phase === 'quest' ? {
      teamIds: room.proposedTeam,
      submittedCount: room.questCards.size,
      teamSize: room.proposedTeam.length,
      youOnTeam: room.proposedTeam.includes(me.id),
      youSubmitted: room.questCards.has(me.id),
    } : null,
    lastQuest: room.lastQuest,
    winner: room.winner,
    endReason: room.endReason,
    assassinTargetId: ended ? room.assassinTargetId : null,
    speaking: room.speaking ? {
      currentId: room.speaking.currentId,
      orderIds: room.speaking.orderIds.slice(),
      direction: room.speaking.direction,
      leaderPosition: room.speaking.leaderPosition,
      deadline: room.speaking.deadline,
      perSeconds: room.speaking.perSeconds,
    } : null,
    canStart: room.phase === 'lobby' && room.hostId === me.id && n >= 5 && n <= room.openSeats && unreadyCount(room) === 0,
  };
}

// 所有房间列表：只给公开摘要，绝不带 token/身份/聊天/密码原文
function publicRoomSummaries() {
  return [...rooms.values()]
    .filter((room) => room.players.length > 0)
    .sort((a, b) => {
      const aLobby = a.phase === 'lobby' ? 0 : 1;
      const bLobby = b.phase === 'lobby' ? 0 : 1;
      return aLobby - bLobby || b.createdAt - a.createdAt;
    })
    .map((room) => {
      const host = room.players.find((p) => p.id === room.hostId) || room.players[0];
      return {
        code: room.code,
        hostName: host ? host.name : '',
        playerCount: room.players.length,
        openSeats: room.openSeats,
        phase: room.phase === 'lobby' ? 'lobby' : 'playing',
        hasPassword: !!room.password,
      };
    });
}

function broadcast(room) {
  for (const conn of [...room.connections]) {
    const player = room.players.find((p) => p.id === conn.playerId);
    if (!player) continue;
    try {
      conn.res.write('data: ' + JSON.stringify(stateFor(room, player)) + '\n\n');
    } catch (e) {
      room.connections.delete(conn);
    }
  }
}

// WebRTC 信令只转发给目标玩家的连接，独立事件类型 voice-signal
function sendVoiceSignal(room, fromPlayer, toPlayerId, data) {
  const payload = 'event: voice-signal\ndata: ' +
    JSON.stringify({ fromPlayerId: fromPlayer.id, data }) + '\n\n';
  for (const conn of [...room.connections]) {
    if (conn.playerId !== toPlayerId) continue;
    try { conn.res.write(payload); } catch (e) { room.connections.delete(conn); }
  }
}

// 局内打字独立事件 chat-message；刺杀阶段只发给消息 audienceIds 里的坏人
function sendChatMessage(room, msg) {
  const payload = 'event: chat-message\ndata: ' + JSON.stringify(publicChatMessage(msg)) + '\n\n';
  for (const conn of [...room.connections]) {
    const player = room.players.find((p) => p.id === conn.playerId);
    if (!player || !canSeeChatMessage(player, msg)) continue;
    try { conn.res.write(payload); } catch (e) { room.connections.delete(conn); }
  }
}

// ---------- 游戏流程 ----------
function computeNightInfo(room) {
  const byRole = (role) => room.players.find((p) => p.role === role);
  for (const p of room.players) {
    if (p.role === 'merlin') {
      // 梅林看到所有邪恶（莫德雷德除外），仆从在他眼里也像坏人，不做区分
      const ids = room.players
        .filter((x) => (EVIL.has(x.role) && x.role !== 'mordred') || x.role === 'servant')
        .map((x) => x.id);
      p.nightInfo = { kind: 'evil', playerIds: shuffle(ids) };
    } else if (p.role === 'percival' && byRole('morgana')) {
      // 派西维尔看到梅林和莫甘娜，分不清谁是谁（顺序打乱）
      p.nightInfo = { kind: 'merlinMorgana', playerIds: shuffle([byRole('merlin').id, byRole('morgana').id]) };
    } else if (EVIL.has(p.role) && p.role !== 'oberon') {
      // 邪恶互认，奥伯伦除外
      const ids = room.players.filter((x) => EVIL.has(x.role) && x.role !== 'oberon' && x.id !== p.id).map((x) => x.id);
      p.nightInfo = { kind: 'teammates', playerIds: shuffle(ids) };
    } else {
      // 忠臣、奥伯伦：无信息
      p.nightInfo = null;
    }
  }
}

function startGame(room) {
  endSpeaking(room);
  // 新一局身份重洗：上一局刺杀频道消息不能被新身份的人从历史里看到
  room.chatHistory = room.chatHistory.filter((msg) => !msg.evilOnly);
  const n = room.players.length;
  room.gameSize = n;
  const roles = shuffle(buildRoleSet(n, room.settings));
  room.players.forEach((p, i) => { p.role = roles[i]; p.ladyChecks = []; p.defected = false; });
  computeNightInfo(room);
  room.leaderIndex = crypto.randomInt(n); // 随机首任队长
  // 湖中仙女令牌给第一任队长座位顺序的下一位玩家
  room.ladyHolderId = room.settings.lady ? room.players[(room.leaderIndex + 1) % n].id : null;
  room.ladyHistory = room.ladyHolderId ? [room.ladyHolderId] : [];
  room.questIndex = 0;
  room.questResults = [null, null, null, null, null];
  room.rejectCount = 0;
  room.proposedTeam = null;
  room.votes = new Map();
  room.questCards = new Map();
  room.lastVote = null;
  room.lastQuest = null;
  room.winner = null;
  room.endReason = null;
  room.assassinTargetId = null;
  room.earlyAssassin = null;
  room.earlyAssassinRejectedQuest = -1;
  room.earlyAssassination = false;
  room.recruitOutcome = null;
  room.servantDefected = false;
  room.assassinSuggestions = new Map();
  room.phase = 'propose';
}

function endGame(room, winner, reason) {
  endSpeaking(room);
  room.earlyAssassin = null;
  room.phase = 'end';
  room.winner = winner;
  room.endReason = reason;
}

function advanceLeader(room) {
  room.leaderIndex = (room.leaderIndex + 1) % room.players.length;
}

// 进入刺杀：本局有仆从时先招募（刺客选一人，选中仆从则倒戈），再刺杀；无仆从直接刺杀
function enterAssassination(room) {
  endSpeaking(room); // 进入刺杀阶段自动结束发言
  room.recruitOutcome = null;
  room.assassinSuggestions = new Map();
  room.phase = room.players.some((p) => p.role === 'servant') ? 'recruit' : 'assassinate';
}

// 提前刺杀：全部坏人（含奥伯伦）都同意才通过，立即进入刺杀阶段
function maybePassEarlyAssassin(room) {
  if (!room.earlyAssassin) return;
  const voters = earlyAssassinVoters(room);
  const allAgreed = voters.every((p) => room.earlyAssassin.votes.get(p.id) === true);
  if (!allAgreed) return;
  room.earlyAssassin = null;
  room.earlyAssassination = true;
  enterAssassination(room);
}

// ---------- 轮流发言（讨论辅助，不阻塞组队/投票） ----------
function clearSpeakTimer(room) {
  if (room.speakTimer) {
    clearTimeout(room.speakTimer);
    room.speakTimer = null;
  }
}
function endSpeaking(room) {
  clearSpeakTimer(room);
  room.speaking = null;
}
function armSpeakTimer(room) {
  clearSpeakTimer(room);
  if (!room.speaking) return;
  // 记住这一棒的标识，旧计时器即使没清干净也不会重复推进
  const mark = room.speaking.currentId + '@' + room.speaking.deadline;
  const wait = Math.max(0, room.speaking.deadline - Date.now());
  room.speakTimer = setTimeout(() => {
    room.speakTimer = null;
    if (!room.speaking) return;
    if (room.speaking.currentId + '@' + room.speaking.deadline !== mark) return;
    advanceSpeaking(room);
    broadcast(room);
  }, wait);
  if (room.speakTimer.unref) room.speakTimer.unref();
}
function advanceSpeaking(room) {
  if (!room.speaking) return;
  const idx = room.speaking.orderIds.indexOf(room.speaking.currentId);
  if (idx < 0 || idx >= room.speaking.orderIds.length - 1) {
    endSpeaking(room); // 最后一位说完，本轮发言结束
    return;
  }
  room.speaking.currentId = room.speaking.orderIds[idx + 1];
  room.speaking.deadline = Date.now() + room.speaking.perSeconds * 1000;
  armSpeakTimer(room);
}
function parseSpeakOptions(body) {
  const direction = body.direction === undefined ? 'cw' : body.direction;
  const leaderPosition = body.leaderPosition === undefined ? 'first' : body.leaderPosition;
  if (direction !== 'cw' && direction !== 'ccw') return { error: '发言方向参数不对' };
  if (leaderPosition !== 'first' && leaderPosition !== 'last') return { error: '队长发言位置参数不对' };
  return { direction, leaderPosition };
}
function startSpeaking(room, direction, leaderPosition) {
  // 发言顺序不包括队长先排：其他人从队长左右两边开始轮一圈，
  // 顺时针从右边下一位沿座位顺序，逆时针从左边下一位反向；
  // 队长按自己选择排最前（先发言）或最后（最后发言）
  const ids = room.players.map((p) => p.id);
  const n = ids.length;
  const li = room.leaderIndex;
  const others = [];
  for (let i = 1; i < n; i++) {
    others.push(direction === 'ccw' ? ids[((li - i) % n + n) % n] : ids[(li + i) % n]);
  }
  const orderIds = leaderPosition === 'last' ? others.concat(ids[li]) : [ids[li]].concat(others);
  room.speaking = {
    currentId: orderIds[0],
    orderIds,
    direction,
    leaderPosition,
    deadline: Date.now() + SPEAK_SECONDS * 1000,
    perSeconds: SPEAK_SECONDS,
  };
  armSpeakTimer(room);
}

// ---------- HTTP 基础 ----------
function sendJson(res, status, obj) {
  const body = JSON.stringify(obj);
  res.writeHead(status, { 'Content-Type': 'application/json; charset=utf-8' });
  res.end(body);
}
function fail(res, status, message) { sendJson(res, status, { error: message }); }

function readBody(req) {
  return new Promise((resolve, reject) => {
    let data = '';
    req.on('data', (chunk) => {
      data += chunk;
      if (data.length > 65536) { reject(new Error('body too large')); req.destroy(); }
    });
    req.on('end', () => {
      if (!data) return resolve({});
      try { resolve(JSON.parse(data)); } catch (e) { reject(new Error('bad json')); }
    });
    req.on('error', reject);
  });
}

function auth(body) {
  const code = typeof body.room === 'string' ? body.room.trim().toUpperCase() : '';
  const room = rooms.get(code);
  if (!room) return { error: [404, '房间不存在，检查一下房间号'] };
  const player = room.players.find((p) => p.token === body.token);
  if (!player) return { error: [403, '身份已失效，请重新加入房间'] };
  return { room, player };
}

// ---------- API 动作 ----------
const actions = {
  '/api/create': (body, res) => {
    const name = cleanName(body.name);
    if (!name) return fail(res, 400, '昵称不能为空，最多 12 个字');
    const parsedPassword = parseRoomPassword(body.password);
    if (parsedPassword.error) return fail(res, 400, parsedPassword.error);
    const { room, player } = createRoom(name, parsedPassword.password);
    sendJson(res, 200, { room: room.code, token: player.token, playerId: player.id, state: stateFor(room, player) });
  },

  '/api/join': (body, res) => {
    const name = cleanName(body.name);
    if (!name) return fail(res, 400, '昵称不能为空，最多 12 个字');
    const code = typeof body.room === 'string' ? body.room.trim().toUpperCase() : '';
    const room = rooms.get(code);
    if (!room) return fail(res, 404, '房间不存在，检查一下房间号');
    if (room.phase !== 'lobby') return fail(res, 400, '这局已经开始了，等下一局再加入');
    if (room.players.length >= room.openSeats) {
      return fail(res, 400, '房间已满（开放座位 ' + room.openSeats + ' 个）');
    }
    if (room.password && body.password !== room.password) {
      return fail(res, 403, body.password ? '房间密码不对' : '这个房间需要密码，请输入房间密码');
    }
    if (room.players.some((p) => p.name === name)) return fail(res, 400, '这个昵称已经有人用了，换一个');
    const player = { id: newId(), token: newToken(), name, role: null, nightInfo: null, ladyChecks: [], defected: false, ready: false, voice: { joined: false, muted: false }, lastChatAt: 0 };
    room.players.push(player);
    broadcast(room);
    sendJson(res, 200, { room: room.code, token: player.token, playerId: player.id, state: stateFor(room, player) });
  },

  '/api/state': (body, res) => {
    const { room, player, error } = auth(body);
    if (error) return fail(res, error[0], error[1]);
    sendJson(res, 200, { state: stateFor(room, player) });
  },

  '/api/start': (body, res) => {
    const { room, player, error } = auth(body);
    if (error) return fail(res, error[0], error[1]);
    if (room.hostId !== player.id) return fail(res, 403, '只有房主能开局');
    if (room.phase !== 'lobby') return fail(res, 400, '游戏已经开始了');
    const n = room.players.length;
    if (n < 5 || n > room.openSeats) {
      return fail(res, 400, '需要 5–' + room.openSeats + ' 人才能开局，现在 ' + n + ' 人');
    }
    const unready = unreadyCount(room);
    if (unready > 0) return fail(res, 400, '还有 ' + unready + ' 人未准备，全员准备才能开局');
    startGame(room);
    broadcast(room);
    sendJson(res, 200, { state: stateFor(room, player) });
  },

  '/api/ready': (body, res) => {
    const { room, player, error } = auth(body);
    if (error) return fail(res, error[0], error[1]);
    if (room.phase !== 'lobby') return fail(res, 400, '游戏进行中不能改准备状态');
    if (typeof body.ready !== 'boolean') return fail(res, 400, '准备参数不对');
    player.ready = body.ready;
    broadcast(room);
    sendJson(res, 200, { state: stateFor(room, player) });
  },

  '/api/voice-state': (body, res) => {
    const { room, player, error } = auth(body);
    if (error) return fail(res, error[0], error[1]);
    if (typeof body.joined !== 'boolean' || typeof body.muted !== 'boolean') {
      return fail(res, 400, '语音状态参数不对');
    }
    // 刺杀禁麦/轮流发言闭麦只钳制状态下发的标注（见 stateFor），
    // 这里保存玩家自己的手动静音状态，锁定解除后自动恢复，不强行打开手动静音的人
    player.voice = {
      joined: body.joined,
      muted: body.joined ? body.muted : false,
    };
    broadcast(room);
    sendJson(res, 200, { state: stateFor(room, player) });
  },

  '/api/voice-signal': (body, res) => {
    const { room, player, error } = auth(body);
    if (error) return fail(res, error[0], error[1]);
    const target = room.players.find((p) => p.id === body.toPlayerId);
    if (!target || target.id === player.id) return fail(res, 400, '信令目标不在房间里');
    if (!body.data || typeof body.data !== 'object') return fail(res, 400, '信令内容不对');
    if (JSON.stringify(body.data).length > 65536) return fail(res, 400, '信令内容太大');
    sendVoiceSignal(room, player, target.id, body.data);
    sendJson(res, 200, { ok: true });
  },

  '/api/settings': (body, res) => {
    const { room, player, error } = auth(body);
    if (error) return fail(res, error[0], error[1]);
    if (room.hostId !== player.id) return fail(res, 403, '只有房主能改房间设置');
    const s = body.settings;
    const hasSettings = s && typeof s === 'object' && !Array.isArray(s);
    const providedKeys = hasSettings ? Object.keys(s) : [];
    const hasOpenSeats = Object.prototype.hasOwnProperty.call(body, 'openSeats');
    const hasPassword = Object.prototype.hasOwnProperty.call(body, 'password');
    if ((!providedKeys.length && !hasOpenSeats && !hasPassword) ||
        providedKeys.some((k) => !SETTING_KEYS.includes(k) || typeof s[k] !== 'boolean')) {
      return fail(res, 400, '设置参数不对');
    }
    // 开放座位与房间密码只能在大厅改；局内打字开关房主任何阶段都能改。
    // 前端会提交完整 settings，所以游戏中只拦截真正发生变化的身份开关，整单不生效。
    if (room.phase !== 'lobby' &&
        IDENTITY_SETTING_KEYS.some((k) => Object.prototype.hasOwnProperty.call(s || {}, k) && s[k] !== room.settings[k])) {
      return fail(res, 400, '游戏进行中不能改身份设置，回大厅再改（局内打字可随时开关）');
    }
    let nextOpenSeats = room.openSeats;
    if (hasOpenSeats) {
      if (!Number.isInteger(body.openSeats) || body.openSeats < 5 || body.openSeats > 10) {
        return fail(res, 400, '开放座位需为 5–10 的整数');
      }
      if (room.phase !== 'lobby' && body.openSeats !== room.openSeats) {
        return fail(res, 400, '游戏进行中不能改开放座位，回大厅再改');
      }
      if (body.openSeats < room.players.length) {
        return fail(res, 400, '开放座位不能少于当前人数 ' + room.players.length + ' 人');
      }
      nextOpenSeats = body.openSeats;
    }
    let nextPassword = room.password;
    if (hasPassword) {
      if (room.phase !== 'lobby') {
        return fail(res, 400, '游戏进行中不能改房间密码，回大厅再改');
      }
      const parsedPassword = parseRoomPassword(body.password);
      if (parsedPassword.error) return fail(res, 400, parsedPassword.error);
      nextPassword = parsedPassword.password;
    }
    // 全部校验通过后才生效，避免混合设置改一半
    if (providedKeys.length) room.settings = Object.assign({}, room.settings, s);
    room.openSeats = nextOpenSeats;
    room.password = nextPassword;
    broadcast(room);
    sendJson(res, 200, { state: stateFor(room, player) });
  },

  '/api/chat': (body, res) => {
    const { room, player, error } = auth(body);
    if (error) return fail(res, error[0], error[1]);
    if (!room.settings.chat) return fail(res, 403, '房主已关闭局内打字');
    const evilOnlyPhase = room.phase === 'recruit' || room.phase === 'assassinate';
    if (evilOnlyPhase && !isEvilNow(room, player)) {
      return fail(res, 403, '刺杀讨论中，好人不能打字');
    }
    if (typeof body.text !== 'string') return fail(res, 400, '消息内容不对');
    const text = body.text.trim();
    if (!text) return fail(res, 400, '消息不能为空');
    if ([...text].length > 200) return fail(res, 400, '消息太长，最多 200 字');
    const now = Date.now();
    if (now - (player.lastChatAt || 0) < 1000) return fail(res, 429, '发太快了，稍等一下');
    player.lastChatAt = now;
    const msg = {
      id: newId(),
      playerId: player.id,
      name: player.name,
      text,
      ts: now,
      phase: room.phase,
      evilOnly: evilOnlyPhase,
      // 固定发送当时的坏人听众；之后倒戈的人看不到倒戈前的刺杀讨论
      audienceIds: evilOnlyPhase
        ? room.players.filter((p) => isEvilNow(room, p)).map((p) => p.id)
        : null,
    };
    room.chatHistory.push(msg);
    if (room.chatHistory.length > 100) {
      room.chatHistory.splice(0, room.chatHistory.length - 100);
    }
    sendChatMessage(room, msg);
    sendJson(res, 200, { ok: true, message: publicChatMessage(msg) });
  },

  '/api/lady-check': (body, res) => {
    const { room, player, error } = auth(body);
    if (error) return fail(res, error[0], error[1]);
    if (room.phase !== 'lady') return fail(res, 400, '现在不是湖中仙女查验阶段');
    if (room.ladyHolderId !== player.id) return fail(res, 403, '只有湖中仙女持有者能查验');
    const target = room.players.find((p) => p.id === body.targetId);
    if (!target) return fail(res, 400, '查验的玩家不在房间里');
    if (target.id === player.id) return fail(res, 400, '不能查验自己');
    if (room.ladyHistory.includes(target.id)) return fail(res, 400, '不能查验历任湖中仙女持有者');
    // 结果只存进查验者本人的私有状态
    player.ladyChecks.push({
      targetId: target.id,
      targetName: target.name,
      faction: EVIL.has(target.role) ? 'evil' : 'good',
    });
    // 令牌传给被查者，进入下一轮组队（队长已在任务结算时轮换）
    room.ladyHolderId = target.id;
    room.ladyHistory.push(target.id);
    room.phase = 'propose';
    broadcast(room);
    sendJson(res, 200, { state: stateFor(room, player) });
  },

  '/api/lady-skip': (body, res) => {
    const { room, player, error } = auth(body);
    if (error) return fail(res, error[0], error[1]);
    if (room.phase !== 'lady') return fail(res, 400, '现在不是湖中仙女查验阶段');
    if (room.ladyHolderId !== player.id) return fail(res, 403, '只有湖中仙女持有者能决定是否查验');
    // 不查验：令牌保留在自己手里，下次机会还能查
    room.phase = 'propose';
    broadcast(room);
    sendJson(res, 200, { state: stateFor(room, player) });
  },

  '/api/propose': (body, res) => {
    const { room, player, error } = auth(body);
    if (error) return fail(res, error[0], error[1]);
    if (room.phase !== 'propose') return fail(res, 400, '现在不是组队阶段');
    if (room.players[room.leaderIndex].id !== player.id) return fail(res, 403, '只有队长能组队');
    const need = QUEST_SIZES[room.gameSize][room.questIndex];
    const team = body.team;
    if (!Array.isArray(team) || team.length !== need) {
      return fail(res, 400, '本轮任务需要正好 ' + need + ' 人');
    }
    if (new Set(team).size !== team.length) return fail(res, 400, '队员不能重复');
    if (!team.every((id) => room.players.some((p) => p.id === id))) return fail(res, 400, '队员不在房间里');
    const speak = parseSpeakOptions(body);
    if (speak.error) return fail(res, 400, speak.error);
    room.proposedTeam = team.slice();
    room.votes = new Map();
    room.phase = 'vote';
    // 先选完队伍才开始发言：提交队伍进入投票阶段，按队长选的方向和先/最后自动开发言
    startSpeaking(room, speak.direction, speak.leaderPosition);
    broadcast(room);
    sendJson(res, 200, { state: stateFor(room, player) });
  },

  '/api/vote': (body, res) => {
    const { room, player, error } = auth(body);
    if (error) return fail(res, error[0], error[1]);
    if (room.phase !== 'vote') return fail(res, 400, '现在不是投票阶段');
    if (typeof body.approve !== 'boolean') return fail(res, 400, '投票参数不对');
    if (room.votes.has(player.id)) return fail(res, 400, '你已经投过票了，不能改');
    room.votes.set(player.id, body.approve);
    if (room.votes.size === room.players.length) {
      // 全员投完，公开明细
      room.lastVote = room.players.map((p) => ({ id: p.id, name: p.name, approve: room.votes.get(p.id) }));
      const approveCount = [...room.votes.values()].filter(Boolean).length;
      if (approveCount * 2 > room.players.length) {
        // 赞成过半，通过；进入出牌阶段自动结束发言，未决的提前刺杀提议作废
        endSpeaking(room);
        room.earlyAssassin = null;
        room.questCards = new Map();
        room.phase = 'quest';
      } else {
        // 否决（含平票）：队长顺延，连续否决 +1；回组队阶段不发言，先结束本轮发言
        endSpeaking(room);
        room.rejectCount += 1;
        room.proposedTeam = null;
        advanceLeader(room);
        if (room.rejectCount >= 5) {
          endGame(room, 'evil', 'rejects');
        } else {
          room.phase = 'propose';
        }
      }
    }
    broadcast(room);
    sendJson(res, 200, { state: stateFor(room, player) });
  },

  '/api/quest': (body, res) => {
    const { room, player, error } = auth(body);
    if (error) return fail(res, error[0], error[1]);
    if (room.phase !== 'quest') return fail(res, 400, '现在不是出任务牌阶段');
    if (!room.proposedTeam.includes(player.id)) return fail(res, 403, '你不在本轮任务队伍里');
    if (typeof body.success !== 'boolean') return fail(res, 400, '出牌参数不对');
    if (room.questCards.has(player.id)) return fail(res, 400, '你已经出过牌了，不能改');
    room.questCards.set(player.id, body.success);
    if (room.questCards.size === room.proposedTeam.length) {
      // 好人出失败牌按成功计，只有邪恶的失败牌算数
      let failCount = 0;
      for (const id of room.proposedTeam) {
        const p = room.players.find((x) => x.id === id);
        if (room.questCards.get(id) === false && EVIL.has(p.role)) failCount += 1;
      }
      const success = failCount < failsNeeded(room);
      room.questResults[room.questIndex] = success;
      room.lastQuest = {
        questIndex: room.questIndex,
        teamIds: room.proposedTeam.slice(),
        failCount,
        success,
      };
      const goodWins = room.questResults.filter((r) => r === true).length;
      const evilWins = room.questResults.filter((r) => r === false).length;
      const finishedQuest = room.questIndex;
      room.earlyAssassin = null; // 任务结算，未决的提前刺杀提议作废
      room.proposedTeam = null;
      room.rejectCount = 0;
      advanceLeader(room);
      if (evilWins >= 3) {
        endGame(room, 'evil', 'quests');
      } else if (goodWins >= 3) {
        enterAssassination(room); // 有仆从先招募，再刺杀
      } else {
        room.questIndex += 1;
        // 第 2、3、4 轮任务结算后（finishedQuest 为 1、2、3）且游戏继续，
        // 湖中仙女持有者先查验一人，再进入下一轮组队；发言自动结束
        if (room.settings.lady && room.ladyHolderId && finishedQuest >= 1 && finishedQuest <= 3) {
          endSpeaking(room);
          room.phase = 'lady';
        } else {
          room.phase = 'propose';
        }
      }
    }
    broadcast(room);
    sendJson(res, 200, { state: stateFor(room, player) });
  },

  '/api/recruit': (body, res) => {
    const { room, player, error } = auth(body);
    if (error) return fail(res, error[0], error[1]);
    if (room.phase !== 'recruit') return fail(res, 400, '现在不是招募阶段');
    if (player.role !== 'assassin') return fail(res, 403, '只有刺客能招募仆从');
    const target = room.players.find((p) => p.id === body.targetId);
    if (!target) return fail(res, 400, '招募的玩家不在房间里');
    if (target.id === player.id) return fail(res, 400, '不能招募自己');
    if (target.role === 'servant') {
      // 招募成功：仆从倒戈坏人，能看到全部坏人队友，终局按坏人算
      target.defected = true;
      room.servantDefected = true; // 公开广播倒戈事件，不点名
      room.recruitOutcome = 'success';
      const ids = room.players.filter((x) => EVIL.has(x.role)).map((x) => x.id);
      target.nightInfo = { kind: 'teammates', playerIds: shuffle(ids) };
    } else {
      // 招募失败：只有坏人知道，好人全程无感，被招募者身份不揭示
      room.recruitOutcome = 'failed';
    }
    room.phase = 'assassinate';
    broadcast(room);
    sendJson(res, 200, { state: stateFor(room, player) });
  },

  '/api/assassin-suggest': (body, res) => {
    const { room, player, error } = auth(body);
    if (error) return fail(res, error[0], error[1]);
    if (room.phase !== 'assassinate') return fail(res, 400, '现在不是刺杀讨论阶段');
    if (!isEvilNow(room, player)) return fail(res, 403, '你不能参与刺杀讨论');
    const target = room.players.find((p) => p.id === body.targetId);
    if (!target) return fail(res, 400, '建议的玩家不在房间里');
    if (target.id === player.id) return fail(res, 400, '不能建议刺杀自己');
    room.assassinSuggestions.set(player.id, target.id); // 可改选，覆盖旧建议
    broadcast(room);
    sendJson(res, 200, { state: stateFor(room, player) });
  },

  '/api/assassinate': (body, res) => {
    const { room, player, error } = auth(body);
    if (error) return fail(res, error[0], error[1]);
    if (room.phase !== 'assassinate') return fail(res, 400, '现在不是刺杀阶段');
    if (player.role !== 'assassin') return fail(res, 403, '只有刺客能指认梅林');
    const target = room.players.find((p) => p.id === body.target);
    if (!target) return fail(res, 400, '指认的玩家不在房间里');
    room.assassinTargetId = target.id;
    if (target.role === 'merlin') {
      endGame(room, 'evil', room.earlyAssassination ? 'early-assassination' : 'assassination');
    } else {
      endGame(room, 'good', room.earlyAssassination ? 'early-assassination-failed' : 'assassination-failed');
    }
    broadcast(room);
    sendJson(res, 200, { state: stateFor(room, player) });
  },

  '/api/early-assassin-propose': (body, res) => {
    const { room, player, error } = auth(body);
    if (error) return fail(res, error[0], error[1]);
    if (room.phase !== 'propose' && room.phase !== 'vote') {
      return fail(res, 400, '组队或投票阶段才能发起提前刺杀');
    }
    if (player.role !== 'assassin') return fail(res, 403, '只有刺客能发起提前刺杀');
    if (room.earlyAssassin) return fail(res, 400, '已有进行中的提前刺杀提议');
    if (room.earlyAssassinRejectedQuest === room.questIndex) {
      return fail(res, 400, '本轮任务提议已被队友否决，下一轮任务才能再发起');
    }
    // 发起即算刺客本人同意
    room.earlyAssassin = { proposedBy: player.id, votes: new Map([[player.id, true]]) };
    maybePassEarlyAssassin(room);
    broadcast(room);
    sendJson(res, 200, { state: stateFor(room, player) });
  },

  '/api/early-assassin-vote': (body, res) => {
    const { room, player, error } = auth(body);
    if (error) return fail(res, error[0], error[1]);
    if (!room.earlyAssassin) return fail(res, 400, '现在没有进行中的提前刺杀提议');
    if (!EVIL.has(player.role)) return fail(res, 403, '你不能参与这个投票');
    if (typeof body.approve !== 'boolean') return fail(res, 400, '投票参数不对');
    if (room.earlyAssassin.votes.has(player.id)) return fail(res, 400, '你已经投过票了，不能改');
    room.earlyAssassin.votes.set(player.id, body.approve);
    if (!body.approve) {
      // 任何一人反对，提议作废，游戏照常继续，本轮任务内不能再发起
      room.earlyAssassin = null;
      room.earlyAssassinRejectedQuest = room.questIndex;
    } else {
      maybePassEarlyAssassin(room);
    }
    broadcast(room);
    sendJson(res, 200, { state: stateFor(room, player) });
  },

  '/api/speak-start': (body, res) => {
    const { room, player, error } = auth(body);
    if (error) return fail(res, error[0], error[1]);
    // 先选完队伍才开始发言：组队阶段不能发言，投票阶段发言结束后可重新发起
    if (room.phase !== 'vote') {
      return fail(res, 400, '选完队伍进入投票阶段才能开始轮流发言');
    }
    if (room.speaking) return fail(res, 400, '正在轮流发言');
    const leader = room.players[room.leaderIndex];
    if (room.hostId !== player.id && (!leader || leader.id !== player.id)) {
      return fail(res, 403, '只有房主或当前队长能开始轮流发言');
    }
    const speak = parseSpeakOptions(body);
    if (speak.error) return fail(res, 400, speak.error);
    startSpeaking(room, speak.direction, speak.leaderPosition);
    broadcast(room);
    sendJson(res, 200, { state: stateFor(room, player) });
  },

  '/api/speak-next': (body, res) => {
    const { room, player, error } = auth(body);
    if (error) return fail(res, error[0], error[1]);
    if (!room.speaking) return fail(res, 400, '现在没有进行中的轮流发言');
    if (room.speaking.currentId !== player.id && room.hostId !== player.id) {
      return fail(res, 403, '只有当前发言人或房主能推进发言');
    }
    advanceSpeaking(room);
    broadcast(room);
    sendJson(res, 200, { state: stateFor(room, player) });
  },

  '/api/speak-end': (body, res) => {
    const { room, player, error } = auth(body);
    if (error) return fail(res, error[0], error[1]);
    if (room.hostId !== player.id) return fail(res, 403, '只有房主能结束发言');
    if (!room.speaking) return fail(res, 400, '现在没有进行中的轮流发言');
    endSpeaking(room);
    broadcast(room);
    sendJson(res, 200, { state: stateFor(room, player) });
  },

  '/api/restart': (body, res) => {
    const { room, player, error } = auth(body);
    if (error) return fail(res, error[0], error[1]);
    if (room.hostId !== player.id) return fail(res, 403, '只有房主能重开');
    endSpeaking(room); // 回大厅自动结束发言
    room.phase = 'lobby';
    room.gameSize = 0;
    room.questIndex = 0;
    room.questResults = [null, null, null, null, null];
    room.rejectCount = 0;
    room.proposedTeam = null;
    room.votes = new Map();
    room.questCards = new Map();
    room.lastVote = null;
    room.lastQuest = null;
    room.winner = null;
    room.endReason = null;
    room.assassinTargetId = null;
    room.ladyHolderId = null;
    room.ladyHistory = [];
    room.earlyAssassin = null;
    room.earlyAssassinRejectedQuest = -1;
    room.earlyAssassination = false;
    room.recruitOutcome = null;
    room.servantDefected = false;
    room.assassinSuggestions = new Map();
    // settings 保留，重开不用重新设置；刺杀频道消息不带回大厅
    room.chatHistory = room.chatHistory.filter((msg) => !msg.evilOnly);
    for (const p of room.players) { p.role = null; p.nightInfo = null; p.ladyChecks = []; p.defected = false; p.ready = false; }
    broadcast(room);
    sendJson(res, 200, { state: stateFor(room, player) });
  },

  '/api/leave': (body, res) => {
    const { room, player, error } = auth(body);
    if (error) return fail(res, error[0], error[1]);
    if (room.phase !== 'lobby' && room.phase !== 'end') return fail(res, 400, '游戏开始后不能返回大厅');
    room.players = room.players.filter((p) => p.id !== player.id);
    // 关掉这个玩家自己的推送连接
    for (const conn of [...room.connections]) {
      if (conn.playerId === player.id) {
        try { conn.res.end(); } catch (e) { /* ignore */ }
        room.connections.delete(conn);
      }
    }
    if (room.players.length === 0) {
      endSpeaking(room);
      rooms.delete(room.code);
    } else {
      if (room.hostId === player.id) room.hostId = room.players[0].id; // 房主顺延
      broadcast(room);
    }
    sendJson(res, 200, { ok: true });
  },
};

// ---------- SSE ----------
function handleEvents(req, res, url) {
  const code = (url.searchParams.get('room') || '').trim().toUpperCase();
  const token = url.searchParams.get('token') || '';
  const room = rooms.get(code);
  const player = room && room.players.find((p) => p.token === token);
  if (!room || !player) return fail(res, 404, '房间不存在或身份已失效');
  res.writeHead(200, {
    'Content-Type': 'text/event-stream; charset=utf-8',
    'Cache-Control': 'no-cache',
    Connection: 'keep-alive',
    'X-Accel-Buffering': 'no',
  });
  const conn = { res, playerId: player.id };
  room.connections.add(conn);
  // 连上先推一份完整状态（断线重连也靠这个恢复）
  res.write('data: ' + JSON.stringify(stateFor(room, player)) + '\n\n');
  broadcast(room); // 在线状态变了，通知全房
  const heartbeat = setInterval(() => {
    try { res.write(': ping\n\n'); } catch (e) { /* ignore */ }
  }, 25000);
  req.on('close', () => {
    clearInterval(heartbeat);
    room.connections.delete(conn);
    // 玩家所有连接都断了：清语音在场状态，免得座位上挂着假麦克风
    const p = room.players.find((x) => x.id === conn.playerId);
    if (p && !isOnline(room, p.id) && p.voice && p.voice.joined) {
      p.voice = { joined: false, muted: false };
    }
    broadcast(room);
  });
}

// ---------- 静态文件 ----------
function serveFile(res, filename, contentType) {
  fs.readFile(path.join(DIR, filename), (err, data) => {
    if (err) return fail(res, 404, '文件不存在');
    res.writeHead(200, { 'Content-Type': contentType, 'Cache-Control': 'no-cache' });
    res.end(data);
  });
}

const server = http.createServer(async (req, res) => {
  const url = new URL(req.url, 'http://localhost');
  const pathname = url.pathname;
  try {
    if (req.method === 'GET' && (pathname === '/' || pathname === '/index.html')) {
      return serveFile(res, 'index.html', 'text/html; charset=utf-8');
    }
    if (req.method === 'GET' && pathname === '/hero.webp') {
      return serveFile(res, 'hero.webp', 'image/webp');
    }
    const roleImg = pathname.match(/^\/roles\/(merlin|percival|loyal|servant|morgana|assassin|mordred|oberon|minion)\.webp$/);
    if (req.method === 'GET' && roleImg) {
      return serveFile(res, 'roles/' + roleImg[1] + '.webp', 'image/webp');
    }
    if (req.method === 'GET' && pathname === '/api/rooms') {
      return sendJson(res, 200, { rooms: publicRoomSummaries() });
    }
    if (req.method === 'GET' && pathname === '/api/events') {
      return handleEvents(req, res, url);
    }
    if (req.method === 'POST' && actions[pathname]) {
      const body = await readBody(req);
      return actions[pathname](body, res);
    }
    return fail(res, 404, '找不到这个地址');
  } catch (e) {
    return fail(res, 400, '请求有问题：' + e.message);
  }
});

server.listen(PORT, HOST, () => {
  console.log('阿瓦隆联机版已启动：http://0.0.0.0:' + PORT + '（朋友打开 http://你的公网IP:' + PORT + '）');
});
