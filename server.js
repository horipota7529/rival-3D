'use strict';
const express = require('express');
const http = require('http');
const path = require('path');
const fs = require('fs');
const crypto = require('crypto');
const { WebSocketServer } = require('ws');

const PORT = process.env.PORT || 3000;
const app = express();
app.disable('x-powered-by');
app.get('/healthz', (_req, res) => res.send('ok'));
app.use(express.static(path.join(__dirname, 'public')));

const server = http.createServer(app);
const wss = new WebSocketServer({ server, maxPayload: 65536 });

// ---- 武器テーブル（クライアントのWEAPONSと同じ値。ダメージ判定はサーバー側）----
const W = {
  ar:{damage:20,fireRate:110,pellets:1,range:90}, pistol:{damage:16,fireRate:180,pellets:1,range:70},
  shotgun:{damage:14,fireRate:650,pellets:6,range:26}, smg:{damage:13,fireRate:65,pellets:1,range:50},
  burst:{damage:18,fireRate:320,pellets:1,burstCount:3,range:95}, revolver:{damage:45,fireRate:520,pellets:1,range:85},
  sniper:{damage:85,fireRate:1100,pellets:1,range:160}, dual:{damage:15,fireRate:120,pellets:1,range:60},
  auto_shotty:{damage:11,fireRate:280,pellets:5,range:24}, minigun:{damage:11,fireRate:45,pellets:1,range:65},
  energy:{damage:28,fireRate:190,pellets:1,range:100}, rpg:{damage:95,fireRate:1400,pellets:1,range:110},
  dmr:{damage:42,fireRate:420,pellets:1,range:130}, lmg:{damage:15,fireRate:85,pellets:1,range:70},
  laser_pistol:{damage:22,fireRate:150,pellets:1,range:80}, railgun:{damage:110,fireRate:1600,pellets:1,range:200},
  scatter:{damage:18,fireRate:800,pellets:8,range:22}, machine_pistol:{damage:10,fireRate:55,pellets:1,range:40},
  plasma:{damage:24,fireRate:140,pellets:1,range:85}, knife:{damage:60,fireRate:420,pellets:1,range:4},
  hand_cannon:{damage:60,fireRate:600,pellets:1,range:80}, vector:{damage:11,fireRate:48,pellets:1,range:45}, arc_rifle:{damage:30,fireRate:230,pellets:1,range:115},
  katana:{damage:75,fireRate:520,pellets:1,range:4.5}, grenade:{damage:80,fireRate:200,pellets:1,range:30}, saber:{damage:40,fireRate:240,pellets:1,range:4.2}
};
const HEAD_MULT = 1.8;
const C4 = [{x:-26,z:-26},{x:26,z:26},{x:-26,z:26},{x:26,z:-26}];
const SIDE4 = [{x:-27,z:0},{x:27,z:0},{x:0,z:-27},{x:0,z:27}];
const MAPDEF = {
  arena:{sp:[{x:-6,z:24},{x:6,z:24},{x:-6,z:-24},{x:6,z:-24}]},
  construction:{sp:[{x:-24,z:24},{x:24,z:24},{x:-24,z:-24},{x:24,z:-24}]},
  station:{sp:[{x:-24,z:24},{x:24,z:24},{x:-24,z:-24},{x:24,z:-24}]},
  docks:{sp:C4},
  battlefield:{lava:true,sp:[{x:-14,z:0},{x:14,z:0},{x:0,z:8},{x:0,z:-8}]},
  sniper_tower:{sp:SIDE4}, maze:{sp:C4}, skyscraper:{sp:SIDE4},
  canyon:{sp:[{x:-14,z:-26},{x:14,z:26},{x:14,z:-26},{x:-14,z:26}]}, ruins:{sp:C4}, snow:{sp:C4}, space:{sp:SIDE4}, cave:{sp:C4}, neon_city:{sp:SIDE4}
};
const MAPS = Object.keys(MAPDEF);
const RULESET = { normal:null, sniper:new Set(['sniper','dmr','railgun']), melee:new Set(['knife','katana','saber']), lowgrav:null, fast:null };
const ROUND_SEC = 90, MG_SEC = 150;
const GAMES = ['battle', 'tag', 'shine', 'zones'];
const gameSec = room => (room.game === 'battle' ? MATCH_SEC : MG_SEC);
const scoreOf = (room, p) => (room.game === 'battle' ? p.kills : (p.pts || 0));
const MAX_PLAYERS = 16, MATCH_SEC = 180, RESPAWN_MS = 3000, INVULN_MS = 1500, RESULT_MS = 6000;

const rooms = new Map();
let nextId = 1;
const MAX_CP = 10;
const TEAM_MODES = ['ffa', 'coop', 'teams'];
const BOT_NAMES = ['Rex', 'Nova', 'Kai', 'Zed', 'Luna', 'Max', 'Echo', 'Jett', 'Vex', 'Ryu'];
const BOT_SKINS = ['rival', 'crimson', 'forest', 'gold', 'purple', 'robo', 'devil', 'angel', 'ninja', 'space', 'cyber', 'royal', 'hacker'];
const BOT_POOL = ['ar', 'pistol', 'shotgun', 'smg', 'burst', 'energy', 'revolver', 'dual', 'plasma', 'lmg', 'dmr', 'sniper', 'laser_pistol', 'machine_pistol'];

const clamp = (v, a, b) => Math.max(a, Math.min(b, Number(v) || 0));
const send = (ws, o) => { if (ws && ws.readyState === 1) ws.send(JSON.stringify(o)); };
const bcast = (room, o, except) => { const s = JSON.stringify(o); for (const p of room.players.values()) if (p.ws && p.ws !== except && p.ws.readyState === 1) p.ws.send(s); };
const pub = p => ({ sh: p.shield || 0, tool: p.tool, kfx: p.kfx, id: p.id, name: p.name, x: p.x, y: p.y, z: p.z, yaw: p.yaw, hp: p.hp, dead: p.dead, kills: p.kills, skin: p.skin, acch: p.acch, accb: p.accb, title: p.title, lv: p.lv, wins: p.wins || 0, team: p.team || '', bot: !!p.bot, w: p.w });
const cleanName = n => String(n || 'Player').replace(/[<>]/g, '').trim().slice(0, 12) || 'Player';
const cleanId = (s, d) => (/^[a-z0-9_]{1,16}$/.test(String(s || '')) ? String(s) : d);
const cleanLv = n => Math.max(1, Math.min(99, Math.floor(Number(n) || 1)));
const cleanTitle = t => (/^[A-Za-z0-9]{1,8}$/.test(String(t || '')) ? String(t) : '');
const cleanSkin = s => (/^[a-z_]{1,16}$/.test(String(s || '')) ? String(s) : 'rival');
const humans = room => [...room.players.values()].filter(p => !p.bot);
function parseOpts(m) {
  const game = GAMES.includes(m.game) ? m.game : 'battle';
  const o = {
    game,
    rule: Object.prototype.hasOwnProperty.call(RULESET, m.rule) ? m.rule : 'normal',
    win: [0, 3, 5].includes(Number(m.win)) ? Number(m.win) : 0,
    tm: TEAM_MODES.includes(m.tm) ? m.tm : 'ffa',
    cp: Math.max(0, Math.min(MAX_CP, Math.floor(Number(m.cp) || 0))),
    cpLv: Math.max(1, Math.min(5, Math.floor(Number(m.cpLv) || 3)))
  };
  if (game !== 'battle') { o.win = 0; o.tm = 'ffa'; o.cp = 0; o.rule = 'normal'; }
  return o;
}
function makeCode() {
  for (let i = 0; i < 100; i++) { const c = String(Math.floor(1000 + Math.random() * 9000)); if (!rooms.has(c)) return c; }
  return null;
}
function spawnFor(room) {
  const list = MAPDEF[room.map].sp;
  const others = [...room.players.values()].filter(p => !p.dead);
  let best = list[0], bd = -1;
  for (const s of list) {
    const d = others.length ? Math.min(...others.map(o => Math.hypot(o.x - s.x, o.z - s.z))) : Math.random();
    if (d > bd) { bd = d; best = s; }
  }
  return { x: best.x, y: 0, z: best.z };
}
// ---- チーム ----
function teamForNew(room) {
  if (room.tm === 'ffa') return '';
  if (room.tm === 'coop') return 'A';
  let a = 0, b = 0; for (const p of room.players.values()) { if (p.team === 'A') a++; else if (p.team === 'B') b++; }
  return a <= b ? 'A' : 'B';
}
function assignTeams(room) {
  const all = [...room.players.values()];
  if (room.tm === 'ffa') { all.forEach(p => { p.team = ''; }); return; }
  if (room.tm === 'coop') { all.forEach(p => { p.team = p.bot ? 'B' : 'A'; }); return; }
  let a = 0, b = 0; all.forEach(p => { if (a <= b) { p.team = 'A'; a++; } else { p.team = 'B'; b++; } });
}
const isEnemy = (room, a, b) => a !== b && (room.tm === 'ffa' || a.team !== b.team);
function botWeapon(room, lv) {
  const allowed = RULESET[room.rule];
  const pool = allowed ? [...allowed] : BOT_POOL.filter(id => !(id === 'sniper' && lv < 4) && !(id === 'dmr' && lv < 3));
  return pool[Math.floor(Math.random() * pool.length)];
}
function syncBots(room) {
  for (const p of [...room.players.values()]) if (p.bot) { clearTimeout(p.respawnTimer); room.players.delete(p.id); }
  for (let i = 0; i < room.cp; i++) {
    const sp = spawnFor(room), id = nextId++;
    room.players.set(id, { id, ws: null, bot: true, name: 'CP ' + BOT_NAMES[i % BOT_NAMES.length], skin: BOT_SKINS[Math.floor(Math.random() * BOT_SKINS.length)], acch: 'none', accb: 'none', title: '',
      lv: room.cpLv, w: botWeapon(room, room.cpLv), ...sp, yaw: Math.atan2(sp.x, sp.z), hp: 100, dead: false, kills: 0, wins: 0, invulnUntil: 0, lastShot: {}, lastAttacker: null, respawnTimer: null, team: '' });
  }
  assignTeams(room);
}
function addPlayer(room, ws, name, skin, ex) {
  ex = ex || {};
  const sp = spawnFor(room);
  const p = { id: nextId++, ws, name: cleanName(name), skin: cleanSkin(skin), acch: cleanId(ex.acch, 'none'), accb: cleanId(ex.accb, 'none'), title: cleanTitle(ex.title), lv: cleanLv(ex.lv), tool: cleanId(ex.tool, 'none'), kfx: cleanId(ex.kfx, 'default'), shield: 0, barrierUntil: 0, pts: 0, ...sp, yaw: Math.atan2(sp.x, sp.z),
    hp: 100, dead: false, kills: 0, wins: 0, invulnUntil: 0, lastShot: {}, lastAttacker: null, respawnTimer: null, team: teamForNew(room) };
  room.players.set(p.id, p); ws.player = p; ws.room = room;
  return p;
}
function startRoomTimers(room) {
  room.timeLeft = room.win > 0 ? ROUND_SEC : gameSec(room); room.ended = false;
  room.tick = setInterval(() => {
    if (room.win > 0) {
      if (room.phase !== 'play') return;
      room.timeLeft -= 1; bcast(room, { t: 'time', left: room.timeLeft });
      if (room.timeLeft <= 0) { if (room.tm === 'ffa') endRound(room, null, true); else endRoundTeam(room, null, true); }
      return;
    }
    if (room.ended) return;
    if (room.game !== 'battle') mgTick(room);
    if (room.ended) return;
    room.timeLeft -= 1; bcast(room, { t: 'time', left: room.timeLeft });
    if (room.timeLeft <= 0) endMatch(room);
  }, 1000);
}
function legacyReset(room) {
  for (const p of room.players.values()) {
    clearTimeout(p.respawnTimer);
    Object.assign(p, spawnFor(room), { hp: 100, dead: false, kills: 0, pts: 0, shield: 0, lastAttacker: null, invulnUntil: Date.now() + INVULN_MS });
  }
  room.timeLeft = gameSec(room); room.ended = false; mgInit(room);
  if (room.game !== 'battle') miniStartMsg(room); else bcast(room, { t: 'reset', players: [...room.players.values()].map(pub) });
  bcast(room, { t: 'time', left: room.timeLeft });
}
function endMatch(room) {
  if (room.game !== 'battle') { endMini(room); return; }
  room.ended = true;
  const all = [...room.players.values()];
  const scores = all.map(p => ({ id: p.id, name: p.name, kills: scoreOf(room, p), team: p.team })).sort((a, b) => b.kills - a.kills);
  const teamKills = { A: 0, B: 0 }; all.forEach(p => { if (p.team === 'A' || p.team === 'B') teamKills[p.team] += p.kills; });
  bcast(room, { t: 'end', scores, teamKills, game: room.game });
  room.resetTimer = setTimeout(() => { if (rooms.has(room.code) && room.win === 0) legacyReset(room); }, RESULT_MS);
}
// ---- 先取ラウンド制 ----
function assignSpawns(room) {
  const list = [...MAPDEF[room.map].sp].sort(() => Math.random() - 0.5);
  const byTeam = { A: list.filter((_, i) => i % 2 === 0), B: list.filter((_, i) => i % 2 === 1) };
  const idx = { A: 0, B: 0, '': 0 };
  for (const p of room.players.values()) {
    const l = (room.tm !== 'ffa' && byTeam[p.team] && byTeam[p.team].length) ? byTeam[p.team] : list;
    const k = room.tm !== 'ffa' ? p.team : '';
    const s = l[idx[k]++ % l.length]; clearTimeout(p.respawnTimer);
    Object.assign(p, { x: s.x, y: 0, z: s.z, yaw: Math.atan2(s.x, s.z), hp: 100, dead: false, shield: 0, lastAttacker: null, invulnUntil: Date.now() + INVULN_MS });
  }
}
function startRound(room) {
  clearTimeout(room.resetTimer); assignSpawns(room);
  room.phase = 'play'; room.timeLeft = ROUND_SEC;
  bcast(room, { t: 'round', n: room.round, players: [...room.players.values()].map(pub) });
  bcast(room, { t: 'time', left: room.timeLeft });
}
function roundScores(room) { return [...room.players.values()].map(p => ({ id: p.id, name: p.name, wins: p.wins, kills: p.kills, team: p.team })); }
function afterRound(room, overWinner) {
  if (overWinner) {
    room.phase = 'over';
    room.resetTimer = setTimeout(() => {
      if (!rooms.has(room.code)) return;
      for (const p of room.players.values()) { p.wins = 0; p.kills = 0; }
      room.teamWins = { A: 0, B: 0 }; room.round = 1;
      if (room.players.size >= 2) startRound(room); else room.phase = 'wait';
    }, 7000);
  } else {
    room.resetTimer = setTimeout(() => { if (!rooms.has(room.code)) return; room.round += 1; if (room.players.size >= 2) startRound(room); else room.phase = 'wait'; }, 4000);
  }
}
function endRound(room, winner, timeout) {
  if (room.phase !== 'play') return;
  if (!winner && timeout) {
    const alive = [...room.players.values()].filter(p => !p.dead).sort((a, b) => b.hp - a.hp);
    if (alive.length && (alive.length === 1 || alive[0].hp > alive[1].hp)) winner = alive[0];
  }
  room.phase = 'between';
  if (winner) winner.wins += 1;
  const scores = roundScores(room);
  bcast(room, { t: 'roundEnd', round: room.round, winner: winner ? winner.id : null, winnerName: winner ? winner.name : '', scores, flawless: !!winner && winner.hp >= 100 });
  const over = !!winner && winner.wins >= room.win;
  if (over) bcast(room, { t: 'matchOver', winner: winner.id, winnerName: winner.name, scores });
  afterRound(room, over);
}
function endRoundTeam(room, team, timeout) {
  if (room.phase !== 'play') return;
  if (!team && timeout) {
    const hp = { A: 0, B: 0 }; for (const p of room.players.values()) if (!p.dead && hp[p.team] !== undefined) hp[p.team] += p.hp;
    team = hp.A > hp.B ? 'A' : hp.B > hp.A ? 'B' : null;
  }
  room.phase = 'between';
  if (team) room.teamWins[team] += 1;
  const scores = roundScores(room);
  bcast(room, { t: 'roundEnd', round: room.round, team, teamWins: room.teamWins, winner: null, winnerName: team ? 'チーム' + team : '', scores });
  const over = !!team && room.teamWins[team] >= room.win;
  if (over) bcast(room, { t: 'matchOver', team, teamWins: room.teamWins, winner: null, winnerName: 'チーム' + team, scores });
  afterRound(room, over);
}
function checkRound(room) {
  if (room.win <= 0 || room.phase !== 'play' || room.players.size < 2) return;
  const alive = [...room.players.values()].filter(p => !p.dead);
  if (room.tm === 'ffa') { if (alive.length <= 1) endRound(room, alive[0] || null, false); return; }
  const teams = new Set(alive.map(p => p.team)); if (teams.size <= 1) endRoundTeam(room, [...teams][0] || null, false);
}
function restartMatch(room) {
  clearTimeout(room.resetTimer);
  for (const p of room.players.values()) { p.wins = 0; p.kills = 0; }
  room.round = 1; room.teamWins = { A: 0, B: 0 };
  if (room.win > 0) { room.timeLeft = ROUND_SEC; if (room.players.size >= 2) startRound(room); else room.phase = 'wait'; }
  else { room.phase = 'play'; legacyReset(room); }
}
function removePlayer(ws) {
  const room = ws.room, p = ws.player;
  if (!room || !p) return;
  clearTimeout(p.respawnTimer);
  room.players.delete(p.id); ws.room = null; ws.player = null;
  bcast(room, { t: 'pleave', id: p.id });
  if (room.game === 'shine' && room.holder === p.id) { room.holder = null; room.shine = { x: p.x, z: p.z }; }
  if (room.game === 'tag' && room.oni === p.id) { const h0 = humans(room); room.oni = h0.length ? h0[0].id : null; }
  const hs = humans(room);
  if (hs.length === 0) { for (const q of room.players.values()) clearTimeout(q.respawnTimer); clearInterval(room.tick); clearTimeout(room.resetTimer); rooms.delete(room.code); return; }
  if (room.host === p.id) { room.host = hs[0].id; bcast(room, { t: 'host', id: room.host }); }
  if (room.win > 0) { if (room.players.size < 2) { clearTimeout(room.resetTimer); room.phase = 'wait'; } else checkRound(room); }
}
function joinedMsg(room, p) {
  return { t: 'joined', code: room.code, map: room.map, id: p.id, spawn: { x: p.x, y: p.y, z: p.z }, timeLeft: room.timeLeft, players: [...room.players.values()].map(pub),
    rule: room.rule, win: room.win, round: room.round, host: room.host, dead: p.dead, tm: room.tm, cp: room.cp, cpLv: room.cpLv, teamWins: room.teamWins, mini: room.game !== 'battle' ? { type: room.game, state: mgState(room) } : null };
}
function applyDmg(target, dmg) {
  if ((target.barrierUntil || 0) > Date.now()) return 0;
  const ab = Math.min(target.shield || 0, dmg); target.shield = (target.shield || 0) - ab;
  target.hp = Math.max(0, target.hp - (dmg - ab)); return dmg;
}
function killPlayer(room, target, killer, w, head) {
  if (target.dead) return;
  target.dead = true; target.hp = 0; target.shield = 0;
  if (killer) killer.kills += 1;
  bcast(room, { t: 'kill', killer: killer ? killer.id : null, victim: target.id, killerName: killer ? killer.name : '溶岩', victimName: target.name, w, kills: killer ? killer.kills : 0, head: !!head, fx: killer && killer.kfx ? killer.kfx : 'default' });
  if (room.win > 0) { checkRound(room); return; }
  target.respawnTimer = setTimeout(() => {
    if (!room.players.has(target.id) || room.ended) return;
    Object.assign(target, spawnFor(room), { hp: 100, dead: false, lastAttacker: null, invulnUntil: Date.now() + INVULN_MS });
    bcast(room, { t: 'respawn', id: target.id, x: target.x, y: 0, z: target.z, hp: 100 });
  }, RESPAWN_MS);
}
function handleHit(ws, m) {
  const room = ws.room, me = ws.player;
  if (!room || !me || me.dead) return;
  if (room.win > 0 ? room.phase !== 'play' : room.ended) return;
  const wp = W[m.w];
  const target = room.players.get(Number(m.target));
  if (!wp || !target || target === me || target.dead) return;
  if (!isEnemy(room, me, target)) return;
  if (room.game === 'tag' || room.game === 'shine') return;
  const allowed = RULESET[room.rule];
  if (allowed && !allowed.has(m.w) && m.w !== 'grenade') return;
  if (Date.now() < target.invulnUntil) return;
  const maxShots = wp.burstCount || wp.pellets || 1;
  const n = Math.max(1, Math.min(maxShots, Math.floor(Number(m.n) || 1)));
  const heads = Math.max(0, Math.min(n, Math.floor(Number(m.h) || 0)));
  const now = Date.now(), lk = m.w + ':' + target.id;
  if (now - (me.lastShot[lk] || 0) < wp.fireRate * 0.6) return;
  me.lastShot[lk] = now;
  const dist = Math.hypot(me.x - target.x, me.z - target.z);
  if (dist > wp.range * 1.15 + 6) return;
  let dmg = Math.round(wp.damage * ((n - heads) + heads * HEAD_MULT) * (m.pc ? 0.65 : 1));
  dmg = applyDmg(target, dmg);
  target.lastAttacker = { id: me.id, w: m.w, t: now };
  bcast(room, { t: 'dmg', target: target.id, hp: target.hp, sh: target.shield || 0, by: me.id, dmg, head: heads > 0 });
  if (target.hp <= 0) killPlayer(room, target, me, m.w, heads > 0);
}
// ホストクライアントが動かすCPの攻撃を検証して反映
function handleBotHit(ws, m) {
  const room = ws.room, host = ws.player;
  if (!room || !host || room.host !== host.id) return;
  if (room.win > 0 ? room.phase !== 'play' : room.ended) return;
  const bot = room.players.get(Number(m.bot));
  if (!bot || !bot.bot || bot.dead) return;
  const wp = W[bot.w]; if (!wp) return;
  const now = Date.now(); if (now - (bot.lastShotT || 0) < wp.fireRate * 0.5) return; bot.lastShotT = now;
  const target = room.players.get(Number(m.target));
  if (!target || target === bot || target.dead || !isEnemy(room, bot, target)) return;
  if (Math.hypot(bot.x - target.x, bot.z - target.z) > wp.range * 1.15 + 12) return;
  bcast(room, { t: 'shot', id: bot.id, w: bot.w, e: [target.x, target.y + 1.3, target.z], tr: 'default' }, ws);
  let dmg = Math.round(Number(m.dmg) || 0); if (dmg <= 0 || now < target.invulnUntil) return;
  dmg = Math.min(dmg, Math.ceil(wp.damage * (wp.burstCount || wp.pellets || 1) * HEAD_MULT * 1.3));
  dmg = applyDmg(target, dmg); target.lastAttacker = { id: bot.id, w: bot.w, t: now };
  bcast(room, { t: 'dmg', target: target.id, hp: target.hp, sh: target.shield || 0, by: bot.id, dmg, head: false });
  if (target.hp <= 0) killPlayer(room, target, bot, bot.w, false);
}

// ---- ミニゲーム（鬼ごっこ / いただきシャイン / 陣取り） ----
function mgInit(room) {
  room.oni = null; room.tagImmune = 0; room.safeId = null; room.safeUntil = 0; room.shine = null; room.holder = null; room.stealLock = 0; room.zones = null;
  for (const p of room.players.values()) p.pts = 0;
  const hs = humans(room), sp = MAPDEF[room.map].sp;
  if (room.game === 'tag' && hs.length) room.oni = hs[Math.floor(Math.random() * hs.length)].id;
  if (room.game === 'shine') { const s = sp[Math.floor(Math.random() * sp.length)]; room.shine = { x: s.x, z: s.z }; }
  if (room.game === 'zones') room.zones = sp.slice(0, 3).map(s => ({ x: s.x, z: s.z, owner: null, claim: null, prog: 0 }));
}
function mgState(room) {
  const scores = {}; for (const p of room.players.values()) scores[p.id] = p.pts || 0;
  return { oni: room.oni, holder: room.holder, shine: room.shine ? { x: room.shine.x, z: room.shine.z } : null, zones: room.zones ? room.zones.map(z => ({ x: z.x, z: z.z, owner: z.owner })) : null, scores };
}
function miniStartMsg(room) {
  bcast(room, { t: 'miniStart', type: room.game, state: mgState(room), players: [...room.players.values()].map(pub) });
  bcast(room, { t: 'time', left: room.timeLeft });
}
function mgBroadcast(room) { bcast(room, { t: 'mini', state: mgState(room) }); }
function mgTick(room) {
  if (room.game === 'tag') { for (const p of humans(room)) if (p.id !== room.oni) p.pts = (p.pts || 0) + 1; }
  else if (room.game === 'shine') { const h = room.holder && room.players.get(room.holder); if (h) h.pts = (h.pts || 0) + 1; }
  else if (room.game === 'zones' && room.zones) {
    for (const z of room.zones) {
      const inside = humans(room).filter(p => !p.dead && Math.hypot(p.x - z.x, p.z - z.z) < 5);
      if (inside.length === 1) {
        const c = inside[0].id;
        if (z.owner !== c) { if (z.claim !== c) { z.claim = c; z.prog = 0; } z.prog += 1; if (z.prog >= 3) { z.owner = c; z.prog = 0; z.claim = null; } } else { z.prog = 0; z.claim = null; }
      } else if (inside.length === 0) { z.prog = 0; z.claim = null; }
      if (z.owner) { const o = room.players.get(z.owner); if (o) o.pts = (o.pts || 0) + 1; }
    }
  }
  mgBroadcast(room);
}
function mgMove(room, p) {
  const now = Date.now();
  if (room.game === 'tag' && p.id === room.oni && now > room.tagImmune) {
    for (const q of humans(room)) {
      if (q === p || (q.id === room.safeId && now < room.safeUntil)) continue;
      if (Math.hypot(q.x - p.x, q.z - p.z) < 2.3 && Math.abs(q.y - p.y) < 2.2) { room.oni = q.id; room.tagImmune = now + 2000; room.safeId = p.id; room.safeUntil = now + 3000; mgBroadcast(room); break; }
    }
  } else if (room.game === 'shine') {
    if (!room.holder && room.shine) { if (Math.hypot(room.shine.x - p.x, room.shine.z - p.z) < 2.4) { room.holder = p.id; room.stealLock = now + 2500; mgBroadcast(room); } }
    else if (room.holder && room.holder !== p.id && now > room.stealLock) {
      const h = room.players.get(room.holder);
      if (h && Math.hypot(h.x - p.x, h.z - p.z) < 2.3 && Math.abs(h.y - p.y) < 2.2) { room.holder = p.id; room.stealLock = now + 2500; mgBroadcast(room); }
    }
  }
}
function endMini(room) {
  room.ended = true;
  const scores = [...room.players.values()].filter(p => !p.bot).map(p => ({ id: p.id, name: p.name, team: '', score: p.pts || 0 })).sort((a, b) => b.score - a.score);
  bcast(room, { t: 'miniEnd', type: room.game, scores, teamTop: null });
  room.resetTimer = setTimeout(() => { if (rooms.has(room.code) && room.game !== 'battle') legacyReset(room); }, RESULT_MS);
}
const weekKey = () => 'W' + Math.floor((Date.now() + 9 * 3600e3) / 604800e3);

// ---------------- アカウント（クラウドセーブ） ----------------
const DATA_DIR = process.env.DATA_DIR || path.join(__dirname, 'data');
const ACC_FILE = path.join(DATA_DIR, 'accounts.json');
let accounts = {};
try { accounts = JSON.parse(fs.readFileSync(ACC_FILE, 'utf8')); } catch { accounts = {}; }
let persistTimer = null;
function persist() {
  clearTimeout(persistTimer);
  persistTimer = setTimeout(() => {
    try { fs.mkdirSync(DATA_DIR, { recursive: true }); const tmp = ACC_FILE + '.tmp'; fs.writeFileSync(tmp, JSON.stringify(accounts)); fs.renameSync(tmp, ACC_FILE); }
    catch (e) { console.error('persist failed:', e.message); }
  }, 500);
}
const onlineUsers = new Map();
const sha = s => crypto.createHash('sha256').update(s).digest('hex');
const userOk = u => /^[A-Za-z0-9_-]{3,16}$/.test(u || '');
function hashPw(pw, salt) {
  return new Promise((resolve, reject) => crypto.scrypt(pw, salt, 32, (e, k) => (e ? reject(e) : resolve(k.toString('hex')))));
}
function issueToken(acc) {
  const token = crypto.randomBytes(24).toString('hex');
  acc.tokens = [...(acc.tokens || []), sha(token)].slice(-5);
  return token;
}
function validData(d) { return d && typeof d === 'object' && !Array.isArray(d) && JSON.stringify(d).length <= 30000; }

function friendList(ws) {
  const acc = accounts[ws.user];
  return (acc.friends || []).map(k => { const f = accounts[k]; if (!f) return null; const w = onlineUsers.get(k); return { user: f.user, online: !!w }; }).filter(Boolean);
}
async function handleAuth(ws, m) {
  const now = Date.now();
  if (now - (ws.lastAuth || 0) < 700) return send(ws, { t: 'auth', ok: false, action: m.t, err: '操作が早すぎます。少し待ってください' });
  ws.lastAuth = now;
  const user = String(m.user || '');
  if (m.t === 'register') {
    if (!userOk(user)) return send(ws, { t: 'auth', ok: false, action: 'register', err: 'ユーザー名は英数字・_・-の3〜16文字です' });
    const pass = String(m.pass || '');
    if (pass.length < 6 || pass.length > 64) return send(ws, { t: 'auth', ok: false, action: 'register', err: 'パスワードは6文字以上です' });
    const key = user.toLowerCase();
    if (accounts[key]) return send(ws, { t: 'auth', ok: false, action: 'register', err: 'そのユーザー名は使われています' });
    const salt = crypto.randomBytes(16).toString('hex');
    const acc = { user, salt, hash: await hashPw(pass, salt), tokens: [], data: validData(m.data) ? m.data : null, created: now };
    if (accounts[key]) return;
    accounts[key] = acc; const token = issueToken(acc); persist();
    ws.user = key; onlineUsers.set(key, ws); send(ws, { t: 'auth', ok: true, action: 'register', user: acc.user, token, data: acc.data });
  } else if (m.t === 'login') {
    const acc = accounts[user.toLowerCase()];
    const ok = acc && crypto.timingSafeEqual(Buffer.from(await hashPw(String(m.pass || ''), acc.salt), 'hex'), Buffer.from(acc.hash, 'hex'));
    if (!ok) return send(ws, { t: 'auth', ok: false, action: 'login', err: 'ユーザー名かパスワードが違います' });
    const token = issueToken(acc); persist();
    ws.user = user.toLowerCase(); onlineUsers.set(ws.user, ws); send(ws, { t: 'auth', ok: true, action: 'login', user: acc.user, token, data: acc.data });
  } else if (m.t === 'resume') {
    const acc = accounts[user.toLowerCase()];
    if (!acc || !(acc.tokens || []).includes(sha(String(m.token || '')))) return send(ws, { t: 'auth', ok: false, action: 'resume', err: 'expired' });
    ws.user = user.toLowerCase(); onlineUsers.set(ws.user, ws); send(ws, { t: 'auth', ok: true, action: 'resume', user: acc.user, data: acc.data });
  }
}

wss.on('connection', ws => {
  ws.isAlive = true;
  ws.on('pong', () => { ws.isAlive = true; });
  ws.on('message', raw => {
    let m; try { m = JSON.parse(raw); } catch { return; }
    if (!m || typeof m.t !== 'string') return;
    switch (m.t) {
      case 'ping': send(ws, { t: 'pong' }); break;
      case 'register': case 'login': case 'resume': handleAuth(ws, m).catch(e => console.error('auth error', e.message)); break;
      case 'save': {
        const acc = ws.user && accounts[ws.user];
        if (!acc || !validData(m.data)) return;
        acc.data = m.data; persist(); send(ws, { t: 'saved' }); break;
      }
      case 'logout': {
        const acc = accounts[String(m.user || '').toLowerCase()];
        if (acc && m.token) acc.tokens = (acc.tokens || []).filter(h => h !== sha(String(m.token))), persist();
        ws.user = null; break;
      }
      case 'create': {
        if (ws.room) return;
        const code = makeCode();
        if (!code) return send(ws, { t: 'err', msg: '部屋を作成できませんでした' });
        const map = MAPS.includes(m.map) ? m.map : 'arena';
        const o = parseOpts(m);
        const room = { code, map, ...o, teamWins: { A: 0, B: 0 }, round: 1, phase: o.win > 0 ? 'wait' : 'play', host: null, lava: !!MAPDEF[map].lava, players: new Map(), timeLeft: MATCH_SEC, ended: false };
        room.timeLeft = gameSec(room);
        rooms.set(code, room); startRoomTimers(room);
        const p = addPlayer(room, ws, m.name, m.skin, m); room.host = p.id;
        syncBots(room); mgInit(room);
        send(ws, joinedMsg(room, p));
        if (room.win > 0 && room.players.size >= 2) startRound(room);
        break;
      }
      case 'join': {
        if (ws.room) return;
        const room = rooms.get(String(m.code || '').trim().toUpperCase());
        if (!room) return send(ws, { t: 'err', msg: 'その部屋は見つかりません' });
        if (humans(room).length >= MAX_PLAYERS) return send(ws, { t: 'err', msg: '部屋が満員です' });
        const midRound = room.win > 0 && room.phase === 'play' && room.players.size >= 2;
        const p = addPlayer(room, ws, m.name, m.skin, m);
        if (midRound) p.dead = true;
        send(ws, joinedMsg(room, p));
        bcast(room, { t: 'pjoin', p: pub(p) }, ws);
        if (room.win > 0 && room.phase === 'wait' && room.players.size >= 2) startRound(room);
        break;
      }
      case 'rules': {
        const room = ws.room, p = ws.player;
        if (!room || !p || room.host !== p.id) return;
        Object.assign(room, parseOpts(m));
        syncBots(room); mgInit(room);
        bcast(room, { t: 'rules', rule: room.rule, win: room.win, tm: room.tm, cp: room.cp, cpLv: room.cpLv, mini: room.game !== 'battle' ? { type: room.game } : null, players: [...room.players.values()].map(pub) });
        restartMatch(room); break;
      }
      case 'bots': {
        const room = ws.room, p = ws.player;
        if (!room || !p || room.host !== p.id || !Array.isArray(m.l)) return;
        const out = [];
        for (const e of m.l.slice(0, 30)) {
          if (!Array.isArray(e)) continue;
          const bot = room.players.get(Number(e[0])); if (!bot || !bot.bot || bot.dead) continue;
          bot.x = clamp(e[1], -46, 46); bot.y = clamp(e[2], -30, 40); bot.z = clamp(e[3], -46, 46); bot.yaw = Number(e[4]) || 0;
          if (room.lava && bot.y < -5) { const la = bot.lastAttacker, kp = la && Date.now() - la.t < 6000 ? room.players.get(la.id) : null; killPlayer(room, bot, kp || null, kp ? la.w : 'lava', false); continue; }
          out.push([bot.id, bot.x, bot.y, bot.z, bot.yaw]);
        }
        if (out.length) bcast(room, { t: 'bs', l: out }, ws);
        break;
      }
      case 'bhit': handleBotHit(ws, m); break;
      case 's': {
        const p = ws.player; if (!p || p.dead) return;
        p.x = clamp(m.x, -46, 46); p.y = clamp(m.y, -30, 40); p.z = clamp(m.z, -46, 46); p.yaw = Number(m.yaw) || 0;
        if (ws.room.lava && p.y < -5) {
          const la = p.lastAttacker, kp = la && Date.now() - la.t < 6000 ? ws.room.players.get(la.id) : null;
          killPlayer(ws.room, p, kp || null, kp ? la.w : 'lava', false); return;
        }
        if (ws.room.game !== 'battle') mgMove(ws.room, p);
        bcast(ws.room, { t: 's', id: p.id, x: p.x, y: p.y, z: p.z, yaw: p.yaw, pitch: Number(m.pitch) || 0, c: m.c ? 1 : 0 }, ws); break;
      }
      case 'shot': {
        const p = ws.player; if (!p || p.dead || !W[m.w] || !Array.isArray(m.e) || m.e.length !== 3) return;
        bcast(ws.room, { t: 'shot', id: p.id, w: m.w, e: m.e.map(Number), tr: cleanId(m.tr, 'default') }, ws); break;
      }
      case 'hit': handleHit(ws, m); break;
      case 'chat': {
        const p = ws.player; if (!p) return;
        const now = Date.now(); if (now - (p.lastChat || 0) < 700) return; p.lastChat = now;
        const msg = String(m.msg || '').replace(/[<>]/g, '').trim().slice(0, 60);
        if (msg) bcast(ws.room, { t: 'chat', id: p.id, name: p.name, msg }); break;
      }
      case 'tool': {
        const room = ws.room, p = ws.player; if (!room || !p || p.dead) return;
        const now = Date.now(); p.toolAt = p.toolAt || {}; if (now - (p.toolAt[m.k] || 0) < 4000) return; p.toolAt[m.k] = now;
        if (m.k === 'heal') { p.hp = Math.min(100, p.hp + 50); bcast(room, { t: 'vitals', id: p.id, hp: p.hp, sh: p.shield || 0 }); }
        else if (m.k === 'shield') { p.shield = Math.min(60, Math.max(p.shield || 0, 40)); bcast(room, { t: 'vitals', id: p.id, hp: p.hp, sh: p.shield }); }
        else if (m.k === 'cloak') bcast(room, { t: 'cloakFx', id: p.id }, ws);
        else if (m.k === 'barrier') p.barrierUntil = now + 2000;
        break;
      }
      case 'throw': {
        const room = ws.room, p = ws.player; if (!room || !p || p.dead || !['grenade', 'smoke', 'flash'].includes(m.kind) || !Array.isArray(m.p) || !Array.isArray(m.v)) return;
        const now = Date.now(); if (now - (p.lastThrow || 0) < 1000) return; p.lastThrow = now;
        bcast(room, { t: 'throwFx', id: p.id, kind: m.kind, p: m.p.slice(0, 3).map(Number), v: m.v.slice(0, 3).map(Number) }, ws); break;
      }
      case 'boom': {
        const room = ws.room, p = ws.player; if (!room || !p || p.dead || !['grenade', 'smoke', 'flash'].includes(m.kind)) return;
        const now = Date.now(); if (now - (p.lastBoom || 0) < 1200) return; p.lastBoom = now;
        const x = clamp(m.x, -60, 60), y = clamp(m.y, -10, 40), z = clamp(m.z, -60, 60);
        bcast(room, { t: 'boomFx', kind: m.kind, x, y, z });
        if (m.kind === 'grenade' && room.game !== 'tag' && room.game !== 'shine' && (room.win > 0 ? room.phase === 'play' : !room.ended)) {
          for (const q of [...room.players.values()]) {
            if (q.dead || now < q.invulnUntil) continue;
            if (q !== p && !isEnemy(room, p, q)) continue;
            const d = Math.hypot(q.x - x, q.y + 1 - y, q.z - z);
            const dmg0 = q === p ? (d < 4.5 ? Math.max(5, Math.round(40 * (1 - d / 4.5))) : 0) : (d < 5.5 ? Math.max(10, Math.round(80 * (1 - d / 5.5))) : 0);
            if (dmg0 <= 0) continue;
            const dmg = applyDmg(q, dmg0); q.lastAttacker = { id: p.id, w: 'grenade', t: now };
            bcast(room, { t: 'dmg', target: q.id, hp: q.hp, sh: q.shield || 0, by: p.id, dmg, head: false });
            if (q.hp <= 0) killPlayer(room, q, q === p ? null : p, 'grenade', false);
          }
        }
        break;
      }
      case 'pickup': {
        const room = ws.room, p = ws.player; if (!room || !p || p.dead || room.game === 'tag' || room.game === 'shine') return;
        const i = Math.floor(Number(m.i)); if (!(i >= 0 && i < 10)) return;
        room.pkAt = room.pkAt || {}; const now = Date.now(); if (now - (room.pkAt[i] || 0) < 20000) return; room.pkAt[i] = now;
        const type = ['heal', 'shield', 'ammo'][i % 3];
        if (type === 'heal') p.hp = Math.min(100, p.hp + 35); else if (type === 'shield') p.shield = Math.min(60, (p.shield || 0) + 25);
        bcast(room, { t: 'pkTaken', i }, ws);
        if (type !== 'ammo') bcast(room, { t: 'vitals', id: p.id, hp: p.hp, sh: p.shield || 0 });
        break;
      }
      case 'emote': {
        const room = ws.room, p = ws.player; if (!room || !p) return;
        const now = Date.now(); if (now - (p.lastEmote || 0) < 900) return; p.lastEmote = now;
        bcast(room, { t: 'emoteFx', id: p.id, e: cleanId(m.e, 'bounce') }, ws); break;
      }
      case 'score': {
        const acc = ws.user && accounts[ws.user]; if (!acc) return;
        const cat = String(m.cat || ''); if (!['onlineKills', 'onlineWins', 'cpKills', 'survival', 'ta'].includes(cat)) return;
        acc.scores = acc.scores || {}; const e = acc.scores[cat] || { v: 0, week: '' };
        if (['onlineKills', 'onlineWins', 'cpKills'].includes(cat)) {
          if (e.week !== weekKey()) { e.week = weekKey(); e.v = 0; }
          e.v += Math.max(0, Math.min(30, Math.floor(Number(m.add) || 0)));
        } else if (cat === 'survival') e.v = Math.max(e.v || 0, Math.min(999, Math.floor(Number(m.val) || 0)));
        else { const v = Number(m.val) || 0; if (v > 0 && v < 999 && (!e.v || v < e.v)) e.v = Math.round(v * 100) / 100; }
        acc.scores[cat] = e; persist(); break;
      }
      case 'lb': {
        const cat = String(m.cat || ''), cur = weekKey(), weekly = ['onlineKills', 'onlineWins', 'cpKills'].includes(cat);
        const rows = Object.values(accounts).map(a => { const e = a.scores && a.scores[cat]; return e && (!weekly || e.week === cur) && e.v > 0 ? [a.user, e.v] : null; }).filter(Boolean);
        rows.sort((a, b) => (cat === 'ta' ? a[1] - b[1] : b[1] - a[1]));
        send(ws, { t: 'lbr', cat, list: rows.slice(0, 10) }); break;
      }
      case 'fl_get': if (ws.user && accounts[ws.user]) send(ws, { t: 'fl', list: friendList(ws) }); break;
      case 'fl_add': {
        const acc = ws.user && accounts[ws.user]; if (!acc) return;
        const k = String(m.user || '').toLowerCase();
        if (!accounts[k] || k === ws.user) return send(ws, { t: 'fl', list: friendList(ws), err: 'そのユーザー名は見つかりません' });
        acc.friends = acc.friends || []; if (!acc.friends.includes(k) && acc.friends.length < 50) acc.friends.push(k);
        persist(); send(ws, { t: 'fl', list: friendList(ws) }); break;
      }
      case 'fl_del': {
        const acc = ws.user && accounts[ws.user]; if (!acc) return;
        const k = String(m.user || '').toLowerCase(); acc.friends = (acc.friends || []).filter(x => x !== k);
        persist(); send(ws, { t: 'fl', list: friendList(ws) }); break;
      }
      case 'fl_invite': {
        const acc = ws.user && accounts[ws.user]; const k = String(m.user || '').toLowerCase();
        if (!acc || !ws.room || !(acc.friends || []).includes(k)) return;
        const tw = onlineUsers.get(k); if (tw) send(tw, { t: 'invite', from: acc.user, code: ws.room.code }); break;
      }
      case 'leave': removePlayer(ws); break;
    }
  });
  ws.on('close', () => { if (ws.user && onlineUsers.get(ws.user) === ws) onlineUsers.delete(ws.user); removePlayer(ws); });
  ws.on('error', () => {});
});

setInterval(() => { wss.clients.forEach(ws => { if (!ws.isAlive) return ws.terminate(); ws.isAlive = false; ws.ping(); }); }, 30000);
server.listen(PORT, () => console.log(`RIVALS 3D server listening on :${PORT}`));
