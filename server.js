'use strict';
/* =========================================================
   RUMBLE BRAWL 3D - Online authoritative game server
   ========================================================= */
const express = require('express');
const http = require('http');
const path = require('path');
const { Server } = require('socket.io');

const app = express();
const server = http.createServer(app);
const io = new Server(server);
app.use(express.static(path.join(__dirname, 'public')));
app.get('/health', (req, res) => res.send('ok'));
const PORT = process.env.PORT || 3000;

/* ===================== SETTINGS ===================== */
const TICK_RATE = 30;            // physics updates per second
const SEND_EVERY = 2;            // send snapshot every N ticks (15/s)
const DT = 1 / TICK_RATE;
const MAX_PLAYERS = 20;          // per room
const MATCH_TIME = 300;          // 5 minutes
const HEARTS = 3;
const LOBBY_WAIT = 180;           // seconds before match auto-starts
const COUNTDOWN = 3;
const RESULTS_TIME = 12;
const FILL_WITH_BOTS = true;     // fill empty slots with bots
const GRID = 18;
const TS = 2;
const COWS = 3;
const RATS = 5;
const SAFE_MIN = 7, SAFE_MAX = 10; // center tiles that never crumble

const WEAPON_LIST = ['punch', 'bat', 'hammer'];
const WEAPONS = {
  punch:  { range: 1.8, arc: Math.PI * 0.5, force: 9,  up: 5,  cd: 0.40, stun: 0.35, dmg: 8,  uses: -1, hitAt: 0.13 },
  bat:    { range: 2.5, arc: Math.PI * 0.8, force: 14, up: 6,  cd: 0.70, stun: 0.55, dmg: 14, uses: 10, hitAt: 0.13 },
  hammer: { range: 2.7, arc: Math.PI * 0.6, force: 19, up: 10, cd: 1.10, stun: 0.80, dmg: 22, uses: 6,  hitAt: 0.18 }
};
const BOT_NAMES = ['Flip Bunny', 'Cherry', 'Spotted Owl', 'Fancy Duck', 'Bizza', 'Noodle', 'Pixel', 'Turbo', 'Mochi', 'Rocket',
  'Waffle', 'Ziggy', 'Bean', 'Captain K', 'Jelly', 'Sparky', 'Tofu', 'Blaze', 'Pudding', 'Nacho'];

/* ===================== MAP ===================== */
const MAP = {
  trees:     [[2, 2], [2, 15], [15, 2], [15, 15], [4, 7], [13, 10], [6, 13], [11, 4], [1, 10], [16, 7]],
  bushes:    [[3, 4], [14, 13], [4, 13], [13, 4], [8, 16], [9, 1]],
  rocks:     [[6, 4], [11, 13], [16, 12], [1, 5], [12, 15], [5, 2]],
  mushrooms: [[5, 9], [12, 8], [9, 5], [8, 12]],
  cave: { minX: -3, maxX: 3, minZ: -1.9, maxZ: 1.9, wall: 0.6, height: 2.6, roofY: 3.0 }
};

const tW = i => (i - GRID / 2 + 0.5) * TS;
const wT = x => Math.floor(x / TS + GRID / 2);
const r2 = v => Math.round(v * 100) / 100;
function lerpAngle(a, b, t) { const d = ((b - a + Math.PI) % (Math.PI * 2) + Math.PI * 2) % (Math.PI * 2) - Math.PI; return a + d * t; }
function cleanName(n) { n = String(n || '').replace(/[^\w \-.]/g, '').trim().slice(0, 14); return n || 'Player' + Math.floor(Math.random() * 1000); }

const CIRCLES = [];
MAP.trees.forEach(([i, j]) => CIRCLES.push({ x: tW(i), z: tW(j), r: 0.6, h: 4, i, j }));
MAP.bushes.forEach(([i, j]) => CIRCLES.push({ x: tW(i), z: tW(j), r: 1.1, h: 1.4, i, j }));
MAP.rocks.forEach(([i, j]) => CIRCLES.push({ x: tW(i), z: tW(j), r: 0.95, h: 1.3, i, j }));
const MUSHROOMS = MAP.mushrooms.map(([i, j]) => ({ x: tW(i), z: tW(j), i, j }));
const CAVE = MAP.cave;
const BOXES = [
  { minX: CAVE.minX, maxX: CAVE.maxX, minZ: CAVE.maxZ - CAVE.wall, maxZ: CAVE.maxZ },
  { minX: CAVE.minX, maxX: CAVE.maxX, minZ: CAVE.minZ, maxZ: CAVE.minZ + CAVE.wall }
];
const BLOCKED_TILES = new Set();
[...MAP.trees, ...MAP.bushes, ...MAP.rocks, ...MAP.mushrooms].forEach(([i, j]) => BLOCKED_TILES.add(i + ',' + j));
for (let i = SAFE_MIN; i <= SAFE_MAX; i++) for (let j = 8; j <= 9; j++) BLOCKED_TILES.add(i + ',' + j);

/* ===================== ROOM ===================== */
class Room {
  constructor(id, code, isPrivate) {
    this.id = id; this.code = code; this.isPrivate = isPrivate;
    this.players = new Map();
    this.nextId = 1; this.hostId = null;
    this.phase = 'lobby'; this.phaseT = LOBBY_WAIT;
    this.time = 0; this.startCount = 0;
    this.newArena();
  }
  emit(ev, data) { io.to(this.id).emit(ev, data); }
  humans() { const a = []; for (const p of this.players.values()) if (!p.bot) a.push(p); return a; }
  fighters() { const a = []; for (const p of this.players.values()) if (!p.spectator) a.push(p); return a; }

  /* ---------- arena ---------- */
  newArena() {
    this.tiles = Array.from({ length: GRID }, () => new Array(GRID).fill(0)); // 0 ok, 1 shaking, 2 gone
    this.shaking = [];
    this.pickups = []; this.pickupId = 1; this.pickupT = 3;
    this.animals = []; this.animalId = 1;
    for (let k = 0; k < COWS; k++) this.animals.push(this.makeAnimal('cow'));
    for (let k = 0; k < RATS; k++) this.animals.push(this.makeAnimal('rat'));
    this.elapsed = 0; this.timeLeft = MATCH_TIME; this.fallT = 2; this.elimCount = 0;
    this.emit('arena', { tiles: this.tiles });
  }
  inGrid(i, j) { return i >= 0 && j >= 0 && i < GRID && j < GRID; }
  isSolid(x, z) { const i = wT(x), j = wT(z); return this.inGrid(i, j) && this.tiles[i][j] !== 2; }
  isSafe(x, z) { const i = wT(x), j = wT(z); return this.inGrid(i, j) && this.tiles[i][j] === 0; }
  blocked(x, z) {
    for (const c of CIRCLES) { if (this.tiles[c.i][c.j] === 2) continue; if (Math.hypot(x - c.x, z - c.z) < c.r + 0.4) return true; }
    for (const b of BOXES) if (x > b.minX - 0.4 && x < b.maxX + 0.4 && z > b.minZ - 0.4 && z < b.maxZ + 0.4) return true;
    return false;
  }
  freeTiles() {
    const ok = [];
    for (let i = 0; i < GRID; i++) for (let j = 0; j < GRID; j++)
      if (this.tiles[i][j] === 0 && !BLOCKED_TILES.has(i + ',' + j)) ok.push([i, j]);
    return ok;
  }
  randomFreeTile(nearCenter) {
    const ok = this.freeTiles();
    if (!ok.length) return null;
    if (!nearCenter) return ok[Math.random() * ok.length | 0];
    let best = null, bd = 1e9;
    for (let n = 0; n < 6; n++) { const t = ok[Math.random() * ok.length | 0]; const d = Math.hypot(tW(t[0]), tW(t[1])); if (d < bd) { bd = d; best = t; } }
    return best;
  }
  crumbleOne() {
    const ok = [];
    for (let i = 0; i < GRID; i++) for (let j = 0; j < GRID; j++)
      if (this.tiles[i][j] === 0 && !(i >= SAFE_MIN && i <= SAFE_MAX && j >= SAFE_MIN && j <= SAFE_MAX)) ok.push([i, j]);
    if (!ok.length) return;
    let best = null, bd = -1;
    for (let n = 0; n < 6; n++) { const t = ok[Math.random() * ok.length | 0]; const d = Math.hypot(tW(t[0]), tW(t[1])); if (d > bd) { bd = d; best = t; } }
    this.tiles[best[0]][best[1]] = 1;
    this.shaking.push({ i: best[0], j: best[1], t: 1.4 });
    this.emit('tile', { i: best[0], j: best[1], s: 1 });
  }
  updateTiles() {
    for (let k = this.shaking.length - 1; k >= 0; k--) {
      const s = this.shaking[k];
      s.t -= DT;
      if (s.t <= 0) { this.tiles[s.i][s.j] = 2; this.emit('tile', { i: s.i, j: s.j, s: 2 }); this.shaking.splice(k, 1); }
    }
  }

  /* ---------- physics shared by players and animals ---------- */
  integrate(e, r) {
    e.vy -= 30 * DT;
    e.x += e.vx * DT; e.y += e.vy * DT; e.z += e.vz * DT;
    e.onGround = false;
    const inCave = e.x > CAVE.minX && e.x < CAVE.maxX && e.z > CAVE.minZ && e.z < CAVE.maxZ;
    if (e.vy <= 0) {
      if (inCave && e.y <= CAVE.roofY && e.y > CAVE.roofY - 0.8) { e.y = CAVE.roofY; e.vy = 0; e.onGround = true; }
      else if (e.y <= 0 && e.y > -0.8 && this.isSolid(e.x, e.z)) { e.y = 0; e.vy = 0; e.onGround = true; }
    } else if (inCave && e.y < CAVE.height && e.y + 1.5 > CAVE.height) { e.y = CAVE.height - 1.5; e.vy = 0; }
    this.resolveObstacles(e, r);
  }
  resolveObstacles(e, r) {
    if (e.y < -1) return;
    for (const c of CIRCLES) {
      if (this.tiles[c.i][c.j] === 2 || e.y > c.h) continue;
      const dx = e.x - c.x, dz = e.z - c.z, d = Math.hypot(dx, dz), R = c.r + r;
      if (d < R) { if (d < 1e-4) { e.x += R; continue; } e.x = c.x + dx / d * R; e.z = c.z + dz / d * R; }
    }
    if (e.y < CAVE.roofY - 0.15) {
      for (const b of BOXES) {
        const cx = Math.max(b.minX, Math.min(e.x, b.maxX)), cz = Math.max(b.minZ, Math.min(e.z, b.maxZ));
        const dx = e.x - cx, dz = e.z - cz, d = Math.hypot(dx, dz);
        if (d >= r) continue;
        if (d > 1e-4) { e.x = cx + dx / d * r; e.z = cz + dz / d * r; }
        else {
          const pens = [[e.x - b.minX + r, -1, 0], [b.maxX - e.x + r, 1, 0], [e.z - b.minZ + r, 0, -1], [b.maxZ - e.z + r, 0, 1]];
          pens.sort((a, c) => a[0] - c[0]);
          e.x += pens[0][1] * pens[0][0]; e.z += pens[0][2] * pens[0][0];
        }
      }
    }
  }

  /* ---------- players ---------- */
  freeColor() {
    const used = new Set([...this.players.values()].map(p => p.color));
    for (let c = 0; c < 20; c++) if (!used.has(c)) return c;
    return Math.random() * 20 | 0;
  }
  makePlayer(name, socket, bot) {
    return {
      id: this.nextId++, name, bot, socket, color: this.freeColor(), spectator: false,
      x: 0, y: 0, z: 0, vx: 0, vy: 0, vz: 0, facing: 0, onGround: true,
      hearts: HEARTS, alive: true, weapon: 'punch', uses: -1,
      cd: 0, stun: 0, invuln: 0, bounceCd: 0, atkT: 9, atkSeq: 0, pendingHit: false,
      dmg: 0, kos: 0, lastHitId: -1, lastHitName: '', lastHitTime: -99, elimTime: 0,
      input: { mx: 0, mz: 0, atk: false }, jumpQ: false,
      ai: { think: Math.random() * 0.5, target: null, pick: null, atkDelay: 0.3, react: 0.25 + Math.random() * 0.45, jumpT: 2 + Math.random() * 4 }
    };
  }
  addHuman(socket, name) {
    const p = this.makePlayer(name, socket, false);
    if (this.phase === 'lobby') {
      const a = Math.random() * Math.PI * 2;
      p.x = Math.cos(a) * 11; p.z = Math.sin(a) * 11; p.facing = Math.atan2(-p.x, -p.z); p.invuln = 1.5;
    } else { p.spectator = true; p.alive = false; }
    this.players.set(p.id, p);
    if (!this.hostId) this.hostId = p.id;
    this.emitRoster();
    return p;
  }
  addBot() {
    const used = new Set([...this.players.values()].map(p => p.name));
    const name = BOT_NAMES.find(n => !used.has(n)) || ('Bot ' + this.nextId);
    const p = this.makePlayer(name, null, true);
    this.players.set(p.id, p);
  }
  removePlayer(id) {
    const p = this.players.get(id);
    if (!p) return;
    if (this.phase === 'play' && p.alive && !p.spectator) { this.elimCount++; this.emit('feed', { v: p.name, left: true }); }
    this.players.delete(id);
    if (this.hostId === id) { const h = this.humans()[0]; this.hostId = h ? h.id : null; }
    this.emitRoster();
  }
  emitRoster() {
    this.emit('roster', { host: this.hostId, list: [...this.players.values()].map(p => ({ id: p.id, name: p.name, color: p.color, bot: p.bot, spec: p.spectator })) });
  }
  setWeapon(p, type) { p.weapon = type; p.uses = WEAPONS[type].uses; }
  resetFighter(p, k, n) {
    const a = k / n * Math.PI * 2, r = 11;
    Object.assign(p, {
      x: Math.cos(a) * r, y: 0, z: Math.sin(a) * r, vx: 0, vy: 0, vz: 0, onGround: true,
      hearts: HEARTS, alive: true, spectator: false, cd: 0, stun: 0, invuln: 0, dmg: 0, kos: 0,
      lastHitId: -1, lastHitName: '', pendingHit: false, jumpQ: false
    });
    p.facing = Math.atan2(-p.x, -p.z);
    this.setWeapon(p, 'punch');
  }
  respawn(p) {
    const t = this.randomFreeTile(true);
    p.x = t ? tW(t[0]) : 0; p.z = t ? tW(t[1]) : 0; p.y = 9;
    p.vx = p.vy = p.vz = 0; p.invuln = 2.2; p.stun = 0; p.dmg = 0; p.lastHitId = -1; p.lastHitName = ''; p.onGround = false;
    this.setWeapon(p, 'punch');
  }
  loseLife(p) {
    if (this.phase !== 'play') { this.respawn(p); return; }   // lobby / warm-up: free respawn
    let killer = null;
    if (p.lastHitName && this.time - p.lastHitTime < 6) {
      killer = p.lastHitName;
      const k = this.players.get(p.lastHitId);
      if (k && k !== p && k.alive) k.kos++;
    }
    p.hearts--;
    if (p.hearts > 0) { this.respawn(p); this.emit('feed', { a: killer, v: p.name, e: false }); }
    else { p.alive = false; p.elimTime = this.elapsed; this.elimCount++; this.emit('feed', { a: killer, v: p.name, e: true }); }
  }
  knock(q, nx, nz, force, up, stun, dmg, byId, byName) {
    q.dmg += dmg;
    const mult = 1 + q.dmg / 100;
    q.vx = nx * force * mult; q.vy = up * Math.min(mult, 1.6); q.vz = nz * force * mult;
    q.onGround = false; q.y += 0.05;
    q.stun = stun * Math.min(mult, 1.8);
    q.lastHitId = byId; q.lastHitName = byName; q.lastHitTime = this.time;
  }
  startAttack(p) {
    if (p.cd > 0 || p.stun > 0) return;
    const w = WEAPONS[p.weapon];
    if (!p.bot) { // light auto-aim helps with network delay
      let best = null, bd = w.range + 0.8;
      for (const q of this.players.values()) {
        if (q === p || q.spectator || !q.alive) continue;
        const dx = q.x - p.x, dz = q.z - p.z, d = Math.hypot(dx, dz);
        if (d < bd && Math.abs(q.y - p.y) < 1.6) {
          const dot = (dx * Math.sin(p.facing) + dz * Math.cos(p.facing)) / (d || 1);
          if (dot > -0.2) { bd = d; best = q; }
        }
      }
      if (best) p.facing = Math.atan2(best.x - p.x, best.z - p.z);
    }
    p.cd = w.cd; p.atkT = 0; p.pendingHit = true; p.atkSeq = (p.atkSeq + 1) % 1000;
  }
  doHit(p) {
    const w = WEAPONS[p.weapon], widx = WEAPON_LIST.indexOf(p.weapon);
    const fx = Math.sin(p.facing), fz = Math.cos(p.facing), cosArc = Math.cos(w.arc / 2);
    const inArc = (dx, dz, d) => d <= 0.3 || (dx * fx + dz * fz) / d >= cosArc;
    let hitAny = false;
    for (const q of this.players.values()) {
      if (q === p || q.spectator || !q.alive || q.invuln > 0) continue;
      if (Math.abs(q.y - p.y) > 1.6) continue;
      const dx = q.x - p.x, dz = q.z - p.z, d = Math.hypot(dx, dz);
      if (d > w.range || !inArc(dx, dz, d)) continue;
      const nx = d > 0.3 ? dx / d : fx, nz = d > 0.3 ? dz / d : fz;
      this.knock(q, nx, nz, w.force, w.up, w.stun, w.dmg, p.id, p.name);
      hitAny = true;
      this.emit('hit', { x: r2(q.x), y: r2(q.y), z: r2(q.z), a: p.id, v: q.id, w: widx });
    }
    for (const a of this.animals) {
      if (a.dead || Math.abs(a.y - p.y) > 1.6) continue;
      const dx = a.x - p.x, dz = a.z - p.z, d = Math.hypot(dx, dz);
      if (d > w.range + a.r * 0.5 || !inArc(dx, dz, d)) continue;
      const nx = d > 0.3 ? dx / d : fx, nz = d > 0.3 ? dz / d : fz;
      if (a.type === 'cow') { // angry cow charges back!
        a.state = 'charge'; a.t = 1.8; a.chargeDir = Math.atan2(p.x - a.x, p.z - a.z); a.vy = 4; a.onGround = false;
      } else {
        a.vx = nx * 12; a.vz = nz * 12; a.vy = 7; a.onGround = false; a.stun = 1;
      }
      this.emit('hit', { x: r2(a.x), y: r2(a.y), z: r2(a.z), a: p.id, v: 0, w: widx });
    }
    if (hitAny && p.weapon !== 'punch') { p.uses--; if (p.uses <= 0) this.setWeapon(p, 'punch'); }
  }
  updatePlayer(p) {
    if (p.spectator || !p.alive) return;
    p.cd = Math.max(0, p.cd - DT); p.stun = Math.max(0, p.stun - DT);
    p.invuln = Math.max(0, p.invuln - DT); p.bounceCd = Math.max(0, p.bounceCd - DT);

    let mx = 0, mz = 0, jump = false, atk = false;
    if (this.phase === 'play' || this.phase === 'lobby') {
      if (p.bot) ({ mx, mz, jump, atk } = this.aiInput(p));
      else { mx = p.input.mx; mz = p.input.mz; jump = p.jumpQ; atk = p.input.atk; }
    }
    p.jumpQ = false;

    const len = Math.hypot(mx, mz);
    if (len > 1) { mx /= len; mz /= len; }
    const SPEED = 7.2, ctrl = p.stun > 0 ? 0 : (p.onGround ? 14 : 4);
    if (ctrl > 0) { const f = Math.min(1, ctrl * DT); p.vx += (mx * SPEED - p.vx) * f; p.vz += (mz * SPEED - p.vz) * f; }
    else { const fr = p.onGround ? Math.min(1, 3 * DT) : Math.min(1, 0.3 * DT); p.vx -= p.vx * fr; p.vz -= p.vz * fr; }
    if (len > 0.1 && p.stun <= 0) p.facing = lerpAngle(p.facing, Math.atan2(mx, mz), Math.min(1, 15 * DT));
    if (jump && p.onGround && p.stun <= 0) { p.vy = 11; p.onGround = false; }
    if (atk) this.startAttack(p);

    this.integrate(p, 0.45);

    if (p.onGround && p.y < 0.1 && p.bounceCd <= 0) {
      for (const m of MUSHROOMS) {
        if (this.tiles[m.i][m.j] !== 2 && Math.hypot(p.x - m.x, p.z - m.z) < 0.9) {
          p.vy = 17; p.onGround = false; p.bounceCd = 0.5;
          this.emit('boing', { i: m.i, j: m.j });
          break;
        }
      }
    }
    if (p.onGround) {
      for (let n = 0; n < this.pickups.length; n++) {
        const pk = this.pickups[n];
        if (Math.hypot(pk.x - p.x, pk.z - p.z) < 1.2) {
          this.setWeapon(p, pk.type); this.pickups.splice(n, 1);
          if (p.socket) p.socket.emit('got', pk.type);
          break;
        }
      }
    }
    p.atkT += DT;
    if (p.pendingHit && p.atkT >= WEAPONS[p.weapon].hitAt) { p.pendingHit = false; this.doHit(p); }
    if (p.y < -20) this.loseLife(p);
  }
  separatePlayers() {
    const list = this.fighters().filter(p => p.alive);
    for (let a = 0; a < list.length; a++) {
      const A = list[a];
      for (let b = a + 1; b < list.length; b++) {
        const B = list[b];
        if (Math.abs(A.y - B.y) > 1.2) continue;
        const dx = B.x - A.x, dz = B.z - A.z, d = Math.hypot(dx, dz);
        if (d < 0.95 && d > 1e-4) {
          const push = (0.95 - d) / 2, nx = dx / d, nz = dz / d;
          A.x -= nx * push; A.z -= nz * push; B.x += nx * push; B.z += nz * push;
        }
      }
    }
  }

  /* ---------- bots ---------- */
  safeDir(x, z, mx, mz) {
    const base = Math.atan2(mx, mz);
    for (const off of [0, 0.5, -0.5, 1, -1, 1.6, -1.6, 2.2, -2.2, Math.PI]) {
      const a = base + off, dx = Math.sin(a), dz = Math.cos(a);
      if (this.isSafe(x + dx * 0.8, z + dz * 0.8) && this.isSafe(x + dx * 1.6, z + dz * 1.6) && !this.blocked(x + dx * 0.8, z + dz * 0.8)) return [dx, dz];
    }
    return [0, 0];
  }
  aiInput(p) {
    const ai = p.ai;
    ai.think -= DT;
    if (ai.think <= 0) {
      ai.think = 0.25 + Math.random() * 0.3; ai.target = null; ai.pick = null;
      if (p.weapon === 'punch') {
        let bd = 9;
        for (const pk of this.pickups) { const d = Math.hypot(pk.x - p.x, pk.z - p.z); if (d < bd) { bd = d; ai.pick = pk; } }
      }
      if (!ai.pick) {
        let bs = 1e9;
        for (const q of this.players.values()) {
          if (q === p || q.spectator || !q.alive) continue;
          const s = Math.hypot(q.x - p.x, q.z - p.z) + Math.random() * 3 - (q.bot ? 0 : 1.5);
          if (s < bs) { bs = s; ai.target = q; }
        }
      }
    }
    let tx = p.x, tz = p.z, chasing = false;
    if (ai.pick && this.pickups.includes(ai.pick)) { tx = ai.pick.x; tz = ai.pick.z; }
    else if (ai.target && ai.target.alive && this.players.get(ai.target.id) === ai.target) { tx = ai.target.x; tz = ai.target.z; chasing = true; }
    let mx = tx - p.x, mz = tz - p.z;
    const d = Math.hypot(mx, mz);
    let atk = false, jump = false;
    if (d > 0.01) { mx /= d; mz /= d; }
    if (chasing) {
      const w = WEAPONS[p.weapon];
      if (d < w.range * 0.85 && Math.abs(ai.target.y - p.y) < 1.4) {
        p.facing = Math.atan2(tx - p.x, tz - p.z);
        mx *= 0.15; mz *= 0.15;
        ai.atkDelay -= DT;
        if (ai.atkDelay <= 0 && p.cd <= 0) { atk = true; ai.atkDelay = ai.react * (0.5 + Math.random()); }
      }
    }
    if (d < 0.5) { mx = 0; mz = 0; }
    if (p.onGround) {
      const i = wT(p.x), j = wT(p.z);
      if (this.inGrid(i, j) && this.tiles[i][j] === 1) { const l = Math.hypot(p.x, p.z) || 1; mx = -p.x / l; mz = -p.z / l; }
      const s = Math.hypot(mx, mz);
      if (s > 0.05) { const [sx, sz] = this.safeDir(p.x, p.z, mx / s, mz / s); mx = sx * s; mz = sz * s; }
    }
    ai.jumpT -= DT;
    if (ai.jumpT <= 0) { ai.jumpT = 2 + Math.random() * 4; jump = Math.random() < 0.3; }
    return { mx, mz, jump, atk };
  }

  /* ---------- animals ---------- */
  makeAnimal(type) {
    const t = this.randomFreeTile(false);
    return {
      id: this.animalId++, type, r: type === 'cow' ? 0.9 : 0.35,
      x: t ? tW(t[0]) : 0, y: 0, z: t ? tW(t[1]) : 0, vx: 0, vy: 0, vz: 0,
      ry: Math.random() * Math.PI * 2, onGround: true, state: 'idle', t: Math.random() * 2,
      tx: 0, tz: 0, chargeDir: 0, chargeCd: 8 + Math.random() * 10, hitCd: 0, stun: 0,
      dead: false, respawnT: 0, turnT: 1
    };
  }
  aheadOk(a, dir, dist) {
    const x = a.x + Math.sin(dir) * dist, z = a.z + Math.cos(dir) * dist;
    return this.isSafe(x, z) && !this.blocked(x, z);
  }
  updateAnimal(a) {
    if (a.dead) {
      a.respawnT -= DT;
      if (a.respawnT <= 0) {
        const t = this.randomFreeTile(false);
        if (t) Object.assign(a, { x: tW(t[0]), z: tW(t[1]), y: 6, vx: 0, vy: 0, vz: 0, dead: false, state: 'idle', t: 1, stun: 0 });
      }
      return;
    }
    a.hitCd = Math.max(0, a.hitCd - DT); a.stun = Math.max(0, a.stun - DT);
    let speed = 0, dir = a.ry;
    if (a.stun <= 0 && a.onGround) {
      if (a.type === 'cow') {
        a.chargeCd -= DT;
        if (a.state === 'charge') {
          a.t -= DT; dir = a.chargeDir; speed = 7.5;
          if (a.t <= 0 || !this.aheadOk(a, dir, 1.4)) { a.state = 'idle'; a.t = 1.5; speed = 0; }
        } else if (a.state === 'walk') {
          const dx = a.tx - a.x, dz = a.tz - a.z, d = Math.hypot(dx, dz);
          dir = Math.atan2(dx, dz); speed = 1.8; a.t -= DT;
          if (d < 0.6 || a.t <= 0 || !this.aheadOk(a, dir, 1.3)) { a.state = 'idle'; a.t = 1 + Math.random() * 2; speed = 0; }
        } else {
          a.t -= DT;
          let target = null;
          if (this.phase === 'play' && a.chargeCd <= 0) {
            let bd = 9;
            for (const p of this.players.values()) {
              if (p.spectator || !p.alive) continue;
              const d = Math.hypot(p.x - a.x, p.z - a.z);
              if (d < bd && Math.abs(p.y - a.y) < 1) { bd = d; target = p; }
            }
          }
          if (target) {
            a.state = 'charge'; a.chargeDir = Math.atan2(target.x - a.x, target.z - a.z); a.t = 1.8; a.chargeCd = 10 + Math.random() * 8;
          } else if (a.t <= 0) {
            const ok = this.freeTiles(); a.t = 1;
            for (let n = 0; n < 10 && ok.length; n++) {
              const t = ok[Math.random() * ok.length | 0];
              if (Math.hypot(tW(t[0]) - a.x, tW(t[1]) - a.z) < 8) { a.tx = tW(t[0]); a.tz = tW(t[1]); a.state = 'walk'; a.t = 6; break; }
            }
          }
        }
      } else { // rat: runs around non-stop
        speed = 6.5; a.turnT -= DT;
        if (a.turnT <= 0) { a.ry += (Math.random() - 0.5) * 1.6; a.turnT = 0.8 + Math.random() * 1.5; }
        if (!this.aheadOk(a, a.ry, 1.0)) {
          let turned = false;
          for (const off of [2.2, -2.2, 1.3, -1.3, Math.PI]) { if (this.aheadOk(a, a.ry + off, 1.0)) { a.ry += off; turned = true; break; } }
          if (!turned) speed = 0;
        }
        dir = a.ry;
      }
      const f = Math.min(1, 10 * DT);
      a.vx += (Math.sin(dir) * speed - a.vx) * f; a.vz += (Math.cos(dir) * speed - a.vz) * f;
      if (speed > 0.1) a.ry = lerpAngle(a.ry, dir, Math.min(1, 8 * DT));
    } else if (a.onGround) { a.vx *= 0.9; a.vz *= 0.9; }
    this.integrate(a, a.r);
    if (a.y < -20) { a.dead = true; a.respawnT = 8; }
  }
  animalContacts() {
    for (const a of this.animals) {
      if (a.dead) continue;
      for (const p of this.players.values()) {
        if (p.spectator || !p.alive || Math.abs(p.y - a.y) > 1.2) continue;
        const dx = p.x - a.x, dz = p.z - a.z, d = Math.hypot(dx, dz), R = a.r + 0.45;
        if (d >= R) continue;
        const nx = d > 1e-4 ? dx / d : 1, nz = d > 1e-4 ? dz / d : 0;
        p.x = a.x + nx * R; p.z = a.z + nz * R;
        if (p.invuln > 0) continue;
        if (a.type === 'cow' && a.state === 'charge' && a.hitCd <= 0) {
          this.knock(p, nx, nz, 13, 7, 0.7, 12, 0, '🐄 Cow'); a.hitCd = 0.5;
          this.emit('hit', { x: r2(p.x), y: r2(p.y), z: r2(p.z), a: 0, v: p.id, w: 2 });
        } else if (a.type === 'rat' && a.hitCd <= 0 && p.onGround) {
          this.knock(p, nx, nz, 5, 6, 0.8, 5, 0, '🐀 Rat'); a.hitCd = 1.2; a.ry += Math.PI;
          this.emit('hit', { x: r2(p.x), y: r2(p.y), z: r2(p.z), a: 0, v: p.id, w: 0 });
        }
      }
    }
  }

  /* ---------- pickups ---------- */
  spawnPickup() {
    if (this.pickups.length >= 5) return;
    const t = this.randomFreeTile(false);
    if (!t || this.pickups.some(pk => pk.i === t[0] && pk.j === t[1])) return;
    this.pickups.push({ id: this.pickupId++, type: Math.random() < 0.5 ? 'bat' : 'hammer', i: t[0], j: t[1], x: tW(t[0]), z: tW(t[1]) });
  }

  /* ---------- match flow ---------- */
  startMatch() {
    for (const p of [...this.players.values()]) if (p.bot) this.players.delete(p.id);
    if (FILL_WITH_BOTS) while (this.players.size < MAX_PLAYERS) this.addBot();
    this.newArena();
    const list = [...this.players.values()];
    list.forEach((p, k) => this.resetFighter(p, k, list.length));
    this.startCount = list.length;
    this.phase = 'countdown'; this.phaseT = COUNTDOWN;
    this.emitRoster();
  }
  backToLobby() {
    for (const p of [...this.players.values()]) if (p.bot) this.players.delete(p.id);
    this.newArena();
    const list = [...this.players.values()];
    list.forEach((p, k) => this.resetFighter(p, k, list.length));
    this.startCount = 0;
    this.phase = 'lobby'; this.phaseT = LOBBY_WAIT;
    this.emitRoster();
  }
  endGame() {
    const list = this.fighters();
    list.sort((a, b) => {
      if (a.alive !== b.alive) return a.alive ? -1 : 1;
      if (a.alive) return (b.hearts - a.hearts) || (b.kos - a.kos) || (a.dmg - b.dmg);
      return b.elimTime - a.elimTime;
    });
    this.phase = 'over'; this.phaseT = RESULTS_TIME;
    this.emit('results', {
      reason: this.timeLeft <= 0 ? "Time's up!" : 'Last one standing!',
      list: list.map(p => ({ id: p.id, name: p.name, alive: p.alive, hearts: p.hearts, kos: p.kos, bot: p.bot }))
    });
  }
  tick() {
    this.time += DT;
    if (this.phase === 'lobby') {
      if (this.humans().length > 0) { this.phaseT -= DT; if (this.phaseT <= 0) this.startMatch(); }
      else this.phaseT = LOBBY_WAIT;
    } else if (this.phase === 'countdown') {
      this.phaseT -= DT;
      if (this.phaseT <= 0) { this.phase = 'play'; this.emit('go'); }
    } else if (this.phase === 'play') {
      this.elapsed += DT;
      this.timeLeft = Math.max(0, this.timeLeft - DT);
      if (this.elapsed > 15) {
        this.fallT -= DT;
        if (this.fallT <= 0) {
          this.fallT = Math.max(0.3, 2.2 - this.elapsed / 110);
          this.crumbleOne();
          if (this.elapsed > 120 && Math.random() < 0.5) this.crumbleOne();
        }
      }
      this.pickupT -= DT;
      if (this.pickupT <= 0) { this.pickupT = 5 + Math.random() * 4; this.spawnPickup(); }
    } else if (this.phase === 'over') {
      this.phaseT -= DT;
      if (this.phaseT <= 0) { this.backToLobby(); return; }
    }

    this.updateTiles();
    this.pickups = this.pickups.filter(pk => this.tiles[pk.i][pk.j] === 0);

    if (this.phase !== 'over') {
      for (const p of this.players.values()) this.updatePlayer(p);
      this.separatePlayers();
      for (const a of this.animals) this.updateAnimal(a);
      this.animalContacts();
    }

    if (this.phase === 'play') {
      const alive = this.fighters().filter(p => p.alive).length;
      if ((this.startCount > 1 && alive <= 1) || this.timeLeft <= 0) this.endGame();
    }
  }
  snapshot() {
    return {
      ph: this.phase, pt: Math.ceil(this.phaseT), tl: Math.ceil(this.timeLeft), el: this.elimCount, n: this.startCount,
      p: this.fighters().map(p => [p.id, r2(p.x), r2(p.y), r2(p.z), r2(p.facing), p.hearts, p.alive ? 1 : 0,
        WEAPON_LIST.indexOf(p.weapon), p.atkSeq, p.stun > 0 ? 1 : 0, p.invuln > 0 ? 1 : 0, p.uses, p.kos]),
      a: this.animals.map(a => [a.id, a.type === 'cow' ? 0 : 1, r2(a.x), r2(a.y), r2(a.z), r2(a.ry), a.state === 'charge' ? 1 : 0, a.dead ? 1 : 0]),
      k: this.pickups.map(k => [k.id, k.type === 'bat' ? 1 : 2, r2(k.x), r2(k.z)])
    };
  }
}

/* ===================== ROOMS ===================== */
const rooms = new Map();
let roomSeq = 1;
const CODE_CHARS = 'ABCDEFGHJKLMNPQRSTUVWXYZ23456789';
function newCode() {
  let c;
  do { c = ''; for (let k = 0; k < 5; k++) c += CODE_CHARS[Math.random() * CODE_CHARS.length | 0]; }
  while ([...rooms.values()].some(r => r.code === c));
  return c;
}
function createRoom(priv) { const r = new Room('room' + (roomSeq++), newCode(), priv); rooms.set(r.id, r); return r; }
function findPublicRoom() {
  for (const r of rooms.values()) if (!r.isPrivate && r.phase === 'lobby' && r.humans().length < MAX_PLAYERS) return r;
  return createRoom(false);
}

/* ===================== SOCKETS ===================== */
io.on('connection', socket => {
  let room = null, me = null;

  socket.on('join', data => {
    if (room) return;
    data = data || {};
    const name = cleanName(data.name);
    if (data.mode === 'create') room = createRoom(true);
    else if (data.mode === 'code') {
      const code = String(data.code || '').toUpperCase().trim();
      const r = [...rooms.values()].find(x => x.code === code);
      if (!r) return socket.emit('err', 'Room not found');
      if (r.humans().length >= MAX_PLAYERS) return socket.emit('err', 'Room is full');
      room = r;
    } else room = findPublicRoom();

    socket.join(room.id);
    me = room.addHuman(socket, name);
    socket.emit('joined', {
      id: me.id, code: room.code, priv: room.isPrivate, tiles: room.tiles,
      config: { GRID, TS, MAP, HEARTS, MATCH_TIME, MAX_PLAYERS }
    });
  });

  socket.on('input', d => {
    if (!me || !d) return;
    let mx = Number(d.mx), mz = Number(d.mz);
    if (!Number.isFinite(mx)) mx = 0;
    if (!Number.isFinite(mz)) mz = 0;
    me.input = { mx: Math.max(-1, Math.min(1, mx)), mz: Math.max(-1, Math.min(1, mz)), atk: !!d.atk };
  });
  socket.on('jump', () => { if (me) me.jumpQ = true; });
  socket.on('start', () => { if (room && me && room.hostId === me.id && room.phase === 'lobby') room.startMatch(); });

  socket.on('disconnect', () => {
    if (!room || !me) return;
    room.removePlayer(me.id);
    if (room.humans().length === 0) rooms.delete(room.id);
  });
});

/* ===================== GAME LOOP ===================== */
let tickN = 0;
setInterval(() => {
  tickN++;
  for (const room of rooms.values()) {
    try {
      room.tick();
      if (tickN % SEND_EVERY === 0) room.emit('state', room.snapshot());
    } catch (err) { console.error('Room error', room.id, err); }
  }
}, 1000 / TICK_RATE);

server.listen(PORT, () => console.log('Rumble Brawl running on port ' + PORT));
