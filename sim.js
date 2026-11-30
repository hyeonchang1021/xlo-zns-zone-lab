/* XLO-ZNS zone placement simulator: a JavaScript port of xlo_zns_sim.py.
 * Same model, same random streams (Python's Mersenne Twister, seeding, random/gauss/expovariate),
 * so a run with the same policy, seed and parameters follows the Python run.
 * The run loop is resumable (advance) so the page can animate it, and it samples live series. */
(function (root) {
  'use strict';
  const EXT = 16, LMIN = 8, LMAX = 128, RELMAX = 64;

  const DEFAULT = {
    nz: 256, cap: 16384, mor: 14, bw: 3.0e9, tau_r: 2.4e-3, nc: 8, zipf: 1.1, rot: 6144,
    t0: 13e-6, a0: 3e-6, cenc: 0.34e-6, tsw: 8e-6, scv: 0.09,
    rate: 3010.0, occ: 0.72, own: 0.85, qspan: 12.0,
    epoch: 2e-3, lo_div: 16, force_div: 48, depth: 6,
    warm: 60.0, meas: 24.0, hold: 0, reset_behind: 1, idle_free: 0,
    retire: -1, retire_at: 4.0, purge_par: 2, retire_max: 120.0,
  };
  const POLICIES = ['base', 'naive', 'strict', 'finish', 'cap', 'epfin', 'static'];

  /* ---------- Python-compatible random.Random ---------- */
  class PyRandom {
    constructor(seed) {
      this.mt = new Uint32Array(624); this.mti = 625; this.gaussNext = null;
      let n = Math.abs(seed); const key = [];
      if (n === 0) key.push(0);
      while (n > 0) { key.push(n % 4294967296 >>> 0); n = Math.floor(n / 4294967296); }
      this.initByArray(key);
    }
    initGenrand(s) {
      const mt = this.mt; mt[0] = s >>> 0;
      for (let i = 1; i < 624; i++) {
        const p = mt[i - 1] ^ (mt[i - 1] >>> 30);
        mt[i] = (Math.imul(1812433253, p) + i) >>> 0;
      }
      this.mti = 624;
    }
    initByArray(key) {
      this.initGenrand(19650218);
      const mt = this.mt, N = 624, kl = key.length;
      let i = 1, j = 0;
      for (let k = Math.max(N, kl); k; k--) {
        const p = mt[i - 1] ^ (mt[i - 1] >>> 30);
        mt[i] = ((mt[i] ^ Math.imul(p, 1664525)) + key[j] + j) >>> 0;
        i++; j++;
        if (i >= N) { mt[0] = mt[N - 1]; i = 1; }
        if (j >= kl) j = 0;
      }
      for (let k = N - 1; k; k--) {
        const p = mt[i - 1] ^ (mt[i - 1] >>> 30);
        mt[i] = ((mt[i] ^ Math.imul(p, 1566083941)) - i) >>> 0;
        i++;
        if (i >= N) { mt[0] = mt[N - 1]; i = 1; }
      }
      mt[0] = 0x80000000;
    }
    genrand() {
      const mt = this.mt;
      if (this.mti >= 624) {
        let kk = 0, y;
        for (; kk < 227; kk++) {
          y = (mt[kk] & 0x80000000) | (mt[kk + 1] & 0x7fffffff);
          mt[kk] = mt[kk + 397] ^ (y >>> 1) ^ ((y & 1) ? 0x9908b0df : 0);
        }
        for (; kk < 623; kk++) {
          y = (mt[kk] & 0x80000000) | (mt[kk + 1] & 0x7fffffff);
          mt[kk] = mt[kk - 227] ^ (y >>> 1) ^ ((y & 1) ? 0x9908b0df : 0);
        }
        y = (mt[623] & 0x80000000) | (mt[0] & 0x7fffffff);
        mt[623] = mt[396] ^ (y >>> 1) ^ ((y & 1) ? 0x9908b0df : 0);
        this.mti = 0;
      }
      let y = mt[this.mti++];
      y ^= (y >>> 11);
      y ^= (y << 7) & 0x9d2c5680;
      y ^= (y << 15) & 0xefc60000;
      y ^= (y >>> 18);
      return y >>> 0;
    }
    random() {
      const a = this.genrand() >>> 5, b = this.genrand() >>> 6;
      return (a * 67108864.0 + b) * (1.0 / 9007199254740992.0);
    }
    gauss(mu, sigma) {
      let z = this.gaussNext; this.gaussNext = null;
      if (z === null) {
        const x2pi = this.random() * 2 * Math.PI;
        const g2rad = Math.sqrt(-2.0 * Math.log(1.0 - this.random()));
        z = Math.cos(x2pi) * g2rad;
        this.gaussNext = Math.sin(x2pi) * g2rad;
      }
      return mu + z * sigma;
    }
    expovariate(l) { return -Math.log(1.0 - this.random()) / l; }
    uniform(a, b) { return a + (b - a) * this.random(); }
  }

  function pyRound(x) {               // round half to even, as Python's round()
    const f = Math.floor(x), d = x - f;
    if (d > 0.5) return f + 1;
    if (d < 0.5) return f;
    return (f % 2 === 0) ? f : f + 1;
  }

  /* ---------- event heap ordered by (t, seq) ---------- */
  class Heap {
    constructor() { this.a = []; }
    get size() { return this.a.length; }
    top() { return this.a[0]; }
    push(e) {
      const a = this.a; a.push(e); let i = a.length - 1;
      while (i > 0) {
        const p = (i - 1) >> 1;
        if (less(a[i], a[p])) { const t = a[i]; a[i] = a[p]; a[p] = t; i = p; } else break;
      }
    }
    pop() {
      const a = this.a, top = a[0], last = a.pop();
      if (a.length) {
        a[0] = last; let i = 0; const n = a.length;
        for (;;) {
          const l = 2 * i + 1, r = l + 1; let m = i;
          if (l < n && less(a[l], a[m])) m = l;
          if (r < n && less(a[r], a[m])) m = r;
          if (m === i) break;
          const t = a[i]; a[i] = a[m]; a[m] = t; i = m;
        }
      }
      return top;
    }
  }
  function less(x, y) { return x.t < y.t || (x.t === y.t && x.s < y.s); }

  const K_TICK = 0, K_REL = 1, K_RESET = 2;

  class Sim {
    constructor(policy, seed, kw) {
      const P = Object.assign({}, DEFAULT, kw || {}); this.P = P;
      if (POLICIES.indexOf(policy) < 0) throw new Error('unknown policy ' + policy);
      this.policy = policy;
      this.enc = policy !== 'base';
      this.xlo = ['strict', 'finish', 'cap', 'epfin', 'static'].indexOf(policy) >= 0;
      this.fom = ['finish', 'cap', 'epfin'].indexOf(policy) >= 0;
      this.seed = seed;
      const NZ = P.nz, NC = P.nc, MOR = P.mor;
      this.NZ = NZ; this.NC = NC; this.MOR = MOR; this.CAP = P.cap;
      this.wr = new PyRandom(seed * 1000003 + 17);
      this.sr = new PyRandom(seed * 7919 + 101);
      const w = []; for (let k = 0; k < NC; k++) w.push(1.0 / Math.pow(k + 1, P.zipf));
      let s = 0; for (const x of w) s += x;
      this.p = w.map(x => x / s);
      this.cum = []; let a = 0.0; for (const x of this.p) { a += x; this.cum.push(a); }
      this.q = []; for (let g = 0; g < NC; g++) this.q.push(NC > 1 ? Math.pow(P.qspan, -g / (NC - 1.0)) : 1.0);
      const sg2 = Math.log(1.0 + P.scv); this.ln_mu = -sg2 / 2.0; this.ln_sg = Math.sqrt(sg2);
      this.z_state = new Int8Array(NZ);         // 0 free, 1 open, 2 full, 3 under reclaim
      this.z_wp = new Int32Array(NZ);
      this.z_live = new Int32Array(NZ);
      this.z_bc = new Int32Array(NZ).fill(-1);
      this.z_be = new Int32Array(NZ);
      this.z_cl = new Int32Array(NZ * NC);      // live units per (zone, class)
      this.z_has = new Int32Array(NZ);
      this.z_ext = []; for (let z = 0; z < NZ; z++) this.z_ext.push([]);
      this.z_touch = new Float64Array(NZ).fill(-1);   // last write time (visual only)
      this.free = []; this.freeHead = 0;
      for (let z = MOR; z < NZ; z++) this.free.push(z);
      this.slots = []; for (let z = 0; z < MOR; z++) { this.slots.push(z); this.z_state[z] = 1; }
      this.under = 0;
      this.e_zone = []; this.e_cls = []; this.e_size = [];
      this.gl = []; for (let c = 0; c < NC; c++) this.gl.push([]);
      this.L = new Array(NC).fill(0);
      this.rotc = new Array(NC).fill(0); this.kep = new Array(NC).fill(0);
      this.dev_free = 0.0;
      this.heap = new Heap(); this.hseq = 0;
      this.victims = []; this.outst = 0; this.resets_inflight = 0;
      this.purge = new Set(); this.ret_cls = -1; this.t_ret = null; this.t_purged = null;
      this.fill_target = null;
      this.M = null; this.M_misfit = 0;
      this.T1 = Infinity;                       // end of the measured interval; set by start()
      this.stalls = 0; this.fallbacks = 0;
      this.now = 0; this.done = false; this.error = null; this.started = false;
      // live instrumentation (visual only; does not touch the model)
      this.V = { appU: 0, relU: 0, appN: 0, relN: 0, busyApp: 0, busyRel: 0, busyReset: 0, resets: 0, bkApp: 0, misfit: 0, lat: [] };
      this.series = []; this.sampleDt = 0.5; this.lastV = null;
      this.events = [];      // recent notable events, for the log
    }

    nfree() { return this.free.length - this.freeHead; }
    popFree() {
      const z = this.free[this.freeHead++];
      if (this.freeHead > 4096 && this.freeHead * 2 > this.free.length) { this.free = this.free.slice(this.freeHead); this.freeHead = 0; }
      return z;
    }
    push(t, kind, arg) { this.hseq += 1; this.heap.push({ t: t, s: this.hseq, k: kind, a: arg }); }
    svc(ln, nbk, noise) {
      const P = this.P;
      let t = P.t0 + ln * 4096.0 / P.bw;
      if (this.enc) t += P.a0 + P.cenc * ln + P.tsw * nbk;
      return t * noise;
    }
    noise(r) { return Math.exp(r.gauss(this.ln_mu, this.ln_sg)); }
    log(kind, text) {
      this.events.push({ t: this.now, kind: kind, text: text });
      if (this.events.length > 300) {          // drop old reclaim entries first; phase and key events stay
        const ev = this.events, n = ev.length;
        this.events = ev.filter((e, i) => e.kind !== 'reclaim' || i >= n - 20);
        if (this.events.length > 200) this.events = this.events.slice(-200);
      }
    }

    replenish() {
      const sl = this.slots;
      for (let i = 0; i < this.MOR; i++) {
        if (sl[i] < 0 && this.nfree() > 0) {
          const z = this.popFree();
          this.z_state[z] = 1; this.z_wp[z] = 0; this.z_bc[z] = -1;
          sl[i] = z;
        }
      }
    }
    finish(i) {
      const z = this.slots[i];
      this.z_state[z] = 2;
      this.slots[i] = -1;
      this.replenish();
    }

    place(ln, c) {
      const sl = this.slots, wp = this.z_wp, CAP = this.CAP, zbc = this.z_bc, zbe = this.z_be, MOR = this.MOR;
      const e = this.kep[c];
      let tries = 0;
      for (;;) {
        tries += 1;
        if (tries > 64) { this.stalls += 1; throw new Error('placement stalled: no open zone can take the batch and no free zone'); }
        if (!this.xlo) {
          let best = -1, bw = Infinity, full = -1, fw = -1;
          for (let i = 0; i < MOR; i++) {
            const z = sl[i]; if (z < 0) continue;
            const w = wp[z];
            if (w + ln <= CAP && w < bw) { bw = w; best = i; }
            if (w > fw) { fw = w; full = i; }
          }
          if (best >= 0) {
            const z = sl[best];
            return [z, (zbc[z] >= 0 && (zbc[z] !== c || zbe[z] !== e)) ? 1 : 0];
          }
          if (full < 0) { this.replenish(); continue; }
          this.finish(full); continue;
        }
        if (this.policy === 'static') {
          let mine = -1, unb = -1;
          for (let i = 0; i < MOR; i++) {
            const z = sl[i]; if (z < 0) continue;
            if (zbc[z] === c) mine = i;
            else if (zbc[z] < 0 && unb < 0) unb = i;
          }
          if (mine >= 0) {
            const z = sl[mine];
            if (wp[z] + ln <= CAP) return [z, zbe[z] !== e ? 1 : 0];
            this.finish(mine); continue;
          }
          if (unb >= 0) return [sl[unb], 0];
          this.replenish();
          if (sl.every(x => x >= 0 && zbc[x] >= 0)) throw new Error('static allocation needs an open zone per class (MOR >= classes)');
          continue;
        }
        let i1 = -1, i2 = -1, i3 = -1, i4 = -1, bw = Infinity, full = -1, fw = -1;
        const exmis = []; let own_any = -1, ow = -1;
        for (let i = 0; i < MOR; i++) {
          const z = sl[i]; if (z < 0) continue;
          const w = wp[z], fit = (w + ln <= CAP), bc = zbc[z];
          if (w > fw) { fw = w; full = i; }
          if (bc === c) {
            if (w > ow) { ow = w; own_any = i; }
            if (zbe[z] === e) {
              if (fit) { if (i1 < 0) i1 = i; }
              else exmis.push(i);
            } else if (fit && i3 < 0) i3 = i;
          } else if (bc < 0) {
            if (fit && i2 < 0) i2 = i;
          }
          if (fit && w < bw) { bw = w; i4 = i; }
        }
        if (i1 >= 0) return [sl[i1], 0];
        if (this.fom && exmis.length) {
          const nf = this.nfree();
          for (const i of exmis) this.finish(i);
          this.M_misfit += exmis.length; this.V.misfit += exmis.length;
          if (nf > 0 || i2 >= 0) continue;
          this.fallbacks += 1;
        }
        if (this.policy === 'cap' && i3 >= 0) return [sl[i3], 1];
        if (i2 >= 0) return [sl[i2], 0];
        if (i3 >= 0) return [sl[i3], 1];
        if (this.fom && own_any >= 0 && !exmis.length) {
          if (this.nfree() > 0) { this.finish(own_any); this.M_misfit += 1; this.V.misfit += 1; continue; }
          this.fallbacks += 1;
        }
        if (i4 >= 0) { const z = sl[i4]; return [z, zbc[z] >= 0 ? 1 : 0]; }
        if (full < 0) { this.replenish(); continue; }
        this.finish(full);
      }
    }

    write(ln, c, exts) {
      const pr = this.place(ln, c), z = pr[0], bk = pr[1];
      const e = this.kep[c], NC = this.NC;
      this.z_bc[z] = c; this.z_be[z] = e;
      this.z_has[z] |= (1 << c);
      this.z_wp[z] += ln;
      this.z_live[z] += ln; this.z_cl[z * NC + c] += ln;
      this.z_touch[z] = this.now;
      const ze = this.z_ext[z];
      if (!exts) {
        const ez = this.e_zone, ec = this.e_cls, es = this.e_size, gl = this.gl[c];
        let r = ln;
        while (r > 0) {
          const s = r >= EXT ? EXT : r;
          const eid = ez.length; ez.push(z); ec.push(c); es.push(s);
          gl.push(eid); ze.push(eid); r -= s;
        }
        this.L[c] += ln;
      } else {
        const ez = this.e_zone;
        for (const eid of exts) { ez[eid] = z; ze.push(eid); }
      }
      if (this.CAP - this.z_wp[z] < LMIN) this.finish(this.slots.indexOf(z));
      const rc = this.rotc[c] + ln;
      if (rc >= this.P.rot) {
        this.rotc[c] = 0; this.kep[c] += 1;
        if (this.policy === 'epfin') {
          for (let i = 0; i < this.MOR; i++) {
            const x = this.slots[i];
            if (x >= 0 && this.z_bc[x] === c && this.z_wp[x] > 0) this.finish(i);
          }
        }
      } else this.rotc[c] = rc;
      return [bk, z];
    }

    kill(g, vol) {
      const gl = this.gl[g], es = this.e_size, ez = this.e_zone, zl = this.z_live, zc = this.z_cl, NC = this.NC;
      const sr = this.sr;
      let done = 0;
      while (vol > 0 && gl.length) {
        const n = gl.length;
        const i = Math.floor(sr.random() * n), eid = gl[i], s = es[eid];
        if (s < EXT && sr.random() * EXT >= s) continue;
        const z = ez[eid];
        let d;
        if (s <= vol) {
          const last = gl.pop();
          if (i < n - 1) gl[i] = last;
          es[eid] = 0; ez[eid] = -1;
          d = s;
        } else { es[eid] = s - vol; d = vol; }
        zl[z] -= d; zc[z * NC + g] -= d; vol -= d; done += d;
      }
      this.L[g] -= done;
      return done;
    }

    death(c, ln) {
      if (this.fill_target !== null && c === this.ret_cls) {
        if (this.L[c] < this.fill_target) return;
        this.fill_target = null;
      }
      const r = this.sr.random(), NC = this.NC;
      let g;
      if (r < this.P.own) g = c;
      else {
        const wts = []; let sum = 0;
        for (let k = 0; k < NC; k++) { const v = this.q[k] * this.L[k]; wts.push(v); }
        for (const v of wts) sum += v;
        let x = this.sr.random() * sum; g = NC - 1;
        for (let k = 0; k < NC; k++) { x -= wts[k]; if (x <= 0) { g = k; break; } }
      }
      let d = this.kill(g, ln);
      if (d < ln) {
        const order = []; for (let k = 0; k < NC; k++) order.push(k);
        const L = this.L.slice();
        order.sort((a, b) => (-L[a]) - (-L[b]));
        for (const k of order) { d += this.kill(k, ln - d); if (d >= ln) break; }
      }
    }

    start_reclaim(z, now) {
      this.z_state[z] = 3; this.under += 1;
      const ez = this.e_zone, es = this.e_size, ec = this.e_cls;
      const surv = this.z_ext[z].filter(e => ez[e] === z && es[e] > 0);
      surv.sort((a, b) => ec[a] - ec[b]);
      const v = { z: z, surv: surv, ptr: 0, out: 0, purge: this.purge.has(z), rst: false };
      const m = this.M;
      if (m !== null && now < this.T1) { m.victims += 1; m.victim_live += this.z_live[z] / this.CAP; }
      this.victims.push(v);
      this.log('reclaim', '존 ' + z + ' 회수 시작 (유효 ' + (100 * this.z_live[z] / this.CAP).toFixed(0) + '%)');
    }

    pick_victim(onlyPurge) {
      let best = -1, bl = Infinity;
      const st = this.z_state, lv = this.z_live;
      if (onlyPurge) {
        for (const z of this.purge) if (st[z] === 2 && lv[z] < bl) { bl = lv[z]; best = z; }
        return best;
      }
      for (let z = 0; z < this.NZ; z++) if (st[z] === 2 && lv[z] < bl) { bl = lv[z]; best = z; }
      return best;
    }

    issue_reset(v, now) {
      const start = now > this.dev_free ? now : this.dev_free;
      const done = start + this.P.tau_r;
      this.dev_free = done;
      this.resets_inflight += 1;
      this.push(done, K_RESET, v.z);
      this.V.resets += 1; this.V.busyReset += this.P.tau_r;
      const m = this.M;
      if (m !== null && now < this.T1) { m.resets += 1; m.busy_reset += this.P.tau_r; m.reset_times.push(start); }
    }

    pump(now) {
      const P = this.P, ez = this.e_zone, es = this.e_size, ec = this.e_cls, NC = this.NC;
      const hold = P.hold;
      for (const v of this.victims.slice()) {
        if (this.outst >= P.depth) break;
        if (hold && this.resets_inflight > 0 && v.out === 0 && v.ptr === 0 && v.surv.length > 0) break;
        const z = v.z, surv = v.surv;
        while (this.outst < P.depth && v.ptr < surv.length) {
          const grp = []; let ln = 0, c = -1, p = v.ptr;
          while (p < surv.length) {
            const e = surv[p];
            if (ez[e] !== z || es[e] <= 0) { p += 1; continue; }
            if (c < 0) c = ec[e];
            if (ec[e] !== c || ln + es[e] > RELMAX) break;
            grp.push(e); ln += es[e]; p += 1;
          }
          v.ptr = p;
          if (!grp.length) break;
          this.z_live[z] -= ln; this.z_cl[z * NC + c] -= ln;
          const bk = this.write(ln, c, grp)[0];
          const t = this.svc(ln, bk, this.noise(this.sr));
          const start = now > this.dev_free ? now : this.dev_free;
          this.dev_free = start + t;
          this.outst += 1; v.out += 1;
          this.push(this.dev_free, K_REL, v);
          const V = this.V; V.relU += ln; V.relN += 1; V.busyRel += t;
          const m = this.M;
          if (m !== null) {
            if (now < this.T1) { m.rel_units += ln; m.rel_writes += 1; m.busy_rel += t; m.bk_rel += bk; }  // measured interval only
            if (v.purge) m.purge_units += ln;   // the purge cost is counted until the purge ends
          }
        }
        if (v.ptr >= surv.length && !v.rst && (v.out === 0 || P.reset_behind)) {
          v.rst = true;
          this.issue_reset(v, now);
        }
      }
      while (this.victims.length && this.victims[0].rst) this.victims.shift();
    }

    tick(now) {
      const P = this.P;
      let cnt = this.nfree() + this.under;
      if (P.idle_free) { const wp = this.z_wp; for (const z of this.slots) if (z >= 0 && wp[z] === 0) cnt += 1; }
      if (cnt < this.NZ / P.lo_div) {
        const z = this.pick_victim(false);
        if (z >= 0) { this.start_reclaim(z, now); cnt += 1; }
      }
      while (cnt <= this.NZ / P.force_div) {
        const z = this.pick_victim(false);
        if (z < 0) break;
        this.start_reclaim(z, now); cnt += 1;
      }
      if (this.purge.size) {
        if (this.nfree() > 2) {
          for (let i = 0; i < this.MOR; i++) {
            const z = this.slots[i];
            if (z >= 0 && this.purge.has(z)) { this.finish(i); break; }
          }
        }
        if (this.under < P.purge_par) {
          const z = this.pick_victim(true);
          if (z >= 0) this.start_reclaim(z, now);
        }
      }
      this.pump(now);
    }

    retire(c, now) {
      const gl = this.gl[c], es = this.e_size, ez = this.e_zone, NC = this.NC;
      let vol = 0;
      for (const eid of gl) {
        const s = es[eid], z = ez[eid];
        this.z_live[z] -= s; this.z_cl[z * NC + c] -= s; vol += s;
        es[eid] = 0; ez[eid] = -1;
      }
      this.gl[c] = [];
      this.fill_target = this.L[c]; this.L[c] = 0;
      this.ret_cls = c; this.t_ret = now;
      const bit = 1 << c;
      this.purge = new Set();
      for (let z = 0; z < this.NZ; z++) if ((this.z_has[z] & bit) && this.z_state[z] !== 0) this.purge.add(z);
      for (const v of this.victims) v.purge = this.purge.has(v.z);
      this.kep[c] += 1000; this.rotc[c] = 0;
      const m = this.M;
      m.ret_units = vol; m.ret_zones = this.purge.size;
      let coll = 0, pure = 0;
      for (const z of this.purge) { coll += this.z_live[z]; if (this.z_live[z] === 0) pure += 1; }
      m.ret_coll = coll; m.ret_pure = pure;
      this.log('retire', 'C' + c + ' 키 파기: 이 키의 암호문이 남은 존 ' + this.purge.size + '개');
    }

    prefill() {
      const P = this.P, NC = this.NC;
      const tot = Math.trunc(P.occ * this.NZ * this.CAP);
      const wts = []; for (let g = 0; g < NC; g++) wts.push(this.p[g] / this.q[g]);
      let s = 0; for (const x of wts) s += x;
      const target = wts.map(w => Math.trunc(tot * w / s));
      const left = target.slice();
      const r = new PyRandom(this.seed * 31 + 7);
      const llo = Math.log(LMIN), lhi = Math.log(LMAX);
      this.M_misfit = 0;
      const sumL = () => { let a = 0; for (const x of left) a += x; return a; };
      let tl = sumL();
      while (tl > 0) {
        let x = r.random() * tl, c = 0;
        for (let k = 0; k < NC; k++) { x -= left[k]; if (x <= 0) { c = k; break; } }
        let ln = Math.min(left[c], pyRound(Math.exp(r.uniform(llo, lhi))));
        if (ln < LMIN && left[c] >= LMIN) ln = LMIN;
        this.write(ln, c);
        left[c] -= ln; tl = sumL();
      }
      this.target = target;
    }

    /* ---------- resumable run ---------- */
    start() {
      const P = this.P;
      try { this.prefill(); } catch (err) { this.fail(err); return; }
      this.T0 = P.warm; this.T1 = P.warm + P.meas;
      this.t_ret_at = P.retire >= 0 ? this.T0 + P.retire_at : null;
      this.Tend = this.T1;
      this.now = 0.0;
      this.nxt = this.wr.expovariate(P.rate);
      this.push(P.epoch, K_TICK);
      this.lat = []; this.lat_t = [];
      this.half = (this.T0 + this.T1) / 2.0;
      this.llo = Math.log(LMIN); this.lhi = Math.log(LMAX);
      this.M_misfit = 0; this.V.misfit = 0;
      this.nextSample = this.sampleDt;
      this.lastV = this.snapV(0);
      this.started = true;
      this.log('phase', 'prefill 완료: 유효 데이터 ' + (100 * this.liveFrac()).toFixed(1) + '%');
    }
    fail(err) { this.error = String(err && err.message || err); this.done = true; this.log('error', this.error); }
    liveFrac() { let s = 0; for (let z = 0; z < this.NZ; z++) s += this.z_live[z]; return s / (this.NZ * this.CAP); }
    endCond(now) {
      return now >= this.Tend && (this.t_ret === null || this.t_purged !== null || now >= this.T0 + this.P.retire_max);
    }
    nextTime() { const h = this.heap.size ? this.heap.top().t : Infinity; return h <= this.nxt ? h : this.nxt; }

    /* Processes events until simulated time would pass tLimit, or maxOps events. Returns true when the run is over. */
    advance(tLimit, maxOps) {
      if (!this.started) this.start();
      if (this.done) return true;
      try { return this._advance(tLimit, maxOps); } catch (err) { this.fail(err); return true; }
    }
    _advance(tLimit, maxOps) {
      const P = this.P, heap = this.heap, NC = this.NC, cum = this.cum, wr = this.wr, V = this.V;
      let ops = 0;
      while (ops < maxOps) {
        if (heap.size && heap.top().t <= this.nxt) {
          if (heap.top().t > tLimit) return false;
          ops++;
          const ev = heap.pop(), now = ev.t; this.now = now;
          if (this.endCond(now)) return this.finishRun();
          if (ev.k === K_TICK) {
            if (this.t_ret_at !== null && this.t_ret === null && now >= this.t_ret_at && this.M !== null) this.retire(P.retire, now);
            this.tick(now);
            this.push(now + P.epoch, K_TICK);
          } else if (ev.k === K_REL) {
            this.outst -= 1; ev.a.out -= 1;
            this.pump(now);
          } else {
            const z = ev.a;
            this.resets_inflight -= 1;
            this.z_state[z] = 0; this.z_wp[z] = 0; this.z_live[z] = 0; this.z_bc[z] = -1;
            this.z_has[z] = 0; this.z_ext[z] = [];
            for (let k = 0; k < NC; k++) this.z_cl[z * NC + k] = 0;
            this.under -= 1;
            this.free.push(z);
            this.replenish();
            if (this.purge.has(z)) {
              this.purge.delete(z);
              const m = this.M;
              if (m !== null) { m.purge_resets += 1; m.purge_trace.push([Math.round((now - this.t_ret) * 1e4) / 1e4, this.purge.size]); }
              if (!this.purge.size && this.t_purged === null) {
                this.t_purged = now;
                this.log('retire', '퍼지 완료: 파기된 키의 존이 모두 리셋됨 (' + (now - this.t_ret).toFixed(3) + ' s)');
              }
            }
            this.pump(now);
          }
          continue;
        }
        const now = this.nxt;
        if (now > tLimit) return false;
        ops++;
        this.now = now;
        if (this.endCond(now)) return this.finishRun();
        while (now >= this.nextSample) { this.sample(this.nextSample); this.nextSample += this.sampleDt; }
        if (this.M === null && now >= this.T0) {
          this.M = {
            app_units: 0, app_n: 0, rel_units: 0, rel_writes: 0, busy_app: 0.0, busy_rel: 0.0,
            busy_reset: 0.0, resets: 0, victims: 0, victim_live: 0.0, bk_app: 0, bk_rel: 0,
            reset_times: [], h1: [0, 0], h2: [0, 0], purge_units: 0, purge_resets: 0, misfit0: this.M_misfit, purge_trace: [],
          };
          this.log('phase', '워밍업 끝: 측정 구간 시작');
        }
        const m = this.M;
        const ln = pyRound(Math.exp(wr.uniform(this.llo, this.lhi)));
        const x = wr.random(); let c = NC - 1;
        for (let k = 0; k < NC; k++) if (x < cum[k]) { c = k; break; }
        const nz = this.noise(wr);
        this.nxt = now + wr.expovariate(P.rate);
        this.death(c, ln);
        const bk = this.write(ln, c)[0];
        const t = this.svc(ln, bk, nz);
        const start = now > this.dev_free ? now : this.dev_free;
        this.dev_free = start + t;
        const lt = this.dev_free - now;
        V.appU += ln; V.appN += 1; V.busyApp += t; V.bkApp += bk; V.lat.push(lt);
        if (m !== null && now < this.T1) {
          m.app_units += ln; m.app_n += 1; m.busy_app += t; m.bk_app += bk;
          this.lat.push(lt); this.lat_t.push(now);
          if (now >= this.half && m.h1[0] === 0) m.h1 = [m.app_units, m.rel_units];
        } else if (m !== null) {
          this.lat.push(lt); this.lat_t.push(now);
        }
      }
      return false;
    }
    finishRun() {
      this.done = true;
      this.result = this.report();
      this.log('phase', '실행 완료');
      return true;
    }

    snapV(t) {
      const V = this.V;
      return { t: t, appU: V.appU, relU: V.relU, busyApp: V.busyApp, busyRel: V.busyRel, busyReset: V.busyReset, resets: V.resets, appN: V.appN, bkApp: V.bkApp, misfit: V.misfit };
    }
    sample(t) {
      const a = this.lastV, b = this.snapV(t), dt = t - a.t, V = this.V;
      const lat = V.lat; V.lat = [];
      lat.sort((x, y) => x - y);
      const pct = p => lat.length ? lat[Math.min(lat.length - 1, Math.floor(p * lat.length))] : NaN;
      let mean = 0; for (const l of lat) mean += l; mean = lat.length ? mean / lat.length : NaN;
      const dA = b.appU - a.appU, dR = b.relU - a.relU;
      const p = this.purity();
      this.series.push({
        t: t, cumApp: b.appU, cumRel: b.relU,
        wa: dA > 0 ? (dA + dR) / dA : NaN,
        p99: pct(0.99) * 1e3, p50: pct(0.5) * 1e3, mean: mean * 1e3,
        utilApp: (b.busyApp - a.busyApp) / dt,
        utilRec: ((b.busyRel - a.busyRel) + (b.busyReset - a.busyReset)) / dt,
        resets: (b.resets - a.resets) / dt,
        bk: (b.appN - a.appN) > 0 ? (b.bkApp - a.bkApp) / (b.appN - a.appN) : NaN,
        free: this.nfree(), under: this.under, live: this.liveFrac(),
        pure: p.pure, collateral: p.collateral, purgeLeft: this.purge.size,
      });
      if (this.series.length > 4000) this.series.splice(0, this.series.length - 4000);
      this.lastV = b;
    }
    purity() {
      const NZ = this.NZ, NC = this.NC, zc = this.z_cl, zl = this.z_live;
      let nonempty = 0, pure = 0;
      const own = new Array(NC).fill(0), other = new Array(NC).fill(0);
      for (let z = 0; z < NZ; z++) {
        if (zl[z] <= 0) continue;
        nonempty++;
        let k = 0;
        for (let c = 0; c < NC; c++) {
          const v = zc[z * NC + c];
          if (v > 0) { k++; own[c] += v; other[c] += zl[z] - v; }
        }
        if (k === 1) pure++;
      }
      let cs = 0, cn = 0;
      for (let c = 0; c < NC; c++) if (own[c] > 0) { cs += other[c] / own[c]; cn++; }
      return { pure: 100 * pure / Math.max(1, nonempty), collateral: cs / Math.max(1, cn) };
    }

    report() {
      const m = this.M, P = this.P, T = P.meas, NZ = this.NZ, NC = this.NC, zc = this.z_cl;
      if (m === null) return null;
      const lat = this.lat, lat_t = this.lat_t, T1 = this.T1;
      let n1 = 0; for (const t of lat_t) if (t < T1) n1++;
      const l1 = lat.slice(0, n1).sort((a, b) => a - b);
      const pct = (a, p) => a.length ? a[Math.min(a.length - 1, Math.floor(p * a.length))] : NaN;
      const wa = (m.app_units + m.rel_units) / m.app_units;
      const a1 = m.h1[0], r1 = m.h1[1], a2 = m.app_units - a1, r2 = m.rel_units - r1;
      const wa1 = a1 ? (a1 + r1) / a1 : NaN, wa2 = a2 ? (a2 + r2) / a2 : NaN;
      const rt = m.reset_times, gaps = [];
      for (let i = 0; i < rt.length - 1; i++) gaps.push(rt[i + 1] - rt[i]);
      let cv = NaN;
      if (gaps.length > 2) {
        let mu = 0; for (const g of gaps) mu += g; mu /= gaps.length;
        let ss = 0; for (const g of gaps) ss += (g - mu) * (g - mu);
        cv = Math.sqrt(ss / gaps.length) / mu;
      }
      const nonempty = []; for (let z = 0; z < NZ; z++) if (this.z_live[z] > 0) nonempty.push(z);
      let pure = 0;
      for (const z of nonempty) { let k = 0; for (let c = 0; c < NC; c++) if (zc[z * NC + c] > 0) k++; if (k === 1) pure++; }
      const coll = [], zshare = [];
      for (let c = 0; c < NC; c++) {
        let own = 0; for (const z of nonempty) own += zc[z * NC + c];
        if (own <= 0) continue;
        const zs = nonempty.filter(z => zc[z * NC + c] > 0);
        let o = 0; for (const z of zs) o += this.z_live[z] - zc[z * NC + c];
        coll.push(o / own); zshare.push(zs.length / nonempty.length);
      }
      let sl1 = 0; for (const l of l1) sl1 += l;
      let liveSum = 0; for (let z = 0; z < NZ; z++) liveSum += this.z_live[z];
      const sum = a => { let s = 0; for (const x of a) s += x; return s; };
      const out = {
        policy: this.policy, seed: this.seed,
        util: (m.busy_app + m.busy_rel + m.busy_reset) / T,
        util_app: m.busy_app / T, util_rec: (m.busy_rel + m.busy_reset) / T,
        mean: sl1 / l1.length * 1e3, p50: pct(l1, 0.5) * 1e3, p99: pct(l1, 0.99) * 1e3, p999: pct(l1, 0.999) * 1e3,
        wa: wa, wa_h1: wa1, wa_h2: wa2, resets: m.resets,
        victim_live: m.victim_live / Math.max(1, m.victims),
        bk_app: m.bk_app / m.app_n,
        ev_write: (m.bk_app + m.bk_rel) / (m.app_n + m.rel_writes),
        rel_mean_kib: 4.0 * m.rel_units / Math.max(1, m.rel_writes),
        reset_cv: cv, pure: 100.0 * pure / Math.max(1, nonempty.length),
        collateral: sum(coll) / Math.max(1, coll.length), zone_share: sum(zshare) / Math.max(1, zshare.length),
        misfit: this.M_misfit - m.misfit0, fallbacks: this.fallbacks, stalls: this.stalls,
        live: liveSum / (NZ * this.CAP), free: this.nfree(), n: l1.length,
      };
      const win = (a) => {
        const lw = []; for (let i = 0; i < lat.length; i++) if (lat_t[i] >= a && lat_t[i] < a + 10.0) lw.push(lat[i]);
        lw.sort((x, y) => x - y);
        return {
          p99_win: pct(lw, 0.99) * 1e3, mean_win: lw.length ? sum(lw) / lw.length * 1e3 : null,
          p999_win: pct(lw, 0.999) * 1e3, max_win: lw.length ? lw[lw.length - 1] * 1e3 : null,
        };
      };
      if (this.t_ret !== null) {
        const tr = m.purge_trace, stp = Math.max(1, Math.floor(tr.length / 60)), trace = [];
        for (let i = 0; i < tr.length; i += stp) trace.push(tr[i]);
        Object.assign(out, {
          ret_units: m.ret_units, ret_zones: m.ret_zones, ret_coll: m.ret_coll, ret_pure: m.ret_pure,
          purge_units: m.purge_units, purge_resets: m.purge_resets,
          t_purge: this.t_purged !== null ? this.t_purged - this.t_ret : null,
        }, win(this.t_ret), { purge_left: this.purge.size, purge_trace: trace });
      } else if (P.win_at !== undefined && P.win_at !== null) {
        Object.assign(out, win(this.T0 + P.win_at));
      }
      return out;
    }

    runToEnd() { while (!this.advance(Infinity, 1e9)); return this.result || null; }
  }

  root.XLO = { Sim: Sim, DEFAULT: DEFAULT, POLICIES: POLICIES, PyRandom: PyRandom, EXT: EXT, LMIN: LMIN, LMAX: LMAX, RELMAX: RELMAX };
})(typeof window !== 'undefined' ? window : globalThis);
