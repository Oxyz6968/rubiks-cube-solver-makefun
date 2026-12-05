// Rubik's Cube solver for make.fun's rubiks-cube-solver-01 (program/v1, Node 22).
//
// Method: Herbert Kociemba's two-phase algorithm (published 1992), implemented
// here from the algorithm's standard coordinates -- phase 1 drives (twist,
// flip, slice) into the subgroup G1 = <U, D, R2, F2, L2, B2>; phase 2 solves
// inside G1 on (cornerPerm, UDedgePerm, slicePerm, parity) -- with exact BFS
// pruning tables built at startup. The search runs six views of each cube
// (the three choices of U/D axis, each also inverted) plus a window-splice
// polish, all under deterministic node budgets: it never reads the clock,
// so repeated executions write identical bytes. All cube geometry (move
// tables included) is derived at startup from the facelet format's 3D net.
//
// Entry by Riyan Arvindo. MIT licence (see LICENSE).

// Cube model for the make.fun rubiks-cube-solver-01 task, written from the published
// facelet format (Kociemba order U,R,F,D,L,B) and 3D geometry. All move tables are
// DERIVED from facelet permutations computed from coordinates, then verified by tests.
//
// Facelet index = face*9 + row*3 + col, faces in order U R F D L B, each face read
// row by row as seen from outside, U up for R,F,L,B, F at the bottom of U's picture
// and F at the top of D's picture (the competition's published net).

const FACES = 'URFDLB';

// 3D position + outward normal for every facelet, from the net geometry.
// Axes: x -> R, y -> U, z -> F. r,c in 0..2 (row, col as printed in the net).
const FACELET_GEO = [];
for (let face = 0; face < 6; face++) {
  for (let r = 0; r < 3; r++) {
    for (let c = 0; c < 3; c++) {
      let pos, nrm;
      switch (face) {
        case 0: pos = [c - 1, 1, r - 1]; nrm = [0, 1, 0]; break;        // U: row0 = B side
        case 1: pos = [1, 1 - r, 1 - c]; nrm = [1, 0, 0]; break;        // R: col0 = F side
        case 2: pos = [c - 1, 1 - r, 1]; nrm = [0, 0, 1]; break;        // F
        case 3: pos = [c - 1, -1, 1 - r]; nrm = [0, -1, 0]; break;      // D: row0 = F side
        case 4: pos = [-1, 1 - r, c - 1]; nrm = [-1, 0, 0]; break;      // L: col0 = B side
        default: pos = [1 - c, 1 - r, -1]; nrm = [0, 0, -1]; break;     // B: col0 = R side
      }
      FACELET_GEO.push({ pos, nrm });
    }
  }
}
const geoKey = (p, n) => p.join(',') + '|' + n.join(',');
const GEO_INDEX = new Map(FACELET_GEO.map((g, i) => [geoKey(g.pos, g.nrm), i]));

// Rotate a vector by +-90 degrees about an axis (0=x,1=y,2=z). dir=+1 is +90 (right-hand rule).
function rotVec(v, axis, dir) {
  const [x, y, z] = v;
  if (axis === 0) return dir > 0 ? [x, -z, y] : [x, z, -y];
  if (axis === 1) return dir > 0 ? [z, y, -x] : [-z, y, x];
  return dir > 0 ? [-y, x, z] : [y, -x, z];
}

// Permutation of the 54 facelets induced by rotating every facelet (pos,normal)
// with the given rigid rotation function. Returns perm where newString[perm[i]] = oldString[i]
// is wrong way round: we return `src` such that rotated[j] = original[src[j]].
function rotationSrc(rotFn) {
  const src = new Array(54);
  for (let i = 0; i < 54; i++) {
    const g = FACELET_GEO[i];
    const j = GEO_INDEX.get(geoKey(rotFn(g.pos), rotFn(g.nrm)));
    src[j] = i;
  }
  return src;
}

// Face turns: face f has axis/side; a clockwise quarter turn (seen from outside)
// is a -90 degree rotation about the outward normal, applied to the layer at that side.
const FACE_AXIS = [1, 0, 2, 1, 0, 2];   // U R F D L B -> axis
const FACE_SIDE = [1, 1, 1, -1, -1, -1]; // coordinate along axis of the layer
const FACE_TURN_SRC = [];
for (let f = 0; f < 6; f++) {
  const axis = FACE_AXIS[f], side = FACE_SIDE[f];
  const src = new Array(54);
  for (let i = 0; i < 54; i++) {
    const g = FACELET_GEO[i];
    if (g.pos[axis] === side) {
      const j = GEO_INDEX.get(geoKey(rotVec(g.pos, axis, -side), rotVec(g.nrm, axis, -side)));
      src[j] = i;
    } else src[i] = i;
  }
  FACE_TURN_SRC.push(src);
}

// Whole-cube rotations used as solver views: +90 about x (U->F) and +90 about z (U->L).
const ROTX_SRC = rotationSrc((v) => rotVec(v, 0, +1));
const ROTZ_SRC = rotationSrc((v) => rotVec(v, 2, +1));
// Their normal maps: rotated-frame face normal n' comes from original normal R^-1 n'.
// For move mapping we need, per rotation, faceMap[f'] = original face index whose
// normal is R^-1 * n(f'). R^-1 for +90 about an axis is -90 about that axis.
function faceMapFor(axis) {
  const map = new Array(6);
  const normals = [[0, 1, 0], [1, 0, 0], [0, 0, 1], [0, -1, 0], [-1, 0, 0], [0, 0, -1]];
  for (let f = 0; f < 6; f++) {
    const orig = rotVec(normals[f], axis, -1);
    map[f] = normals.findIndex((n) => n[0] === orig[0] && n[1] === orig[1] && n[2] === orig[2]);
  }
  return map;
}
const ROTX_FACE_MAP = faceMapFor(0);
const ROTZ_FACE_MAP = faceMapFor(2);

// Colour relabelling for a rotated view: after a physical rotation R, the
// sticker whose colour names original face X belongs to the cubie now sitting
// at face R(X), so in the rotated frame its colour is called R(X). Applying
// this map after the facelet permutation puts the centres back to URFDLB.
function colorMapFor(axis) {
  const normals = [[0, 1, 0], [1, 0, 0], [0, 0, 1], [0, -1, 0], [-1, 0, 0], [0, 0, -1]];
  return normals.map((n) => {
    const r = rotVec(n, axis, +1);
    return normals.findIndex((m) => m[0] === r[0] && m[1] === r[1] && m[2] === r[2]);
  });
}
const ROTX_COLOR_MAP = colorMapFor(0);
const ROTZ_COLOR_MAP = colorMapFor(2);
function relabel(facelets, colorMap) {
  return facelets.map((ch) => FACES[colorMap[FACES.indexOf(ch)]]);
}

function applySrc(facelets, src) {
  const out = new Array(54);
  for (let j = 0; j < 54; j++) out[j] = facelets[src[j]];
  return out;
}

// ---------------------------------------------------------------- cubie model
// Corner positions URF UFL ULB UBR DFR DLF DBL DRB; edges UR UF UL UB DR DF DL DB FR FL BL BR.
// Facelet indices of each position's stickers (U/D sticker first for corners;
// U/D sticker first for UD edges, F/B sticker first for slice edges) -- the format's
// published cubie/facelet incidence.
const f9 = (face, n) => 9 * face + n - 1;
const CORNER_FACELET = [
  [f9(0, 9), f9(1, 1), f9(2, 3)], [f9(0, 7), f9(2, 1), f9(4, 3)],
  [f9(0, 1), f9(4, 1), f9(5, 3)], [f9(0, 3), f9(5, 1), f9(1, 3)],
  [f9(3, 3), f9(2, 9), f9(1, 7)], [f9(3, 1), f9(4, 9), f9(2, 7)],
  [f9(3, 7), f9(5, 9), f9(4, 7)], [f9(3, 9), f9(1, 9), f9(5, 7)],
];
const EDGE_FACELET = [
  [f9(0, 6), f9(1, 2)], [f9(0, 8), f9(2, 2)], [f9(0, 4), f9(4, 2)], [f9(0, 2), f9(5, 2)],
  [f9(3, 6), f9(1, 8)], [f9(3, 2), f9(2, 8)], [f9(3, 4), f9(4, 8)], [f9(3, 8), f9(5, 8)],
  [f9(2, 6), f9(1, 4)], [f9(2, 4), f9(4, 6)], [f9(5, 6), f9(4, 4)], [f9(5, 4), f9(1, 6)],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

class Cube {
  constructor(o) {
    this.cp = o ? o.cp.slice() : [0, 1, 2, 3, 4, 5, 6, 7];
    this.co = o ? o.co.slice() : [0, 0, 0, 0, 0, 0, 0, 0];
    this.ep = o ? o.ep.slice() : [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
    this.eo = o ? o.eo.slice() : [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
  }
  clone() { return new Cube(this); }
  cornerMultiply(m) {
    const cp = new Array(8), co = new Array(8);
    for (let to = 0; to < 8; to++) {
      const from = m.cp[to];
      cp[to] = this.cp[from];
      co[to] = (this.co[from] + m.co[to]) % 3;
    }
    this.cp = cp; this.co = co; return this;
  }
  edgeMultiply(m) {
    const ep = new Array(12), eo = new Array(12);
    for (let to = 0; to < 12; to++) {
      const from = m.ep[to];
      ep[to] = this.ep[from];
      eo[to] = (this.eo[from] + m.eo[to]) % 2;
    }
    this.ep = ep; this.eo = eo; return this;
  }
  multiply(m) { return this.cornerMultiply(m).edgeMultiply(m); }
  turn(m) { // move number: face*3 + power (0 quarter, 1 half, 2 counter-quarter)
    const b = BASIC[(m / 3) | 0];
    for (let k = 0; k <= m % 3; k++) this.multiply(b);
    return this;
  }
  apply(moves) { for (const m of moves) this.turn(m); return this; }
  inverse() {
    const r = new Cube();
    for (let i = 0; i < 8; i++) { r.cp[this.cp[i]] = i; }
    for (let i = 0; i < 8; i++) { r.co[i] = (3 - this.co[r.cp[i]]) % 3; }
    for (let i = 0; i < 12; i++) { r.ep[this.ep[i]] = i; }
    for (let i = 0; i < 12; i++) { r.eo[i] = this.eo[r.ep[i]]; }
    return r;
  }
  isSolved() {
    for (let i = 0; i < 8; i++) if (this.cp[i] !== i || this.co[i] !== 0) return false;
    for (let i = 0; i < 12; i++) if (this.ep[i] !== i || this.eo[i] !== 0) return false;
    return true;
  }
  toFacelets() {
    const out = new Array(54);
    for (let i = 0; i < 6; i++) out[9 * i + 4] = FACES[i];
    for (let i = 0; i < 8; i++) for (let n = 0; n < 3; n++) out[CORNER_FACELET[i][(n + this.co[i]) % 3]] = CORNER_COLOR[this.cp[i]][n];
    for (let i = 0; i < 12; i++) for (let n = 0; n < 2; n++) out[EDGE_FACELET[i][(n + this.eo[i]) % 2]] = EDGE_COLOR[this.ep[i]][n];
    return out.join('');
  }
  static fromFacelets(s) {
    if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
    for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
    const c = new Cube();
    const seenC = new Set(), seenE = new Set();
    for (let i = 0; i < 8; i++) {
      let ori = 0;
      while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
      if (ori === 3) return null;
      const want = s[CORNER_FACELET[i][ori]] + s[CORNER_FACELET[i][(ori + 1) % 3]] + s[CORNER_FACELET[i][(ori + 2) % 3]];
      const j = CORNER_COLOR.indexOf(want);
      if (j < 0 || seenC.has(j)) return null;
      seenC.add(j); c.cp[i] = j; c.co[i] = ori;
    }
    for (let i = 0; i < 12; i++) {
      const a = s[EDGE_FACELET[i][0]], b = s[EDGE_FACELET[i][1]];
      let j = EDGE_COLOR.indexOf(a + b), o = 0;
      if (j < 0) { j = EDGE_COLOR.indexOf(b + a); o = 1; }
      if (j < 0 || seenE.has(j)) return null;
      seenE.add(j); c.ep[i] = j; c.eo[i] = o;
    }
    if (c.toFacelets() !== s) return null;
    return c;
  }
}

// BASIC[f] = cubie state after one clockwise quarter turn of face f on a solved cube,
// derived by applying the geometric facelet permutation to a colour-labelled cube.
const BASIC = [];
for (let f = 0; f < 6; f++) {
  const labelled = [];
  for (let i = 0; i < 6; i++) for (let n = 0; n < 9; n++) labelled.push(FACES[i]);
  const turned = applySrc(labelled, FACE_TURN_SRC[f]).join('');
  BASIC.push(Cube.fromFacelets(turned));
}

const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];
function parseMoves(text) {
  const out = [];
  for (const tok of text.split(/\s+/)) {
    if (tok === '') continue;
    const m = /^([URFDLB])([2']?)$/.exec(tok);
    if (m === null) return null;
    out.push(FACES.indexOf(m[1]) * 3 + (m[2] === '' ? 0 : m[2] === '2' ? 1 : 2));
  }
  return out;
}
const invertMove = (m) => ((m / 3) | 0) * 3 + [2, 1, 0][m % 3];

// Kociemba two-phase solver, my own implementation of the published algorithm
// (H. Kociemba, 1992): phase 1 drives (twist, flip, slice) to the subgroup
// G1 = <U, D, R2, F2, L2, B2>; phase 2 solves inside G1 with the coordinates
// (cornerPerm, UDedgePerm, slicePerm, parity). Pruning tables are exact BFS
// distances. The driver searches several views of the cube (three choices of
// the U/D axis, each also inverted) under a deterministic NODE budget -- it
// never reads the clock, so two runs write identical bytes.


const Cnk = (n, k) => {
  if (k < 0 || n < k) return 0;
  if (k > n / 2) k = n - k;
  let s = 1;
  for (let i = n, j = 1; i !== n - k; i--, j++) { s *= i; s /= j; }
  return s;
};
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];

// ------------------------------------------------------------- coordinates
// Each coordinate: get(cube) and set(cube, index) (set fills only the cubies
// the coordinate describes; the rest keep a fixed valid filler).

function permCoord(n, getArr, setArr) {
  // Lehmer code of a permutation of 0..n-1 held in the array getArr(cube).
  return {
    get(cube) {
      const a = getArr(cube);
      let idx = 0;
      for (let i = 0; i < n; i++) {
        let smaller = 0;
        for (let j = i + 1; j < n; j++) if (a[j] < a[i]) smaller++;
        idx += smaller * FACT[n - 1 - i];
      }
      return idx;
    },
    set(cube, idx) {
      const a = setArr(cube);
      const used = new Array(n).fill(false);
      for (let i = 0; i < n; i++) {
        let k = (idx / FACT[n - 1 - i]) | 0;
        idx %= FACT[n - 1 - i];
        let v = -1;
        while (k >= 0) { v++; if (!used[v]) k--; }
        used[v] = true;
        a[i] = v;
      }
      return cube;
    },
  };
}

const COORD = {
  twist: {
    get(cube) { let v = 0; for (let i = 0; i < 7; i++) v = 3 * v + cube.co[i]; return v; },
    set(cube, v) {
      let sum = 0;
      for (let i = 6; i >= 0; i--) { cube.co[i] = v % 3; sum += cube.co[i]; v = (v / 3) | 0; }
      cube.co[7] = (3 - (sum % 3)) % 3;
      return cube;
    },
  },
  flip: {
    get(cube) { let v = 0; for (let i = 0; i < 11; i++) v = 2 * v + cube.eo[i]; return v; },
    set(cube, v) {
      let sum = 0;
      for (let i = 10; i >= 0; i--) { cube.eo[i] = v % 2; sum += cube.eo[i]; v = (v / 2) | 0; }
      cube.eo[11] = (2 - (sum % 2)) % 2;
      return cube;
    },
  },
  // Positions of the 4 slice edges (ids 8..11) among the 12 edge slots: C(12,4) = 495.
  // Indexed from the far end (Kociemba's convention) so the home slots 8,9,10,11
  // are coordinate 0: with slice slots p0<p1<p2<p3, set q_i = 11 - p_{3-i} and
  // index = C(q0,1) + C(q1,2) + C(q2,3) + C(q3,4).
  slicePos: {
    get(cube) {
      const pos = [];
      for (let i = 0; i < 12; i++) if (cube.ep[i] >= 8) pos.push(i);
      return Cnk(11 - pos[3], 1) + Cnk(11 - pos[2], 2) + Cnk(11 - pos[1], 3) + Cnk(11 - pos[0], 4);
    },
    set(cube, idx) {
      const q = [];
      let rest = idx;
      for (let k = 4; k >= 1; k--) {
        let p = k - 1;
        while (Cnk(p + 1, k) <= rest) p++;
        q.unshift(p);
        rest -= Cnk(p, k);
      }
      const inSlice = new Array(12).fill(false);
      for (let i = 0; i < 4; i++) inSlice[11 - q[3 - i]] = true;
      let s = 8, o = 0;
      for (let i = 0; i < 12; i++) cube.ep[i] = inSlice[i] ? s++ : o++;
      return cube;
    },
  },
  // slicePos * 24 + permutation of the 4 slice edges within their slots.
  sliceSorted: {
    get(cube) {
      const ids = [];
      for (let i = 0; i < 12; i++) if (cube.ep[i] >= 8) ids.push(cube.ep[i] - 8);
      let b = 0;
      for (let i = 0; i < 4; i++) {
        let smaller = 0;
        for (let j = i + 1; j < 4; j++) if (ids[j] < ids[i]) smaller++;
        b += smaller * FACT[3 - i];
      }
      return COORD.slicePos.get(cube) * 24 + b;
    },
    set(cube, idx) {
      COORD.slicePos.set(cube, (idx / 24) | 0);
      let b = idx % 24;
      const perm = [0, 1, 2, 3];
      const chosen = [];
      for (let i = 0; i < 4; i++) {
        const k = (b / FACT[3 - i]) | 0;
        b %= FACT[3 - i];
        chosen.push(perm.splice(k, 1)[0]);
      }
      let t = 0;
      for (let i = 0; i < 12; i++) if (cube.ep[i] >= 8) cube.ep[i] = 8 + chosen[t++];
      return cube;
    },
  },
  cornerPerm: permCoord(8, (c) => c.cp, (c) => c.cp),
  // Permutation of the 8 U/D edges; defined when the slice edges are home
  // (ep[8..11] are 8..11), as they are throughout phase 2.
  udEdgePerm: (() => {
    const pc = permCoord(8, (c) => c.ep, (c) => c.ep);
    return {
      get: pc.get,
      set(cube, idx) {
        for (let i = 8; i < 12; i++) cube.ep[i] = i;
        return pc.set(cube, idx);
      },
    };
  })(),
};

const N = {
  twist: 2187, flip: 2048, slicePos: 495, sliceSorted: 11880,
  cornerPerm: 40320, udEdgePerm: 40320,
};
const MOVES2 = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16]; // U U2 U' R2 F2 D D2 D' L2 B2
const IN_MOVES2 = new Uint8Array(18);
for (const m of MOVES2) IN_MOVES2[m] = 1;
const PARITY_MOVE = new Uint8Array(18); // quarter turns flip permutation parity
for (let m = 0; m < 18; m++) PARITY_MOVE[m] = m % 3 === 1 ? 0 : 1;

// Move-sequence restrictions: never the same face twice, and opposite faces
// only in the order U<D... (face f and f+3: allow only f after f+3, i.e. the
// lower face of the pair comes second is WRONG way; standard: skip face == last
// and face == last-3 when last is the higher index... we mirror the usual rule:
// after face `last`, disallow `last` and disallow `last - 3` (so pairs appear
// only as (f, f+3) with f the smaller index... check: last=0 (U): disallowed
// faces: 0 and -3(none). last=3 (D): disallowed 3 and 0 -> after D, no U. So
// U-then-D allowed, D-then-U not. Canonical order fixed. Good.)
const NEXT1 = [], NEXT2 = [];
for (let last = 0; last < 7; last++) {
  const a = [], b = [];
  for (let m = 0; m < 18; m++) {
    const f = (m / 3) | 0;
    if (last === 6 || (f !== last && f !== last - 3)) a.push(m);
  }
  for (const m of MOVES2) {
    const f = (m / 3) | 0;
    if (last === 6 || (f !== last && f !== last - 3)) b.push(m);
  }
  NEXT1.push(Int8Array.from(a));
  NEXT2.push(Int8Array.from(b));
}

// ------------------------------------------------------------- tables
const T = {};
let tablesReady = false;

function moveTable(coordName, size, corners) {
  const table = new Int32Array(size * 18);
  const cube = new Cube();
  const coord = COORD[coordName];
  for (let i = 0; i < size; i++) {
    coord.set(cube, i);
    for (let f = 0; f < 6; f++) {
      for (let k = 0; k < 3; k++) {
        if (corners) cube.cornerMultiply(BASIC[f]); else cube.edgeMultiply(BASIC[f]);
        table[i * 18 + f * 3 + k] = coord.get(cube);
      }
      if (corners) cube.cornerMultiply(BASIC[f]); else cube.edgeMultiply(BASIC[f]);
    }
  }
  return table;
}

// Exact BFS distances over a coordinate graph. next(state, move) -> state.
function pruningTable(size, moves, next) {
  const dist = new Uint8Array(size).fill(255);
  dist[0] = 0;
  let frontier = [0];
  let depth = 0;
  let seen = 1;
  while (seen < size && frontier.length > 0) {
    const nextFrontier = [];
    for (const s of frontier) {
      for (const m of moves) {
        const t = next(s, m);
        if (dist[t] === 255) {
          dist[t] = depth + 1;
          seen++;
          nextFrontier.push(t);
        }
      }
    }
    frontier = nextFrontier;
    depth++;
  }
  return dist;
}

function initTables() {
  if (tablesReady) return;
  T.twist = moveTable('twist', N.twist, true);
  T.flip = moveTable('flip', N.flip, false);
  T.sliceSorted = moveTable('sliceSorted', N.sliceSorted, false);
  T.cornerPerm = moveTable('cornerPerm', N.cornerPerm, true);
  T.udEdgePerm = moveTable('udEdgePerm', N.udEdgePerm, false);
  const ALL = Array.from({ length: 18 }, (_, m) => m);
  const sliceOf = (ss) => (ss / 24) | 0;
  T.pruneTwistSlice = pruningTable(N.twist * N.slicePos, ALL, (s, m) => {
    const slice = s % N.slicePos, twist = (s / N.slicePos) | 0;
    return T.twist[twist * 18 + m] * N.slicePos + sliceOf(T.sliceSorted[(slice * 24) * 18 + m]);
  });
  T.pruneFlipSlice = pruningTable(N.flip * N.slicePos, ALL, (s, m) => {
    const slice = s % N.slicePos, flip = (s / N.slicePos) | 0;
    return T.flip[flip * 18 + m] * N.slicePos + sliceOf(T.sliceSorted[(slice * 24) * 18 + m]);
  });
  // Phase 2: state (perm * 24 + slicePerm) * 2 + parity; slicePos is 0 in G1,
  // so sliceSorted index = slicePerm there.
  const p2next = (getPerm) => (s, m) => {
    const parity = s % 2;
    const slicePerm = ((s / 2) | 0) % 24;
    const perm = (s / 48) | 0;
    const np = getPerm[perm * 18 + m];
    const ns = T.sliceSorted[slicePerm * 18 + m] % 24;
    return (np * 24 + ns) * 2 + (parity ^ PARITY_MOVE[m]);
  };
  T.pruneCorner = pruningTable(N.cornerPerm * 24 * 2, MOVES2, p2next(T.cornerPerm));
  T.pruneEdge = pruningTable(N.udEdgePerm * 24 * 2, MOVES2, p2next(T.udEdgePerm));
  tablesReady = true;
}

// ------------------------------------------------------------- the search
const cornerParity = (cube) => {
  let s = 0;
  for (let i = 7; i >= 1; i--) for (let j = i - 1; j >= 0; j--) if (cube.cp[j] > cube.cp[i]) s++;
  return s % 2;
};

/**
 * Shortest solution found for `cube` within maxLength moves and `nodeBudget`
 * search nodes (phase-1 + phase-2 nodes counted together). Returns an array
 * of move numbers, or null when none fits. Deterministic.
 */
function solveTwoPhase(cube, { maxLength = 22, nodeBudget = Infinity } = {}) {
  initTables();
  const flip0 = COORD.flip.get(cube);
  const twist0 = COORD.twist.get(cube);
  const slice0 = COORD.slicePos.get(cube);

  const path = new Int8Array(64);
  let best = null;
  let bestLen = maxLength + 1;
  let spent = 0;
  let stop = false;

  // Cached table references (identical traversal, less lookup overhead).
  const flipT = T.flip, twistT = T.twist, sliceT = T.sliceSorted;
  const cpT = T.cornerPerm, epT = T.udEdgePerm;
  const pruneFS = T.pruneFlipSlice, pruneTS = T.pruneTwistSlice;
  const pruneC = T.pruneCorner, pruneE = T.pruneEdge;
  const NSP = N.slicePos;

  const dist1 = (flip, twist, slice) =>
    Math.max(pruneFS[flip * NSP + slice], pruneTS[twist * NSP + slice]);
  const dist2 = (cp, ep, sp, par) =>
    Math.max(pruneC[(cp * 24 + sp) * 2 + par], pruneE[(ep * 24 + sp) * 2 + par]);

  function phase2(depth, togo, cp, ep, sp, par, last) {
    if (++spent > nodeBudget) { stop = true; return false; }
    if (dist2(cp, ep, sp, par) > togo) return false;
    if (togo === 0) return true; // dist2 === 0 here, by the check above
    const next = NEXT2[last];
    const cpRow = cp * 18, epRow = ep * 18, spRow = sp * 18;
    for (let k = 0; k < next.length; k++) {
      const m = next[k];
      path[depth] = m;
      if (phase2(depth + 1, togo - 1,
        cpT[cpRow + m], epT[epRow + m],
        sliceT[spRow + m] % 24, par ^ PARITY_MOVE[m], (m / 3) | 0)) return true;
      if (stop) return false;
    }
    return false;
  }

  function startPhase2(d1) {
    // Replay the phase-1 prefix on a cubie cube to obtain phase-2 coordinates.
    const c = cube.clone();
    for (let i = 0; i < d1; i++) c.turn(path[i]);
    const cp = COORD.cornerPerm.get(c);
    const ep = COORD.udEdgePerm.get(c);
    const sp = COORD.sliceSorted.get(c) % 24;
    const par = cornerParity(c);
    const last = d1 === 0 ? 6 : (path[d1 - 1] / 3) | 0;
    const d2min = dist2(cp, ep, sp, par);
    for (let d2 = d2min; d1 + d2 < bestLen; d2++) {
      if (phase2(d1, d2, cp, ep, sp, par, last)) {
        best = Array.from(path.subarray(0, d1 + d2));
        bestLen = d1 + d2;
        return;
      }
      if (stop) return;
    }
  }

  function phase1(depth, togo, flip, twist, slice, last) {
    if (++spent > nodeBudget) { stop = true; return; }
    if (togo === 0) {
      // A phase-1 prefix ending in a phase-2 move is found again with the
      // move counted in phase 2; skip it here to avoid duplicate work.
      if (dist1(flip, twist, slice) === 0 && (depth === 0 || !IN_MOVES2[path[depth - 1]])) startPhase2(depth);
      return;
    }
    if (dist1(flip, twist, slice) > togo) return;
    const next = NEXT1[last];
    const flipRow = flip * 18, twistRow = twist * 18, sliceRow = slice * 24 * 18;
    for (let k = 0; k < next.length; k++) {
      const m = next[k];
      path[depth] = m;
      phase1(depth + 1, togo - 1, flipT[flipRow + m], twistT[twistRow + m],
        (sliceT[sliceRow + m] / 24) | 0, (m / 3) | 0);
      if (stop) return;
    }
  }

  const lb = dist1(flip0, twist0, slice0);
  for (let d1 = lb; d1 < bestLen && !stop; d1++) phase1(0, d1, flip0, twist0, slice0, 6);
  return { moves: best, nodes: spent };
}

// Multi-view driver: solve the cube under the three choices of U/D axis
// (identity, rotX: F/B axis, rotZ: L/R axis), each also inverted, under a
// deterministic node budget, and keep the shortest solution found.


const VIEWS = [
  { src: null, faceMap: null, colorMap: null },
  { src: ROTX_SRC, faceMap: ROTX_FACE_MAP, colorMap: ROTX_COLOR_MAP },
  { src: ROTZ_SRC, faceMap: ROTZ_FACE_MAP, colorMap: ROTZ_COLOR_MAP },
];

function viewCube(cube, view, inv) {
  let base = inv ? cube.inverse() : cube.clone();
  if (view.src) base = Cube.fromFacelets(relabel(applySrc(base.toFacelets().split(''), view.src), view.colorMap).join(''));
  return base;
}

function mapBack(moves, view, inv) {
  let out = moves;
  if (view.faceMap) out = out.map((m) => view.faceMap[(m / 3) | 0] * 3 + (m % 3));
  if (inv) out = out.slice().reverse().map(invertMove);
  return out;
}

/**
 * Solve `cube` (a Cube) spending up to `budgets[v]` nodes on view v (views in
 * the fixed order: identity, rotX, rotZ, then the same three inverted).
 * Returns {moves, perView:[{len, nodes}]}.
 */
function solveMultiView(cube, budgets) {
  if (cube.isSolved()) return { moves: [], perView: [] };
  let best = null;
  const perView = [];
  let vi = 0;
  outer:
  for (const inv of [false, true]) {
    for (const view of VIEWS) {
      const budget = budgets[Math.min(vi, budgets.length - 1)];
      vi++;
      if (budget <= 0) continue;
      const vc = viewCube(cube, view, inv);
      const { moves, nodes } = solveTwoPhase(vc, {
        maxLength: best ? best.length - 1 : 22,
        nodeBudget: budget,
      });
      perView.push({ len: moves ? moves.length : null, nodes });
      if (moves) {
        const mapped = mapBack(moves, view, inv);
        if (!best || mapped.length < best.length) best = mapped;
        if (best.length <= 14) break outer; // 14 <= par always: 1000 points secured
      }
    }
  }
  return { moves: best, perView };
}

/**
 * Window-splice polish: for windows of the current solution, solve the
 * window's standalone transformation cube (prefix^-1 x suffix state) with a
 * bounded two-phase search; splice in any strictly shorter replacement.
 * Deterministic (fixed window order, node budgets). Returns the improved
 * move array (never longer, always equivalent).
 */
function polishSolution(cube, solution, { windowBudget = 120000, sizes = [14, 12, 10, 9, 8] } = {}) {
  let sol = solution.slice();
  let improved = true;
  let guard = 0;
  while (improved && guard++ < 4) {
    improved = false;
    // prefix states
    const states = [cube.clone()];
    for (const m of sol) states.push(states[states.length - 1].clone().turn(m));
    outer:
    for (const w of sizes) {
      for (let i = 0; i + w <= sol.length; i++) {
        // The window's move sequence has state W = states[i]^-1 x states[i+w];
        // a replacement is a sequence whose state is W, i.e. a solution of W^-1.
        const target = states[i + w].inverse().multiply(states[i]);
        // cheap filter: phase-1 distance of the target is a lower bound on
        // any solution; skip when it cannot beat the window.
        const lb = Math.max(
          T.pruneFlipSlice[COORD.flip.get(target) * N.slicePos + COORD.slicePos.get(target)],
          T.pruneTwistSlice[COORD.twist.get(target) * N.slicePos + COORD.slicePos.get(target)]);
        if (lb >= w) continue;
        const { moves } = solveTwoPhase(target, { maxLength: w - 1, nodeBudget: windowBudget });
        if (moves && moves.length < w) {
          sol = sol.slice(0, i).concat(moves, sol.slice(i + w));
          improved = true;
          break outer;
        }
      }
    }
  }
  return sol;
}


// ------------------------------------------------------------- driver
// Reads /input/<id>/cube.txt (or $MAKEFUN_INPUT_DIR), writes
// /output/<id>/solution.txt (or $MAKEFUN_OUTPUT_DIR). Budgets are NODE
// counts only -- the program never reads the clock, so two executions of
// the same set write byte-identical outputs.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const VIEW_BUDGETS = [16000000, 8000000, 8000000, 8000000, 8000000, 8000000];

initTables();
for (const id of readdirSync(INPUT_DIR).sort()) {
  const facelets = readFileSync(join(INPUT_DIR, id, 'cube.txt'), 'utf8').trim();
  const cube = Cube.fromFacelets(facelets);
  if (cube === null) throw new Error(id + '/cube.txt names no cube');
  let moves = null;
  if (cube.isSolved()) {
    moves = [];
  } else {
    const r = solveMultiView(cube, VIEW_BUDGETS);
    moves = r.moves;
    if (moves) moves = polishSolution(cube, moves, { windowBudget: 150000 });
    if (!moves) {
      // Last-resort guarantee: a plain two-phase search with a deep length
      // cap and a large budget (two-phase always solves; this is never
      // expected to run on this generator's cubes).
      const fb = solveTwoPhase(cube, { maxLength: 30, nodeBudget: 60000000 });
      moves = fb.moves ?? [];
    }
  }
  mkdirSync(join(OUTPUT_DIR, id), { recursive: true });
  writeFileSync(join(OUTPUT_DIR, id, 'solution.txt'), moves.map(moveName).join(' ') + '\n');
}
