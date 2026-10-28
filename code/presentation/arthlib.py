# arthlib.py -- helpers shared by est9.py, certs.py, cas.py (code/presentation), compare.py, luo.py (code/relations), chords.py (code/geometry).
# Arthamonov's relations (arth_rels.json) as gl.py trace polynomials; classes up to scalar; a truncated two-sided
# ideal restricted to chosen grading blocks (same algorithm as code/presentation/tr.py, rows built only for the blocks
# asked for, using that the gradings are additive: grade(u r v) = grade(u) + grade(r) + grade(v)).
import os, sys, time
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
PRES = os.path.normpath(os.path.join(HERE, '..', '..', 'code', 'presentation'))
for d in (PRES, HERE):
	if d not in sys.path: sys.path.insert(0, d)
import numpy as np
from collections import defaultdict
from engine import P, inv, nf, Engine
import gl
from gl import poly, add, sc, mul, deg, Consts, R4, R7fd, R7ch, S1, S2, R5, R6, R8, apar_split, gam_true, gam_G
from tr import levels, echelon, DN
import arth_rels

# gl letter <-> Arthamonov's O_1..O_6 (O1..O6 = a1, x3, a2, x1, a3, x2)
LET = {1: 0, 2: 5, 3: 1, 4: 3, 5: 2, 6: 4}
OIX = {v: k for k, v in LET.items()}
NAMES = ['a1', 'a2', 'a3', 'x1', 'x2', 'x3']

def consts(seed):
	E = Engine(0, 1, seed)
	return Consts(E.u, E.t)

def arth_polys(C):
	"""name -> trace polynomial (dict), {} if zero modulo R1-R3"""
	return {r['name']: arth_rels.trace_poly(r, C) for r in arth_rels.RELS}

def normalize(p):
	if not p: return ()
	top = max(p, key=lambda w: (len(w), w))
	c = inv(p[top])
	return tuple(sorted((w, v * c % P) for w, v in p.items()))

def classes(C):
	"""list of (names, poly) of the distinct nonzero relations up to scalar, in file order; and the zero names"""
	ps = arth_polys(C)
	groups, zero = {}, []
	for name, p in ps.items():
		if not p: zero.append(name); continue
		groups.setdefault(normalize(p), []).append(name)
	return [(names, ps[names[0]]) for names in groups.values()], zero, ps

def gset(p): return sorted({g for w in p for g in w})
def na(p): return len({g for w in p for g in w if g < 3})

def ideal_sets(C):
	r5, r6 = R5(C), R6(C)
	G = R4(C) + R7fd(C) + S1(C)
	return {
		'G': (G, gam_G),
		'G+R6': (G + list(r6.values()), gam_true),
		'R1-R8': (R4(C) + R7ch(C) + list(r5.values()) + list(r6.values()) + [R8(C)], gam_true),
	}

# ---- additive grades ----
def grade_vec(gam, w): return gam(w)
def gadd(a, b): return tuple(x ^ y for x, y in zip(a, b))

def components(p, gam):
	out = defaultdict(dict)
	for w, c in p.items(): out[gam(w)][w] = c
	return dict(out)

def peak_mb():
	# peak working set of this process (Windows), MB
	import ctypes, ctypes.wintypes as wt
	class PMC(ctypes.Structure):
		_fields_ = [('cb', wt.DWORD), ('PageFaultCount', wt.DWORD), ('PeakWorkingSetSize', ctypes.c_size_t),
			('WorkingSetSize', ctypes.c_size_t), ('QuotaPeakPagedPoolUsage', ctypes.c_size_t), ('QuotaPagedPoolUsage', ctypes.c_size_t),
			('QuotaPeakNonPagedPoolUsage', ctypes.c_size_t), ('QuotaNonPagedPoolUsage', ctypes.c_size_t),
			('PagefileUsage', ctypes.c_size_t), ('PeakPagefileUsage', ctypes.c_size_t)]
	c = PMC(); c.cb = ctypes.sizeof(PMC)
	k32, psapi = ctypes.windll.kernel32, ctypes.windll.psapi
	k32.GetCurrentProcess.restype = wt.HANDLE
	psapi.GetProcessMemoryInfo.argtypes = [wt.HANDLE, ctypes.POINTER(PMC), wt.DWORD]
	psapi.GetProcessMemoryInfo(k32.GetCurrentProcess(), ctypes.byref(c), c.cb)
	return c.PeakWorkingSetSize / 1e6

def reduce_vec(vec, ech):
	piv, B = ech
	for a, pc in enumerate(piv):
		if vec[pc]: vec[pc:] = (vec[pc:] - vec[pc] * B[a, pc:]) % P
	return vec

class RIdeal:
	"""(rels)_{<=n} restricted to the grading blocks in keys; dense elimination one block at a time.
	targets: {name: poly}; self.member[name] = True iff every block component of it reduces to zero. Echelon forms
	are dropped after use (keep=False), so memory is one dense block plus the rows of one group of blocks."""
	def __init__(self, rels, n, gam, keys, targets=None, cap=1.2e9, log=print, dry=False, group=4, keep=False):
		t0 = time.time()
		self.n, self.gam, self.keys = n, gam, set(keys)
		lev = levels(n)
		gr = {}                                   # grade of each trace up to length n
		for L in lev:
			for w in L: gr[w] = gam(w)
		self.blocks = {k: [] for k in self.keys}
		for L in range(n, -1, -1):
			for w in lev[L]:
				if gr[w] in self.keys: self.blocks[gr[w]].append(w)
		self.index = {k: {w: i for i, w in enumerate(ws)} for k, ws in self.blocks.items()}
		self.ncols = {k: len(self.blocks[k]) for k in self.keys}
		prep = []
		for r in rels:
			r, dr = r if isinstance(r, tuple) else (r, deg(r))
			gs = {gam(w) for w in r}
			assert len(gs) == 1, "relation not homogeneous for this grading"
			prep.append((list(r.items()), dr, gs.pop()))
		comps = defaultdict(dict)
		for name, p in (targets or {}).items():
			for k, q in components(p, gam).items():
				assert k in self.keys; comps[k][name] = q
		bad = defaultdict(int)
		self.nrows, self.rank, self.ech = {}, {}, {}
		order = sorted(self.keys)
		for g0 in range(0, len(order), group):
			ks = set(order[g0:g0 + group])
			rows = defaultdict(set)
			for items, dr, g_r in prep:
				for lu in range(n - dr + 1):
					for lv in range(n - dr - lu + 1):
						for u in lev[lu]:
							g_ur = gadd(gr[u], g_r)
							for v in lev[lv]:
								k = gadd(g_ur, gr[v])
								if k not in ks: continue
								vec = defaultdict(int)
								for w, c in items:
									x = nf(u + w + v); vec[x] = (vec[x] + c) % P
								ix = self.index[k]
								row = tuple(sorted((ix[x], c) for x, c in vec.items() if c))
								if row: rows[k].add(row)
			for k in ks: self.nrows[k] = len(rows.get(k, ()))
			big = max(self.nrows[k] * self.ncols[k] * 8 for k in ks)
			log(f"  n={n}: blocks {sorted(ks)}: rows {[self.nrows[k] for k in sorted(ks)]}, cols {[self.ncols[k] for k in sorted(ks)]}, "
				f"largest dense {big/1e6:.0f} MB  [{time.time()-t0:.0f}s, peak {peak_mb():.0f} MB]", flush=True)
			if dry: continue
			if big > cap: raise MemoryError(f"block of {big/1e9:.2f} GB > cap {cap/1e9:.2f} GB")
			for k in sorted(ks, key=lambda k: self.nrows[k] * self.ncols[k]):
				s = rows.pop(k, set())
				M = np.zeros((len(s), self.ncols[k]), dtype=np.int64)
				for a, row in enumerate(s):
					for i, c in row: M[a, i] = c
				del s
				t1 = time.time()
				ech = echelon(M) if len(M) else ([], M)
				self.rank[k] = len(ech[0])
				for name, q in comps.get(k, {}).items():
					vec = np.zeros(self.ncols[k], dtype=np.int64)
					for w, c in q.items(): vec[self.index[k][w]] = c % P
					if reduce_vec(vec, ech).any(): bad[name] += 1
				if keep: self.ech[k] = (ech[0], ech[1].copy())
				del M, ech
				if time.time() - t1 > 20: log(f"    block {k}: {self.ncols[k]} cols, {time.time()-t1:.0f}s", flush=True)
		self.member = {name: bad[name] == 0 for name in (targets or {})}
		self.time = time.time() - t0
		if not dry:
			log(f"  n={n}: rank {sum(self.rank.values())} in these blocks, quotient {sum(self.ncols.values()) - sum(self.rank.values())}  "
				f"[{self.time:.0f}s, peak {peak_mb():.0f} MB]", flush=True)

	def residual(self, p):
		"""number of block components of p that do not reduce to zero (needs keep=True)"""
		bad = 0
		for k, q in components(p, self.gam).items():
			vec = np.zeros(self.ncols[k], dtype=np.int64)
			for w, c in q.items(): vec[self.index[k][w]] = c % P
			if reduce_vec(vec, self.ech[k]).any(): bad += 1
		return bad

def evaluator(seed, box, m=2):
	E = Engine(box, m, seed)
	cache = {(): E.one}
	def word(w):
		if w not in cache: cache[w] = E.rmul(word(w[:-1]), w[-1])
		return cache[w]
	def ev(p):
		S = np.zeros_like(E.one)
		for w, c in p.items(): S = (S + c * word(w)) % P
		return S
	return E, ev
