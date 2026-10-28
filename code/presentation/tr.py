# tr.py -- truncated two-sided ideals (R)_{<=n} in the trace algebra, by grading blocks, mod p.
# (R)_{<=n} = span{ u r v : u, v traces, |u| + deg r + |v| <= n }. Dense forward elimination per block.
import time, numpy as np
from collections import defaultdict
from engine import P, inv, nf

DN = [1, 7, 34, 126, 384, 1008, 2353, 4999, 9835]
MEM_CAP = 1.5e9   # bytes per dense block; abort above
CHUNK = 1500      # rows updated at once (bounds the temporaries of the elimination)

_LEV = {}
def levels(n, alphabet=tuple(range(6))):
	L = _LEV.setdefault(tuple(alphabet), [[()]])
	while len(L) <= n:
		L.append(sorted({nf(w + (g,)) for w in L[-1] for g in alphabet}))
	return L[:n + 1]

def echelon(M):
	M %= P; R, Cn = M.shape; rk = 0; piv = []
	for c in range(Cn):
		if rk == R: break
		nz = np.flatnonzero(M[rk:, c])
		if len(nz) == 0: continue
		p = rk + int(nz[0])
		if p != rk: M[[rk, p]] = M[[p, rk]]
		M[rk, c:] = M[rk, c:] * inv(M[rk, c]) % P
		below = rk + 1 + np.flatnonzero(M[rk + 1:, c])
		for s0 in range(0, len(below), CHUNK):
			b = below[s0:s0 + CHUNK]
			M[b, c:] = (M[b, c:] - M[b, c][:, None] * M[rk, c:][None, :]) % P
		piv.append(c); rk += 1
	return piv, M[:rk]

class Ideal:
	def __init__(self, rels, n, gam, log=print, dry=False, cap=MEM_CAP, targets=None, keep=True, alphabet=tuple(range(6))):
		# targets: {name: poly}; their block components are reduced block by block (then the block is dropped
		# unless keep), result in self.member[name] (True = in the truncated ideal)
		t0 = time.time()
		self.n, self.gam = n, gam
		lev = levels(n, alphabet)
		blocks = defaultdict(list)
		for L in range(n, -1, -1):              # columns: longest traces first
			for w in lev[L]: blocks[gam(w)].append(w)
		self.blocks = blocks
		self.index = {k: {w: i for i, w in enumerate(ws)} for k, ws in blocks.items()}
		rows = defaultdict(set)
		for r in rels:
			# r is a poly, or (poly, degree used for the truncation) -- e.g. a parity component of a longer relation
			r, dr = r if isinstance(r, tuple) else (r, max(len(w) for w in r))
			items = list(r.items())
			for lu in range(n - dr + 1):
				for lv in range(n - dr - lu + 1):
					for u in lev[lu]:
						for v in lev[lv]:
							vec = defaultdict(int)
							for w, c in items:
								x = nf(u + w + v); vec[x] = (vec[x] + c) % P
							vec = [(x, c) for x, c in vec.items() if c]
							if not vec: continue
							k = gam(vec[0][0])
							ix = self.index[k]
							rows[k].add(tuple(sorted((ix[x], c) for x, c in vec)))
		nrows = sum(len(s) for s in rows.values())
		big = max(len(rows[k]) * len(blocks[k]) * 8 for k in rows) if rows else 0
		log(f"  n={n}: traces {sum(len(b) for b in blocks.values())}, blocks {len(blocks)}, max block cols {max(len(b) for b in blocks.values())}, "
			f"distinct rows {nrows}, largest dense block {big/1e6:.0f} MB  [{time.time()-t0:.0f}s]")
		if dry:
			for k in sorted(rows, key=lambda k: -len(rows[k]) * len(blocks[k]))[:6]:
				log(f"    block {k}: rows {len(rows[k])} cols {len(blocks[k])} dense {len(rows[k]) * len(blocks[k]) * 8 / 1e6:.0f} MB")
			return
		if big > cap: raise MemoryError(f"block of {big/1e9:.1f} GB")
		self.ech = {}
		rank = 0
		targets = targets or {}
		comps = defaultdict(dict)                 # block -> name -> component
		for name, p in targets.items():
			for w, c in p.items():
				comps[gam(w)].setdefault(name, {})[w] = c
		bad = defaultdict(int)
		self.pivlen = defaultdict(int)          # pivots by length of their column: dim (R)_{<=n} cap F_{<=m} = sum over lengths <= m
		for k in sorted(blocks, key=lambda k: len(rows.get(k, ())) * len(blocks[k])):
			s = rows.pop(k, set())
			M = np.zeros((len(s), len(blocks[k])), dtype=np.int64)
			for a, row in enumerate(s):
				for i, c in row: M[a, i] = c
			del s
			t1 = time.time()
			ech = echelon(M) if len(M) else ([], M)
			rank += len(ech[0])
			for pc in ech[0]: self.pivlen[len(blocks[k][pc])] += 1
			for name, q in comps.get(k, {}).items():
				if self._reduce(k, ech, q).any(): bad[name] += 1
			if keep: self.ech[k] = ech
			del M, ech
			if time.time() - t1 > 20: log(f"    block {k}: {len(blocks[k])} cols, {time.time()-t1:.0f}s  [{time.time()-t0:.0f}s]")
		self.member = {name: bad[name] == 0 for name in targets}
		self.rank = rank
		self.quot = sum(len(b) for b in blocks.values()) - rank
		log(f"  n={n}: rank {rank}, quotient dim {self.quot}, d_n = {DN[n] if n < len(DN) else '?'}  [{time.time()-t0:.0f}s]")

	def low(self, m): return sum(c for L, c in self.pivlen.items() if L <= m)

	def _reduce(self, k, ech, q):
		vec = np.zeros(len(self.blocks[k]), dtype=np.int64)
		for w, c in q.items(): vec[self.index[k][w]] = c % P
		piv, B = ech
		for a, pc in enumerate(piv):
			if vec[pc]: vec[pc:] = (vec[pc:] - vec[pc] * B[a, pc:]) % P
		return vec

	def residual(self, p):
		"""number of block components of p that do not reduce to zero (0 means p is in the truncated ideal)"""
		comp = defaultdict(dict)
		for w, c in p.items():
			assert len(w) <= self.n
			comp[self.gam(w)][w] = c
		bad = 0
		for k, q in comp.items():
			vec = np.zeros(len(self.blocks[k]), dtype=np.int64)
			for w, c in q.items(): vec[self.index[k][w]] = c % P
			if k in self.ech:
				piv, B = self.ech[k]
				for a, pc in enumerate(piv):
					if vec[pc]: vec[pc:] = (vec[pc:] - vec[pc] * B[a, pc:]) % P
			if vec.any(): bad += 1
		return bad
