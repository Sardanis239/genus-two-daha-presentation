# engine.py -- six generators of A_{q,t} as elements of the crossed product, evaluated mod p.
# An operator sum_l c_l(X) delta^l is stored by the values c_l(X0) at m random base points X0,
# on the box l in [-n..n]^3 (doubled indices: delta_i^a <-> l_i = a). Right multiplication by a
# generator g only needs the coefficients of g at the shifted points q^l X0, which are tabulated.
# Run with: py -3.12
import numpy as np, random, itertools, sys

P = 2147483629  # prime < 2^31, products fit in int64

def inv(x): return pow(int(x) % P, P - 2, P)

class Engine:
	def __init__(self, n, m, seed, v=None, t=None):
		# v = q^{1/2}, t = t of the paper; random in F_p unless given
		rnd = random.Random(seed)
		self.n, self.m = n, m
		self.u = rnd.randrange(2, P)  # u = q^{1/4}
		self.v = v if v is not None else self.u * self.u % P
		self.t = t if t is not None else rnd.randrange(2, P)
		self.X0 = [[rnd.randrange(2, P) for _ in range(3)] for _ in range(m)]
		N = 2 * n + 1
		self.N = N
		vp = {l: pow(self.v, l % (P - 1), P) for l in range(-n - 1, n + 2)}
		# Y[pt][i][l] = v^l X0_i
		shape = (N, N, N, m)
		self.G = []  # list of generators: list of (shift, table)
		ti = inv(self.t)
		tabs = {k: {(a, b): np.zeros(shape, dtype=np.int64) for a in (-1, 1) for b in (-1, 1)} for k in range(3)}
		chit = [np.zeros(shape, dtype=np.int64) for _ in range(3)]
		for pt in range(m):
			Y = [[self.X0[pt][i] * vp[l] % P for l in range(-n, n + 1)] for i in range(3)]
			Yi = [[inv(y) for y in Y[i]] for i in range(3)]
			D = [[inv(Y[i][l] - Yi[i][l]) for l in range(N)] for i in range(3)]
			for i in range(3):
				for l in range(N):
					idx = [slice(None)] * 3 + [pt]
					idx[i] = l
					chit[i][tuple(idx)] = (Y[i][l] + Yi[i][l]) % P
			for k in range(3):
				i, j = [x for x in range(3) if x != k]
				for li in range(N):
					for lj in range(N):
						for lk in range(N):
							for a in (-1, 1):
								for b in (-1, 1):
									yi = Y[i][li] if a == 1 else Yi[i][li]
									yj = Y[j][lj] if b == 1 else Yi[j][lj]
									mon = yi * yj % P
									num = (1 - self.t * Y[k][lk] % P * mon) % P * ((1 - self.t * Yi[k][lk] % P * mon) % P) % P
									val = a * b * num % P * ti % P * inv(mon) % P * D[i][li] % P * D[j][lj] % P
									idx = [0, 0, 0, pt]
									idx[i], idx[j], idx[k] = li, lj, lk
									tabs[k][(a, b)][tuple(idx)] = val
		for k in range(3):
			i, j = [x for x in range(3) if x != k]
			terms = []
			for (a, b), T in tabs[k].items():
				s = [0, 0, 0]
				s[i], s[j] = a, b
				terms.append((tuple(s), T))
			self.G.append(terms)
		for k in range(3):
			self.G.append([((0, 0, 0), chit[k])])
		self.one = np.zeros(shape, dtype=np.int64)
		self.one[n, n, n, :] = 1

	def rmul(self, W, g):
		# W * generator g
		out = np.zeros_like(W)
		for s, T in self.G[g]:
			Z = (W * T) % P
			out = (out + shifted(Z, s)) % P
		return out

	def word(self, w):
		W = self.one
		for g in w:
			W = self.rmul(W, g)
		return W

def shifted(Z, s):
	# out[l] = Z[l - s], zero outside the box (words never leave the box if len <= n)
	out = np.zeros_like(Z)
	src = [slice(None)] * 4
	dst = [slice(None)] * 4
	N = Z.shape[0]
	for ax in range(3):
		if s[ax] > 0:
			src[ax] = slice(0, N - s[ax]); dst[ax] = slice(s[ax], N)
		elif s[ax] < 0:
			src[ax] = slice(-s[ax], N); dst[ax] = slice(0, N + s[ax])
	out[tuple(dst)] = Z[tuple(src)]
	return out

def mmul(A, B):
	# (A @ B) mod P without int64 overflow: split A into 16-bit halves
	A = A % P; B = B % P
	hi, lo = A >> 16, A & 0xFFFF
	# each product < 2^16 * 2^31 = 2^47; chunk the inner dimension to 2^14 terms
	K = A.shape[-1]
	res = None
	for c in range(0, K, 16384):
		h = (hi[..., c:c + 16384] @ B[c:c + 16384]) % P
		l = (lo[..., c:c + 16384] @ B[c:c + 16384]) % P
		r = (h * 65536 + l) % P
		res = r if res is None else (res + r) % P
	return res

class Echelon:
	"""Incremental reduced row echelon basis mod P, with tracking of the combination of inserted rows."""
	def __init__(self, ncols, track=True):
		self.ncols = ncols
		self.B = np.zeros((0, ncols), dtype=np.int64)
		self.piv = []
		self.track = track
		self.T = np.zeros((0, 0), dtype=np.int64)  # B = T @ (inserted basis rows)
	def reduce(self, r):
		r = r % P
		if len(self.piv) == 0:
			return r, np.zeros(0, dtype=np.int64)
		c = r[self.piv]
		r2 = (r - mmul(c[None, :], self.B)[0]) % P
		return r2, c
	def insert(self, r):
		"""returns (True, None) if r is new; (False, coeffs) with r = coeffs @ basis rows otherwise"""
		r2, c = self.reduce(r)
		nz = np.nonzero(r2)[0]
		if len(nz) == 0:
			if self.track:
				return False, mmul(c[None, :], self.T)[0] if len(c) else np.zeros(0, dtype=np.int64)
			return False, None
		pc = int(nz[0])
		iv = inv(r2[pc])
		r2 = (r2 * iv) % P
		k = len(self.piv)
		if self.track:
			# new row = iv * (e_new - c @ T)
			newT = np.zeros(k + 1, dtype=np.int64)
			if k:
				newT[:k] = (-(mmul(c[None, :], self.T)[0]) * iv) % P
			newT[k] = iv
		# eliminate column pc from existing rows
		if k:
			col = self.B[:, pc].copy()
			nzr = np.nonzero(col)[0]
			if len(nzr):
				self.B[nzr] = (self.B[nzr] - (col[nzr, None] * r2[None, :]) % P) % P
				if self.track:
					Tn = np.zeros((k, k + 1), dtype=np.int64)
					Tn[:, :k] = self.T
					Tn[nzr] = (Tn[nzr] - (col[nzr, None] * newT[None, :]) % P) % P
					self.T = Tn
			elif self.track:
				Tn = np.zeros((k, k + 1), dtype=np.int64); Tn[:, :k] = self.T; self.T = Tn
		self.B = np.vstack([self.B, r2[None, :]])
		if self.track:
			self.T = np.vstack([self.T, newT[None, :]]) if k else newT[None, :]
		self.piv.append(pc)
		return True, None
	@property
	def rank(self): return len(self.piv)

# ---- trace monoid (words modulo the commutations R1-R3) ----
NAMES = ['a1', 'a2', 'a3', 'x1', 'x2', 'x3']
def commute(g, h):
	if g == h: return True
	if g < 3 and h < 3: return True
	if g >= 3 and h >= 3: return True
	return abs(g - h) == 3

def nf(w):
	"""lexicographically minimal representative of the trace of w"""
	w = list(w); out = []
	while w:
		best = None
		for pos, g in enumerate(w):
			if all(commute(g, h) for h in w[:pos]):
				if best is None or g < w[best]:
					best = pos
		out.append(w.pop(best))
	return tuple(out)

def traces(n, gens=range(6)):
	"""normal forms of length exactly n, as sorted list, built from those of length n-1"""
	cur = {()}
	for _ in range(n):
		cur = {nf(w + (g,)) for w in cur for g in gens}
	return sorted(cur)

def wname(w):
	return '.'.join(NAMES[g] for g in w) if w else '1'
