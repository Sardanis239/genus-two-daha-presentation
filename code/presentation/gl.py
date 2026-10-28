# gl.py -- relations of A_{q,t} in six letters, mod p, as noncommutative polynomials in the trace algebra
# (words modulo the nine commutations R1-R3). Letters: 0,1,2 = a_1,a_2,a_3 = O_{A_1..3}; 3,4,5 = x_1,x_2,x_3,
# x_k = X_k + 1/X_k = O_{B_ij}. Intersecting pairs (a_i, x_j), i != j.
# G = R4 + R7 + S1 + S2 (gluing: tori, equal Casimirs, sphere Zhedanov relations, glued-daha.tex Thm 3.1(e)).
# R4-R8 as in glued-daha.tex, subsubsection sssec:rels (R8 in D_6-orbit form).
import random
from collections import defaultdict
from engine import P, inv, nf, Engine

A = {1: 0, 2: 1, 3: 2}; X = {1: 3, 2: 4, 3: 5}
NAMES = ['a1', 'a2', 'a3', 'x1', 'x2', 'x3']

def other(*ks): return [m for m in (1, 2, 3) if m not in ks]

# ---- noncommutative polynomials: dict trace -> coeff mod P ----
def poly(*terms):
	out = defaultdict(int)
	for c, w in terms: out[nf(w)] = (out[nf(w)] + c) % P
	return {w: c for w, c in out.items() if c}
def add(*ps):
	out = defaultdict(int)
	for p in ps:
		for w, c in p.items(): out[w] = (out[w] + c) % P
	return {w: c for w, c in out.items() if c}
def sc(c, p): return {w: c * v % P for w, v in p.items() if c * v % P}
def mul(*ps):
	out = {(): 1}
	for p in ps:
		new = defaultdict(int)
		for w1, c1 in out.items():
			for w2, c2 in p.items():
				w = nf(w1 + w2); new[w] = (new[w] + c1 * c2) % P
		out = {w: c for w, c in new.items() if c}
	return out
def L(g): return {(g,): 1}
ONE = {(): 1}
def deg(p): return max(len(w) for w in p)

class Consts:
	def __init__(self, u, t):
		self.u, self.t = u, t                         # u = q^(1/4)
		v = u * u % P; self.v = v; vi = inv(v)        # v = q^(1/2)
		self.two = (v + vi) % P                       # [2]
		self.three = (v * v + 1 + vi * vi) % P        # [3]
		self.d = (v - vi) % P; self.d2 = self.d * self.d % P
		self.tau = (vi * t + v * inv(t)) % P          # tau = theta = q^(-1/2) t + q^(1/2) t^-1
		self.thp = (v * inv(t) - vi * t) % P          # theta' = q^(1/2) t^-1 - q^(-1/2) t
		self.qq = (v * v + vi * vi) % P               # q + q^-1
		self.qmqi2 = pow(v * v - vi * vi, 2, P)       # (q - q^-1)^2
		self.c3 = (pow(v, 3, P) + pow(vi, 3, P)) % P  # q^(3/2) + q^(-3/2)
		self.K = (t + inv(t)) * (t * inv(v * v) + v * v * inv(t)) % P

def casimir(C, l, i):
	# glued-daha.tex 4.2: A = a_l, B = x_i; c = (q^(1/4) B A - q^(-1/4) A B)/d,
	# Omega = -q^(1/4) B A c + q^(1/2) B^2 + q^(-1/2) A^2 + q^(1/2) c^2; an operator in X_m, m the third index
	a, b = L(A[l]), L(X[i])
	c = sc(inv(C.d), add(sc(C.u, mul(b, a)), sc(-inv(C.u) % P, mul(a, b))))
	return add(sc(-C.u % P, mul(b, a, c)), sc(C.v, mul(b, b)), sc(inv(C.v), mul(a, a)), sc(C.v, mul(c, c)))

def R4(C):
	out = []
	for k in (1, 2, 3):
		for i in other(k):
			a, x = A[k], X[i]
			out.append(poly((1, (a, a, x)), (-C.two, (a, x, a)), (1, (x, a, a)), (C.d2, (x,))))
			out.append(poly((1, (x, x, a)), (-C.two, (x, a, x)), (1, (a, x, x)), (C.d2, (a,))))
	return out
def R7fd(C):
	# Omega_{i,ik} = Omega_{j,jk} in the normalisation of glued-daha.tex
	return [add(casimir(C, i, j), sc(P - 1, casimir(C, j, i))) for (i, j) in ((1, 2), (1, 3), (2, 3))]
def R7ch(C):
	# R7 of check.py: Omega(a,x) = [2]aaxx - [3]axax + xaxa + d^2[2](a^2 + x^2)
	def Om(a, x): return poly((C.two, (a, a, x, x)), (-C.three, (a, x, a, x)), (1, (x, a, x, a)), (C.d2 * C.two, (a, a)), (C.d2 * C.two, (x, x)))
	out = []
	for k in (1, 2, 3):
		i, j = other(k)
		out.append(add(Om(A[i], X[j]), sc(P - 1, Om(A[j], X[i]))))
	return out
def Lop(C, i, j):
	# L_{ij} = Omega_{ij} - [2], Omega_{ij} = Omega_{i,ik} (pair a_i, x_j)
	return add(casimir(C, i, j), sc(P - C.two, ONE))
def S1(C, dual=False):
	out = []
	for (i, j) in ((1, 2), (1, 3), (2, 3)):
		k = other(i, j)[0]
		Lij = Lop(C, i, j)
		Y = X if not dual else A
		xk, xi, xj = L(Y[k]), L(Y[i]), L(Y[j])
		if dual: Lij = swap_ax(Lij)
		out.append(add(mul(xk, xk, Lij), sc(P - C.qq, mul(xk, Lij, xk)), mul(Lij, xk, xk), sc(C.qmqi2, Lij),
			sc(C.d2 * C.tau, mul(xi, xj, xk)), sc(P - C.d2 * C.two % P, add(mul(xi, xi), mul(xj, xj), sc(C.thp * C.thp, ONE)))))
	return out
def S2(C, dual=False):
	out = []
	for (i, j) in ((1, 2), (1, 3), (2, 3)):
		k = other(i, j)[0]
		Lij = Lop(C, i, j)
		Y = X if not dual else A
		xk, xi, xj = L(Y[k]), L(Y[i]), L(Y[j])
		if dual: Lij = swap_ax(Lij)
		out.append(add(mul(Lij, Lij, xk), sc(P - C.qq, mul(Lij, xk, Lij)), mul(xk, Lij, Lij), sc(C.qmqi2, xk),
			sc(C.d2 * C.tau, mul(xi, xj, Lij)), sc(P - C.d2 * C.two * C.tau % P, mul(xi, xj))))
	return out
def swap_ax(p):
	# the letter swap a_m <-> x_m
	return poly(*[(c, tuple((g + 3) % 6 for g in w)) for w, c in p.items()])
def R5(C):
	out = {}
	for k in (1, 2, 3):
		i, j = other(k)
		ai, aj, ak, xi, xj, xk = A[i], A[j], A[k], X[i], X[j], X[k]
		out[f"R5a k={k}"] = poly((1, (ai, aj, xk)), (-C.two, (ai, xk, aj)), (1, (xk, ai, aj)), (-1, (xi, xj, ak)), (C.two, (xi, ak, xj)), (-1, (ak, xi, xj)))
		out[f"R5b k={k}"] = poly((1, (ai, xk, aj)), (-1, (aj, xk, ai)), (-1, (xi, ak, xj)), (1, (xj, ak, xi)))
	return out
def R6(C):
	out = {}
	for k in (1, 2, 3):
		i, j = other(k)
		ai, aj, ak, xi, xj, xk = A[i], A[j], A[k], X[i], X[j], X[k]
		out[f"R6a k={k}"] = poly((1, (aj, xk, ai, xk)), (-C.two, (xk, ai, aj, xk)), (1, (xk, ai, xk, aj)), (C.d2 * C.two, (ai, aj)), (-C.d2 * C.tau, (ak,)))
		out[f"R6b k={k}"] = poly((1, (xj, ak, xi, ak)), (-C.two, (ak, xi, xj, ak)), (1, (ak, xi, ak, xj)), (C.d2 * C.two, (xi, xj)), (-C.d2 * C.tau, (xk,)))
	return out
# D_6 of hexagon_sym.py: rho a1->x2->a3->x1->a2->x3->a1, sigma 1<->2
RHO = {0: 4, 4: 2, 2: 3, 3: 1, 1: 5, 5: 0}
SIG = {0: 1, 1: 0, 2: 2, 3: 4, 4: 3, 5: 5}
def _group():
	els = {tuple(range(6))}; fr = list(els)
	while fr:
		g = fr.pop()
		for h in (RHO, SIG):
			n = tuple(h[x] for x in g)
			if n not in els: els.add(n); fr.append(n)
	return [dict(enumerate(g)) for g in els]
D6 = _group()
def orbit(w): return sorted({nf(tuple(g[x] for x in w)) for g in D6})
def R8(C):
	a1, a2, a3, x1, x2, x3 = range(6)
	fam = [(6 * C.three, (a1, a2, a3, x1, x2, x3)), (-pow(C.two, 3, P), (a1, a2, x1, a3, x2, x3)), (3, (a1, x2, a3, x1, a2, x3)),
		(C.c3, (a1, x2, a3, x1, x3, a2)), (3 * C.three * C.d2, (a1, a1, x2, x2)), (-C.d2 * (2 * C.c3 + 3 * C.two), (a1, x2, a1, x2)),
		(6 * C.three * C.d2 * C.d2, (a1, a1))]
	return poly(*([(c, w2) for c, w in fam for w2 in orbit(w)] + [(-12 * C.d2 * C.d2 * C.K, ())]))

# ---- gradings ----
def _par(w):
	a = [0, 0, 0]; x = [0, 0, 0]
	for g in w:
		if g < 3: a[g] ^= 1
		else: x[g - 3] ^= 1
	return a, x
def _mod111(e): return tuple(e[:2]) if not e[2] else (1 - e[0], 1 - e[1])
def gam_true(w):
	# grading of A_{q,t}: index parities of the a's and of the x's, each modulo (1,1,1)
	a, x = _par(w); return _mod111(a) + _mod111(x)
def gam_G(w):
	# grading of G: additionally the total a-parity
	a, x = _par(w); return _mod111(a) + _mod111(x) + (sum(a) % 2,)
def apar_split(p):
	ev = {w: c for w, c in p.items() if sum(1 for g in w if g < 3) % 2 == 0}
	od = {w: c for w, c in p.items() if sum(1 for g in w if g < 3) % 2 == 1}
	return ev, od

def evaluate(E, p):
	import numpy as np
	S = np.zeros_like(E.one)
	for w, c in p.items(): S = (S + c * E.word(w)) % P
	return S

def pname(p, maxterms=12):
	items = sorted(p.items(), key=lambda wc: (-len(wc[0]), wc[0]))
	s = ' + '.join(f"{c}*{'.'.join(NAMES[g] for g in w) if w else '1'}" for w, c in items[:maxterms])
	return s + (' + ...' if len(items) > maxterms else '')
