# cas.py -- the q-Casimir (8b) of Arthamonov in the six letters, with three substitutions of O_{i,i+1,i+2}:
# 'first' / 'second' expression of (5c), and 'avg' = their mean. Imported by est9.py; run alone it checks
# (i) 'first' agrees with arth_rels.json up to scalar, (ii) all three vanish on the operators (mod p),
# (iii) how the 24 maps D_6 x {1, word reversal} act on each form.  usage: py -3.12 cas.py [seed]
import sys, time
from arthlib import *

def qbr(C, A, B):
	# [A,B]_q = (q^(1/4) A B - q^(-1/4) B A)/(q^(1/2) - q^(-1/2))
	return sc(inv(C.d), add(sc(C.u, mul(A, B)), sc(P - inv(C.u), mul(B, A))))

def fifteen(C, form):
	"""six-letter trace polynomials of the 15 generators; form in 'first', 'second', 'avg'"""
	o = {i: gl.L(LET[i]) for i in range(1, 7)}
	nx = lambda i: (i - 1) % 6 + 1
	for i in range(1, 7): o[10 * i + nx(i + 1)] = qbr(C, o[i], o[nx(i + 1)])
	fc = {123: ((12, 3), (45, 6)), 234: ((23, 4), (56, 1)), 345: ((34, 5), (61, 2))}
	for J, (f, s) in fc.items():
		a, b = qbr(C, o[f[0]], o[f[1]]), qbr(C, o[s[0]], o[s[1]])
		o[J] = {'first': a, 'second': b, 'avg': sc(inv(2), add(a, b))}[form]
	return o

def casimir8b(C, form='first', s6=1, s7=1, const_shift=0):
	u, t = C.u, C.t
	ui, ti = inv(u), inv(C.t)
	q = pow(u, 4, P); tA = t * t % P
	c1 = inv(3)
	c2 = (P - inv(6)) * pow(ui, 2, P) % P * (q * q + 2) % P
	c3 = inv(6) * pow(ui, 5, P) % P * ti % P * (2 * q + 1) % P * (q + tA) % P
	c4 = (P - inv(3)) * pow(u, 2, P) % P
	c5 = (P - inv(6)) * pow(ui, 6, P) % P * ti % P * (2 * q + 1) % P * (q + tA) % P
	c6 = s6 * inv(6) * pow(ui, 6, P) % P * ti % P * (q - 1) % P * (q + tA) % P
	c7 = (s7 * pow(ui, 6, P) * pow(ti, 3, P) % P * (tA + 1) % P * (q + tA) % P * (q * q + tA) + const_shift) % P
	o = fifteen(C, form)
	W = lambda *js: mul(*[o[j] for j in js])
	terms = [sc(c1, add(W(123, 234, 345), W(234, 345, 123), W(345, 123, 234)))]
	terms += [sc(c2, W(*w)) for w in ((1, 4, 345), (2, 5, 123), (3, 6, 234), (4, 1, 345), (5, 2, 123), (6, 3, 234))]
	terms += [sc(c3, W(*w)) for w in ((1, 6, 61), (2, 1, 12), (3, 2, 23), (4, 3, 34), (5, 4, 45), (6, 5, 56))]
	terms += [sc(c4, W(*w)) for w in ((1, 3, 5), (2, 4, 6), (3, 5, 1), (4, 6, 2), (5, 1, 3), (6, 2, 4))]
	terms += [sc(c5, W(J, J)) for J in (12, 23, 34, 45, 56, 61)]
	terms += [sc(c6, W(i, i)) for i in range(1, 7)]
	terms += [sc(c7, gl.ONE)]
	return add(*terms)

def act(g, p, rev=False):
	return poly(*[(c, tuple(reversed([g[x] for x in w])) if rev else tuple(g[x] for x in w)) for w, c in p.items()])

def ratio(p, q):
	if set(p) != set(q): return None
	w0 = next(iter(q)); c = p[w0] * inv(q[w0]) % P
	return c if all(p[w] == c * q[w] % P for w in q) else None

if __name__ == '__main__':
	from gl import D6
	seed = int(sys.argv[1]) if len(sys.argv) > 1 else 5
	C = consts(seed); t0 = time.time()
	cls, zero, ps = classes(C)
	forms = {f: casimir8b(C, f) for f in ('first', 'second', 'avg')}
	print("first form = arth_rels.json C(8b) up to scalar:", normalize(forms['first']) == normalize(ps['C(8b)']))
	E, ev = evaluator(seed, 5)
	for f, p in forms.items():
		print(f"{f:6s}: {len(p)} terms, length {deg(p)}, vanishes on operators: {not ev(p).any()}; "
			f"grading blocks (gam_true): {sorted({gam_true(w) for w in p})}")
	print("controls (must not vanish): s6=-1:", not ev(casimir8b(C, 'avg', s6=-1)).any(), "; constant+1:", not ev(casimir8b(C, 'avg', const_shift=1)).any())
	for gi, g in enumerate(D6):
		perm = ' '.join(f"O{OIX[i]}->O{OIX[g[i]]}" for i in (0, 5, 1, 3, 2, 4))
		out = []
		for rev in (False, True):
			for f in ('first', 'avg'):
				r = ratio(act(g, forms[f], rev), forms[f])
				out.append(f"{'rev' if rev else 'aut'}/{f}: {'-' if r is None else ('1' if r == 1 else ('-1' if r == P - 1 else '?'))}")
		print(f"g{gi:2d} [{perm}]  " + '  '.join(out))
	print(f"[{time.time()-t0:.0f}s]")
