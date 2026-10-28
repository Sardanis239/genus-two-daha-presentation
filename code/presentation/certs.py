# certs.py -- supports of membership certificates, found modulo the prime P at one random point (seed), for
# code/presentation/certificates.wl, which recomputes the coefficients exactly over Q(q^(1/4), t) and checks each identity.
# A certificate for a target r in (R)_{<=n}: r = sum_l c_l u_l s_l v_l modulo R1-R3, s_l a named relation, u_l, v_l traces.
# Rows u s v are taken by increasing |u| + |v|, then in the order of the relation list, then u, v; the support is the set of
# pivot rows of a dense forward elimination (so its rows are linearly independent mod P and the exact c_l are unique).
# Chain: R7_i, R5 in (R4 + R6); R8 in (R4 + R5 + R6 + R7 + S_0) (S_1, S_2 then follow by the S_3 symmetry, certificates.wl;
# their own certificates, 221 and 226 terms, take more than 600 s each to solve exactly and are not built);
# also R6b in (R4 + R7 + R5 + R6a) and R6a in (R4 + R7 + R5 + R6b), all at length 6.
# Arthamonov's relations (arth_rels.json, all except (8b) and the 39 that vanish modulo R1-R3), each at its own length,
# with the first of the sets R4, R4+R5, R4+R6, R4+R5+R6, R4+R5+R6+R7 that works.
# usage (from this folder): py -3.12 -B certs.py [seed] [chain,arth]  -> ../../data/presentation/arth/cert_supports_s<seed>.json
import os, sys, json, time
sys.dont_write_bytecode = True
from arthlib import *
from tr import echelon, levels

def build_rows(rels, n, gam, keys):
	"""rows u s v in the grading blocks keys; rels = list of (name, poly). Returns key -> (cols, index, rows),
	rows = list of ((u, relation index, v), sparse row)."""
	lev = levels(n)
	gr = {w: gam(w) for L in lev for w in L}
	cols = {k: [] for k in keys}
	for L in range(n, -1, -1):
		for w in lev[L]:
			if gr[w] in keys: cols[gr[w]].append(w)
	index = {k: {w: i for i, w in enumerate(ws)} for k, ws in cols.items()}
	prep = []
	for name, r in rels:
		gs = {gam(w) for w in r}
		assert len(gs) == 1, name
		prep.append((list(r.items()), deg(r), gs.pop()))
	rows = {k: [] for k in keys}
	seen = {k: set() for k in keys}
	for ctx in range(n + 1):
		for ri, (items, dr, g_r) in enumerate(prep):
			if ctx > n - dr: continue
			for lu in range(ctx + 1):
				for u in lev[lu]:
					g_ur = gadd(gr[u], g_r)
					for v in lev[ctx - lu]:
						k = gadd(g_ur, gr[v])
						if k not in keys: continue
						vec = defaultdict(int)
						for w, c in items:
							x = nf(u + w + v); vec[x] = (vec[x] + c) % P
						row = tuple(sorted((index[k][x], c) for x, c in vec.items() if c))
						if not row or row in seen[k]: continue
						seen[k].add(row)
						rows[k].append(((u, ri, v), row))
	return {k: (cols[k], index[k], rows[k]) for k in keys}

def solve_block(cols, index, rows, target):
	"""{row number: c} with sum c row = target, supported on pivot rows; None if target is not in the span"""
	N = len(rows)
	A = np.zeros((len(cols), N + 1), dtype=np.int64)
	for j, (_, row) in enumerate(rows):
		for i, c in row: A[i, j] = c
	for w, c in target.items(): A[index[w], N] = c % P
	piv, U = echelon(A)
	if N in piv: return None
	x = np.zeros(N, dtype=np.int64)
	for a in range(len(piv) - 1, -1, -1):
		acc = 0
		for b in range(a + 1, len(piv)):
			if x[piv[b]] and U[a, piv[b]]: acc = (acc + int(U[a, piv[b]]) * int(x[piv[b]])) % P
		x[piv[a]] = (int(U[a, N]) - acc) % P
	return {j: int(x[j]) for j in range(N) if x[j]}

def certificate(target, rels, n, gam):
	comps = components(target, gam)
	blocks = build_rows(rels, n, gam, set(comps))
	cert = []
	for k, q in comps.items():
		sol = solve_block(*blocks[k], q)
		if sol is None: return None
		cert += [(c, blocks[k][2][j][0]) for j, c in sol.items()]
	return cert

def check(target, cert, rels):
	acc = defaultdict(int)
	for c, (u, ri, v) in cert:
		for w, a in rels[ri][1].items():
			x = nf(u + w + v); acc[x] = (acc[x] + c * a) % P
	for w, a in target.items(): acc[w] = (acc[w] - a) % P
	return all(v == 0 for v in acc.values())

if __name__ == '__main__':
	seed = int(sys.argv[1]) if len(sys.argv) > 1 else 5
	parts = sys.argv[2].split(',') if len(sys.argv) > 2 else ['chain', 'arth']
	out = os.path.normpath(os.path.join(HERE, '..', '..', 'data', 'presentation', 'arth', f'cert_supports_s{seed}.json'))
	C = consts(seed)
	REL = {}
	for i, r in enumerate(R4(C)): REL[f'R4_{i}'] = r
	for k, v in R5(C).items(): REL[k.replace(' k=', '_')] = v
	for k, v in R6(C).items(): REL[k.replace(' k=', '_')] = v
	for i, r in enumerate(R7fd(C)): REL[f'R7_{i}'] = r
	for i, r in enumerate(S1(C)): REL[f'S_{i}'] = r
	REL['R8'] = R8(C)
	N4 = [f'R4_{i}' for i in range(12)]
	N5 = [f'R5{ab}_{k}' for k in (1, 2, 3) for ab in 'ab']
	N6 = [f'R6{ab}_{k}' for k in (1, 2, 3) for ab in 'ab']
	N7 = [f'R7_{i}' for i in range(3)]
	cls, zero, ps = classes(C)
	t0 = time.time()
	res = []
	def run(name, spec, target, allowed, n):
		rels = [(a, REL[a]) for a in allowed]
		cert = certificate(target, rels, n, gam_true)
		if cert is None:
			print(f"{name}: not in ({'+'.join(sorted({a.split('_')[0] for a in allowed}))})_{n}", flush=True); return False
		assert check(target, cert, rels)
		terms = [[list(u), rels[ri][0], list(v), int(c)] for c, (u, ri, v) in cert]
		res.append(dict(name=name, target=spec, n=n, allowed=allowed, terms=terms))
		print(f"{name}: n={n}, {len(terms)} terms, relations {sorted({t[1] for t in terms})}  [{time.time()-t0:.0f}s]", flush=True)
		return True
	if 'chain' in parts:
		for i in range(3): run(f'R7_{i}', ['rel', f'R7_{i}'], REL[f'R7_{i}'], N4 + N6, 7)
		for a in N5: run(a, ['rel', a], REL[a], N4 + N6, 6)
		run('R8', ['rel', 'R8'], REL['R8'], N4 + N5 + N6 + N7 + ['S_0'], 6)
		# any two of R5, R6a, R6b give the third modulo R4, R7 (the third direction is R5 in (R4 + R6) above)
		N6a, N6b = [f'R6a_{k}' for k in (1, 2, 3)], [f'R6b_{k}' for k in (1, 2, 3)]
		for a in N6b: run(f'{a} from R6a', ['rel', a], REL[a], N4 + N7 + N5 + N6a, 6)
		for a in N6a: run(f'{a} from R6b', ['rel', a], REL[a], N4 + N7 + N5 + N6b, 6)
	if 'arth' in parts:
		for rr in arth_rels.RELS:
			nm = rr['name']
			p = ps[nm]
			if not p or nm == 'C(8b)': continue
			for allowed in (N4, N4 + N5, N4 + N6, N4 + N5 + N6, N4 + N5 + N6 + N7):
				if run(f'A:{nm}', ['arth', nm], p, allowed, deg(p)): break
	with open(out, 'w', newline='\n') as f: json.dump(dict(seed=seed, u=C.u, t=C.t, P=P, certs=res), f, indent=0)
	print(f"wrote {len(res)} certificates to {out}  [{time.time()-t0:.0f}s, peak {peak_mb():.0f} MB]")
