# arth_rels.py -- Arthamonov's defining relations (arXiv:2309.01011v2, Definition 1: Table 1 (8a), the three relations
# below it, the q-Casimir (8b)) and the three (5c) equalities, as noncommutative polynomials in the six letters of
# code/presentation/gl.py: 0,1,2 = a_1,a_2,a_3 = O_{A_k}; 3,4,5 = x_1,x_2,x_3 = X_k + 1/X_k = O_{B_ij}.
# His O_1..O_6 = a_1, x_3, a_2, x_1, a_3, x_2 = letters 0, 5, 1, 3, 2, 4.
# Data: arth_rels.json, written by arth_rels.m (mode "points"); do not edit it by hand. Each relation carries
# "terms" = [[word, [[n, a, b], ...]], ...]: the coefficient of the word is sum n u^a t^b, u = q^(1/4), t = t of the
# paper (Arthamonov's t is t^2); words are in the FREE algebra (the nine commutations R1-R3 are relations T(3,1) etc.).
# Coefficients are primitive integer polynomials (the relation as printed times a scalar in Q(u, t)).
# Usage:  from arth_rels import RELS, raw, trace_poly     (raw: free-algebra terms mod P; trace_poly: gl.poly form)
#         py -3.12 arth_rels.py [seed ...]   -- self-check: every relation vanishes on the operators mod P at random points
#         (output: data/presentation/arth/out_py.txt)
import json, os, sys

sys.dont_write_bytecode = True  # no __pycache__ in code/presentation
HERE = os.path.dirname(os.path.abspath(__file__))
PRES = os.path.normpath(os.path.join(HERE, '..', '..', 'code', 'presentation'))
with open(os.path.join(HERE, 'arth_rels.json'), encoding='utf-8') as f:
    RELS = json.load(f)
BYNAME = {r['name']: r for r in RELS}


def _engine():
    if PRES not in sys.path:
        sys.path.insert(0, PRES)
    import engine
    return engine


def coef(mono, u, t, P):
    # sum n u^a t^b mod P
    s = 0
    for n, a, b in mono:
        s = (s + n * pow(u, a, P) * pow(t, b, P)) % P
    return s


def raw(rel, u, t, P=None):
    # free-algebra terms [(c mod P, word tuple)], zero coefficients dropped
    P = P or _engine().P
    out = []
    for w, mono in rel['terms']:
        c = coef(mono, u, t, P)
        if c:
            out.append((c, tuple(w)))
    return out


def trace_poly(rel, C):
    # the relation as a gl.py polynomial (words modulo R1-R3); C = gl.Consts(u, t)
    if PRES not in sys.path:
        sys.path.insert(0, PRES)
    import gl
    return gl.poly(*raw(rel, C.u, C.t, gl.P))


if __name__ == '__main__':
    import time
    import numpy as np
    eng = _engine()
    if PRES not in sys.path:
        sys.path.insert(0, PRES)
    import gl
    seeds = [int(s) for s in sys.argv[1:]] or [1, 2]
    na = max((sum(1 for g in w if g < 3) for r in RELS for w, _ in r['terms']), default=0)
    t0 = time.time()
    res = {r['name']: [] for r in RELS}
    for seed in seeds:
        E = eng.Engine(na, 2, seed)  # box of radius na: words with at most na letters a_k stay inside
        cache = {(): E.one}
        def word(w):
            if w not in cache:
                cache[w] = E.rmul(word(w[:-1]), w[-1])
            return cache[w]
        for r in RELS:
            S = np.zeros_like(E.one)
            for c, w in raw(r, E.u, E.t, eng.P):
                S = (S + c * word(w)) % eng.P
            res[r['name']].append(not S.any())
    C = gl.Consts(*(lambda E: (E.u, E.t))(eng.Engine(0, 1, seeds[0])))
    print(f"{len(RELS)} relations; engine box radius {na}; seeds {seeds}; mod P = {eng.P}")
    print(f"{'name':12s} {'kind':8s} {'free':>4s} {'trace':>5s} {'t':>2s}  vanish  curves")
    for r in RELS:
        tp = trace_poly(r, C)
        tl = gl.deg(tp) if tp else 0
        print(f"{r['name']:12s} {r['kind']:8s} {r['length']:4d} {tl:5d} {'t' if r['has_t'] else '-':>2s}  "
              f"{str(all(res[r['name']])):6s}  {','.join(r['curves'])}")
    bad = [n for n, v in res.items() if not all(v)]
    print(f"not vanishing: {bad}")
    print(f"[{time.time() - t0:.0f}s]")
