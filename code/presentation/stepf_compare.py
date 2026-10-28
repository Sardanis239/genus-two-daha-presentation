# stepf_compare.py -- checks the Singular transcription stepf_rels.sing against the project's own code, modulo p = 2147483629.
# Reuses code/presentation (gl.py, cas.py, arth_rels.json, engine.py) unchanged; new code here only reads and compares.
# 1. Picks a random point (u, t) = (q^(1/4), t) modulo p, theta = q^(1/2) t^-1 + q^(-1/2) t (gl.Consts.tau), runs
#    stepf_export.sing at (Q, th) = (u, theta) and reads its terms.
# 2. Compares term by term, as trace polynomials (words modulo R1-R3, gl.poly), with: gl.R4, gl.R5, gl.R6, gl.R7ch, gl.R8,
#    gl.S1 (S_12), the rotations O_m -> O_{m+k} of est9.py (gl.D6), cas.casimir8b (first, second, avg, the two controls), and
#    arth_rels.json C(8b) up to a scalar (that file stores primitive integer multiples).
# 3. Evaluates every exported relation on the operators (engine.py at the same u, t) and the controls, which must not vanish;
#    and evaluates the theta-dependent relations at a wrong t, where they must not vanish.
# Usage (from the repository root): python3 -B code/presentation/stepf_compare.py [seed] > data/presentation/stepf/compare_s<seed>.txt
# Default seed 11. It runs stepf_export.sing in this folder itself, so it works from any folder. The export goes to the
# temporary folder of the system (or set SINGULAR to the Singular program if it is not on the PATH); nothing is written in the
# repository. Needs numpy and Singular.
import os, sys, random, subprocess, time, tempfile, shutil
HERE = os.path.dirname(os.path.abspath(__file__))
PRES = HERE  # gl.py, cas.py, arth_rels.py, engine.py are in this folder
sys.path.insert(0, PRES)
sys.dont_write_bytecode = True
from engine import P, inv, Engine
import gl
from gl import poly, add, sc, mul, Consts
import arth_rels
from arthlib import LET, normalize
from cas import casimir8b, act

seed = int(sys.argv[1]) if len(sys.argv) > 1 else 11
rnd = random.Random(seed)
u, t = rnd.randrange(2, P), rnd.randrange(2, P)
C = Consts(u, t)
out = os.path.join(tempfile.gettempdir(), f'stepf_export_s{seed}.txt')
os.makedirs(os.path.dirname(out), exist_ok=True)
t0 = time.time()
subprocess.run([os.environ.get('SINGULAR') or shutil.which('Singular') or 'Singular', '-q', 'stepf_export.sing'], cwd=HERE, check=True,
	env=dict(os.environ, QV=str(u), TV=str(C.tau), OUT=out), stdout=subprocess.DEVNULL)
S = {}
for line in open(out):
	line = line.rstrip('\n')
	if not line: continue
	lab, c, w = line.split('|')
	word = tuple(LET[int(x)] for x in w.split(',')) if w else ()
	S.setdefault(lab, []).append((int(c) % P, word))
S = {lab: poly(*terms) for lab, terms in S.items()}
print(f"seed {seed}: u = q^(1/4) = {u}, t = {t}, theta = {C.tau} mod {P}; {len(S)} exported relations "
	f"[{time.time()-t0:.1f}s]")

bad = []
def check(name, mine, ref, scalar=False):
	ok = (normalize(mine) == normalize(ref)) if scalar else (mine == ref)
	if not ok: bad.append(name)
	return ok

# R1-R3 are commutations: zero in the trace algebra
check('R1-R3 vanish modulo R1-R3', {}, add(*[S[f'R123_{k}'] for k in range(1, 10)]))
# R4: the same twelve elements
r4 = gl.R4(C)
check('R4 (as a set)', sorted(map(normalize, [S[f'R4_{k}'] for k in range(1, 13)])), sorted(map(normalize, r4)))
check('R4 (exact coefficients)', sorted(tuple(sorted(S[f'R4_{k}'].items())) for k in range(1, 13)), sorted(tuple(sorted(p.items())) for p in r4))
r5, r6, r7 = gl.R5(C), gl.R6(C), gl.R7ch(C)
for k in (1, 2, 3):
	check(f'R5a_{k}', S[f'R5a_{k}_rot0'], r5[f'R5a k={k}']); check(f'R5b_{k}', S[f'R5b_{k}_rot0'], r5[f'R5b k={k}'])
	check(f'R6a_{k}', S[f'R6a_{k}_rot0'], r6[f'R6a k={k}']); check(f'R6b_{k}', S[f'R6b_{k}_rot0'], r6[f'R6b k={k}'])
	check(f'R7_{k} (Om form)', S[f'R7_{k}_rot0'], r7[k - 1])
r8 = gl.R8(C)
check('R8', S['R8_rot0'], r8)
check('S_12', S['S12'], gl.S1(C)[0])
# rotations: O_m -> O_{m+k} is the gl letter map LET[m] -> LET[m+k]
rho = {LET[m]: LET[m % 6 + 1] for m in range(1, 7)}
def rho_k(k):
	g = {x: x for x in range(6)}
	for _ in range(k): g = {x: rho[g[x]] for x in range(6)}
	return g
for lab in [l for l in S if '_rot' in l and not l.endswith('_rot0')]:
	base, k = lab.rsplit('_rot', 1)
	check(f'{lab} = rotation of {base}', S[lab], act(rho_k(int(k)), S[base + '_rot0']))
# (8b)
for f in ('first', 'second', 'avg'): check(f'(8b) {f}', S[f'C8b_{f}'], casimir8b(C, f))
check('(8b) s6 = -1 control', S['C8b_first_s6minus'], casimir8b(C, 'first', s6=-1))
check('(8b) + 1 control', S['C8b_first_plus1'], casimir8b(C, 'first', const_shift=1))
check('(8b) first = arth_rels.json C(8b) up to scalar', S['C8b_first'], arth_rels.trace_poly(arth_rels.BYNAME['C(8b)'], C), scalar=True)
print('term-by-term comparison:', 'all equal' if not bad else f'DIFFERENT: {bad}')
print('  control, must be False: the perturbed R6a_1 export equals gl.R6a k=1:', S['R6a_1_perturbed (theta -> theta - 1)'] == r6['R6a k=1'],
	'| (8b) with s6 = -1 equals (8b):', S['C8b_first_s6minus'] == casimir8b(C, 'first'))
print(f"  sizes as trace polynomials: R8 {len(r8)} terms, S_12 {len(S['S12'])}, (8b) first {len(S['C8b_first'])}, "
	f"(8b) avg {len(S['C8b_avg'])}")

# operators
na = max(sum(1 for g in w if g < 3) for p in S.values() for w in p)
def evaluator(tt):
	E = Engine(na, 2, seed, v=u * u % P, t=tt); E.u = u
	cache = {(): E.one}
	def word(w):
		if w not in cache: cache[w] = E.rmul(word(w[:-1]), w[-1])
		return cache[w]
	def ev(p):
		import numpy as np
		Z = np.zeros_like(E.one)
		for w, c in p.items(): Z = (Z + c * word(w)) % P
		return Z
	return ev
ev = evaluator(t)
controls = {'C8b_first_s6minus', 'C8b_first_plus1', 'R6a_1_perturbed (theta -> theta - 1)'}
vanish = {lab: not ev(p).any() for lab, p in S.items()}
rel_ok = all(vanish[l] for l in S if l not in controls)
print(f"operators (engine box {na}, two base points): all {len(S) - len(controls)} relations vanish: {rel_ok}; "
	f"failures: {[l for l in S if l not in controls and not vanish[l]]}")
print('  controls, must be False (do not vanish):', {l: vanish[l] for l in sorted(controls)})
ev2 = evaluator((t + 1) % P)
wt = {l: not ev2(S[l]).any() for l in ('R6a_1_rot0', 'R6b_2_rot0', 'R8_rot0', 'S12', 'C8b_first', 'R4_1', 'R5a_1_rot0')}
print('  at a wrong t (t+1), coefficients kept: vanish =', wt, '(theta-dependent ones must be False, R4 and R5 True)')
print(f"[{time.time()-t0:.0f}s]")
