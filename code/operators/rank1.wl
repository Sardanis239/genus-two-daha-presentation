(* rank1.wl -- genus one: checks for Section 1 (sec:g1) of notes/glued-daha.tex, and for the Section 1 formulas
	that Sections 2-3 use at their parameters (blocks (9), (10)).
	Self-contained: does not load GenusTwoOperators.wl. Operators are applied to test Laurent polynomials,
	except in block (4b), which computes in the algebra of difference operators itself.
	Why finitely many test functions suffice: an operator sum_{j in J} (c_j delta^j + d_j delta^j s) with rational c_j, d_j sends X^n to
	sum_j c_j (q^(j/2) X)^n + d_j (q^(-j/2)/X)^n, 2|J| distinct exponentials in n; so it is zero once it kills X^n for 2|J| consecutive n
	(Vandermonde). On symmetric functions (s acts trivially) the same holds with X^n + X^-n. Every operator identity below is tested on at
	least 2|J| consecutive test functions for the shifts J that occur (at most 3 distinct shifts in (1)-(4), (7); at most 5 in (6), (8)).
	For an operator without s the values on X^n + X^-n involve the 2|J| distinct exponentials (q^(j/2) X)^n, (q^(-j/2)/X)^n, with the
	coefficient c_j at both; so agreement on X^n + X^-n for 2|J| consecutive n gives equality as operators on all functions.
	Notation of the paper arXiv:2608.13278: p = q^(1/4), delta : X -> q^(1/2) X, t is the paper's t (t_AS = t^2),
	eps = q^(1/2) - q^(-1/2), br = [2] = q^(1/2) + q^(-1/2).
	Blocks and the statements they support:
	(1) ssec:a1. T = t s + (t - 1/t)(1 - X^2)^-1 (1 - s), pi f(X) = f(q^(1/2)/X), Y = T pi on K[X^(+-1)]:
		(T - t)(T + 1/t) = 0, pi^2 = 1, T X T = 1/X, pi X pi = q^(1/2)/X; consequences T^-1 Y T^-1 = Y^-1, (Y X T^-1)^2 = q^(1/2);
		the idempotent e = (T + 1/t)/(t + 1/t) projects onto symmetric polynomials.
	(2) ssec:a1. Y + Y^-1 commutes with T; on symmetric f, (Y + Y^-1) f = OA f; P_n = P_n(X;q,t^2) is monic, symmetric,
		OA P_n = (t q^(n/2) + t^-1 q^(-n/2)) P_n, Pieri rule; P_n at t = q^(1/2).
	(3) ssec:a1. Genus two: the paper's O_{A_3} (eq:Cab) on functions of X_1 alone (X_2 alone) is OA in X_1 (X_2), on functions of
		X_3 alone it is t + 1/t; AS (1) with t_AS = t^2 is t * OA.
	(4) ssec:torus, A_1 representation: the two cubic relations, the three q-commutation relations, Omega is the scalar omega(q,t);
		the operators q^(-1/4) sum_a cf_a X^-a delta^a, q^(1/4) sum_a cf_a X^a delta^a, q^(-1/2) sum_a cf_a X^(-2a) delta^a (written by hand)
		equal c, (q^(1/4) OA OB - q^(-1/4) OB OA)/eps, q^(-1/4) OB c - q^(-1/2) OA.
	(4b) ssec:torus, the Dehn twist computed: b(X) = X, b(delta) = q^(1/4) X delta in K(X)[delta^(+-1)], b(delta^-1) as the inverse of
		b(delta), b^-1 from b^-1(delta) = q^(-1/4) X^-1 delta; exact identities b(OB) = OB, b(OA), b^-1(OA) = c, b(c) = OA, b^-1(c)
		(Proposition 1.8(c)).
	(5) ssec:torus, the abstract algebra <A, B, C> with the three q-commutation relations, by rewriting (order B < A < C):
		the only overlap CAB resolves (diamond lemma), the cubic relations hold, Omega is central, and the cyclic map
		sigma : B -> A -> C -> B and b^(+-1) preserve the relations and Omega and b, b^-1 are mutually inverse.
	(6) ssec:cc1. Noumi-Stokman: T_1, T_0 (NS 2.19), V_1^v = X^-1 T_1^-1, V_0^v = q^-1/2 T_0^-1 X (NS Thm 2.22): quadratic relations,
		compatibility; Y + Y^-1 commutes with T_0, T_1; (Y + Y^-1)_sym = L (eq:L, NS Prop 5.8); abcd = q kappa^2;
		P^+_n (NS Thm 5.9) monic symmetric Laurent polynomials with L P^+_n = (kappa q^n + kappa^-1 q^-n) P^+_n; the idempotent
		e = (T_1 + 1/k_1)/(k_1 + 1/k_1): e^2 = e, image symmetric, e (Y + Y^-1) e = L e, e (X + X^-1) e = (X + X^-1) e.
	(7) ssec:cc1, specialisations: (a) q -> q^(1/2), k_0 = u_0 = u_1 = 1, k_1 = t gives T_1 = T, T_0 = pi, L = OA, P^+_n = P_n;
		(b) same base q, (a,b,c,d) = (t,-t,q^(1/2) t,-q^(1/2) t): L = OA^2 - 2, P^+_n = P_n.
	(8) lem:zhed, lem:basis: over a base ring with e_1, e_2, e_3, kappa free: L preserves symmetric Laurent polynomials, leading
		coefficients, the two Zhedanov relations; L written through e_1, e_2, e_3 agrees with (6).
	(9) sec:g2 at the datum of ssec:casimir ({a,b,c,d} = {t X_1^(+-1) X_2^(+-1)}, kappa = q^(-1/2) t^2, variable X = X_3): e_1..e_4;
		Lemma 1.14 there gives the theta form of Theorem 3.1(e), which equals the coefficients fitted by aw.wl block (5) (copied from
		data/operators/aw_out.txt); Corollary 3.5: P^+_n at these parameters, n <= 3.
	(10) sec:glued, path of AKS, and rem:nonsph: the parameters k_0, k_1, u_0, u_1 of the copy at i (base q^2), the sign of
		u_0 - 1/u_0, and e_1..e_4 of the path paragraph.
	Run from the repository root: wolframscript -file code/operators/rank1.wl > data/operators/rank1_out.txt ; seconds. *)
SetOptions[$Output, FormatType -> InputForm, PageWidth -> Infinity];
TimeConstrained[MemoryConstrained[Module[{},
q = p^4; ep = p^2 - p^-2; br = p^2 + p^-2;
z[e_] := Together[e] === 0;
allz[l_List] := And @@ (z /@ l);
sx[f_] := f /. X -> 1/X;
dl[f_, a_] := f /. X -> p^(2 a) X;
poch[x_, b_, n_] := Product[1 - x b^i, {i, 0, n - 1}];
tf = Table[X^n, {n, -4, 4}];
sym = Table[X^n + X^-n, {n, 0, 6}];
(* ---------- the A_1 operators ---------- *)
Tt[f_] := Together[t sx[f] + (t - 1/t) (f - sx[f])/(1 - X^2)];
Tti[f_] := Together[Tt[f] - (t - 1/t) f];
pi[f_] := Together[f /. X -> p^2/X];
mX[f_] := Together[X f];
mXi[f_] := Together[f/X];
Yo[f_] := Tt[pi[f]];
Yi[f_] := pi[Tti[f]];
eO[f_] := Together[(Tt[f] + f/t)/(t + 1/t)];
cf[a_] := (t X^a - X^-a/t)/(X^a - X^-a);
OA[f_] := Together[Sum[cf[a] dl[f, a], {a, {-1, 1}}]];
OB[f_] := Together[(X + 1/X) f];
Pn[n_] := Expand[poch[q, q, n]/poch[t^2, q, n] Sum[poch[t^2, q, k] poch[t^2, q, n - k]/(poch[q, q, k] poch[q, q, n - k]) X^(n - 2 k), {k, 0, n}]];
gam[n_] := (1 - q^n) (1 - q^(n - 1) t^4)/((1 - q^n t^2) (1 - q^(n - 1) t^2));
(* ---------- (1) ---------- *)
Print["(1) (T - t)(T + 1/t) = 0: ", allz[Tt[Tt[#]] - (t - 1/t) Tt[#] - # & /@ tf],
	"; pi^2 = 1: ", allz[pi[pi[#]] - # & /@ tf],
	"; T X T = X^-1: ", allz[Tt[mX[Tt[#]]] - mXi[#] & /@ tf],
	"; pi X pi = q^(1/2) X^-1: ", allz[pi[mX[pi[#]]] - p^2 mXi[#] & /@ tf]];
Print["(1) T = t + t^-1 (1 - t^2 X^2)/(1 - X^2) (s - 1): ", allz[Tt[#] - (t # + (1 - t^2 X^2)/(t (1 - X^2)) (sx[#] - #)) & /@ tf],
	"; Y^-1 = pi T^-1 is inverse to Y: ", allz[Yo[Yi[#]] - # & /@ tf],
	"; T^-1 Y T^-1 = Y^-1: ", allz[Tti[Yo[Tti[#]]] - Yi[#] & /@ tf],
	"; (Y X T^-1)^2 = q^(1/2): ", Module[{g}, g[f_] := Yo[mX[Tti[f]]]; allz[g[g[#]] - p^2 # & /@ tf]]];
Print["(1) e^2 = e: ", allz[eO[eO[#]] - eO[#] & /@ tf], "; T e = t e: ", allz[Tt[eO[#]] - t eO[#] & /@ tf],
	"; e f = f for symmetric f: ", allz[eO[#] - # & /@ sym], "; e X^n symmetric: ", allz[eO[#] - sx[eO[#]] & /@ tf]];
(* ---------- (2) ---------- *)
Print["(2) [Y + Y^-1, T] = 0: ", allz[Yo[Tt[#]] + Yi[Tt[#]] - Tt[Yo[#]] - Tt[Yi[#]] & /@ tf],
	"; (Y + Y^-1) f = OA f for f = X^n + X^-n, n = 0..6: ", allz[Yo[#] + Yi[#] - OA[#] & /@ sym]];
Print["(2) P_n symmetric and monic, n = 0..7: ", And @@ Table[z[Pn[n] - sx[Pn[n]]] && z[Coefficient[Pn[n], X, n] - 1], {n, 0, 7}],
	"; OA P_n = (t q^(n/2) + t^-1 q^(-n/2)) P_n, n = 0..7: ", allz[Table[OA[Pn[n]] - (t p^(2 n) + p^(-2 n)/t) Pn[n], {n, 0, 7}]]];
Print["(2) Pieri (X + X^-1) P_n = P_(n+1) + gam_n P_(n-1), n = 1..7: ", allz[Table[OB[Pn[n]] - Pn[n + 1] - gam[n] Pn[n - 1], {n, 1, 7}]],
	"; (X + X^-1) P_0 = P_1: ", z[OB[Pn[0]] - Pn[1]],
	"; P_1 - X - 1/X = ", Together[Pn[1] - X - 1/X], "; P_2 - X^2 - X^-2 = ", Factor[Pn[2] - X^2 - X^-2]];
Print["(2) at t = q^(1/2): P_n = sum_k X^(n-2k), n = 0..6: ", allz[Table[(Pn[n] /. t -> p^2) - Sum[X^(n - 2 k), {k, 0, n}], {n, 0, 6}]]];
(* ---------- (3) genus two, paper eq:Cab with k = 3, (i, j) = (1, 2) ---------- *)
Module[{Cab, OA3, g1, g2, g3, ASop},
	Cab[a_, b_] := a b (1 - t X3 X1^a X2^b) (1 - t X1^a X2^b/X3)/(t X1^a X2^b (X1 - 1/X1) (X2 - 1/X2));
	OA3[f_] := Together[Sum[Cab[a, b] (f /. {X1 -> p^(2 a) X1, X2 -> p^(2 b) X2}), {a, {-1, 1}}, {b, {-1, 1}}]];
	g1 = allz[Table[OA3[X1^n + X1^-n] - (OA[X^n + X^-n] /. X -> X1), {n, 0, 5}]];
	g2 = allz[Table[OA3[X2^n + X2^-n] - (OA[X^n + X^-n] /. X -> X2), {n, 0, 5}]];
	g3 = allz[Table[OA3[X3^n + X3^-n] - (t + 1/t) (X3^n + X3^-n), {n, 0, 5}]];
	Print["(3) paper O_{A_3} on functions of X_1 alone = OA(X_1): ", g1, "; of X_2 alone = OA(X_2): ", g2,
		"; of X_3 alone = t + 1/t: ", g3];
	ASop[f_] := Together[(1/X - t^2 X)/(1/X - X) dl[f, 1] + (X - t^2/X)/(X - 1/X) dl[f, -1]];
	Print["(3) AS (1) with t_AS = t^2 equals t OA: ", allz[ASop[#] - t OA[#] & /@ sym]];
];
(* ---------- (4) the one-holed torus in the A_1 representation ---------- *)
Module[{cO, Om, om, cDT, bA, bm2A},
	cO[f_] := Together[(p OB[OA[f]] - OA[OB[f]]/p)/ep];
	Om[f_] := Together[-p OB[OA[cO[f]]] + p^2 OB[OB[f]] + OA[OA[f]]/p^2 + p^2 cO[cO[f]]];
	Print["(4) cubic eps^2 B = -A^2 B + [2] A B A - B A^2: ", allz[ep^2 OB[#] + OA[OA[OB[#]]] - br OA[OB[OA[#]]] + OB[OA[OA[#]]] & /@ sym],
		"; eps^2 A = -B^2 A + [2] B A B - A B^2: ", allz[ep^2 OA[#] + OB[OB[OA[#]]] - br OB[OA[OB[#]]] + OA[OB[OB[#]]] & /@ sym]];
	Print["(4) q^(1/4) A c - q^(-1/4) c A = eps B: ", allz[p OA[cO[#]] - cO[OA[#]]/p - ep OB[#] & /@ sym],
		"; q^(1/4) c B - q^(-1/4) B c = eps A: ", allz[p cO[OB[#]] - OB[cO[#]]/p - ep OA[#] & /@ sym]];
	om = Factor[Om[1]];
	Print["(4) Omega on 1 = ", om, "; free of X: ", FreeQ[om, X], "; Omega f = omega f for f = X^n + X^-n, n = 0..6: ", allz[Om[#] - om # & /@ sym],
		"; omega - (q^(1/2) t^-2 + q^(-1/2) t^2 + [2]) = ", Factor[om - (p^2/t^2 + t^2/p^2 + br)],
		"; omega - 2 [2] = ", Factor[om - 2 br], "; omega invariant under t -> q^(1/2)/t: ", z[om - (om /. t -> p^2/t)]];
	cDT[f_] := Together[Sum[cf[a] X^-a dl[f, a], {a, {-1, 1}}]/p];
	bA[f_] := Together[p Sum[cf[a] X^a dl[f, a], {a, {-1, 1}}]];
	bm2A[f_] := Together[Sum[cf[a] X^(-2 a) dl[f, a], {a, {-1, 1}}]/p^2];
	Print["(4) c = b^-1(OA) = q^(-1/4) sum_a cf_a X^-a delta^a: ", allz[cO[#] - cDT[#] & /@ sym],
		"; b(OA) = q^(1/4) sum_a cf_a X^a delta^a = (q^(1/4) A B - q^(-1/4) B A)/eps: ", allz[bA[#] - (p OA[OB[#]] - OB[OA[#]]/p)/ep & /@ sym],
		"; b^-2(OA) = q^(-1/2) sum_a cf_a X^(-2a) delta^a = q^(-1/4) B c - q^(-1/2) A: ", allz[bm2A[#] - (OB[cO[#]]/p - OA[#]/p^2) & /@ sym]];
];
(* ---------- (4b) the Dehn twist b in K(X)[delta^(+-1)], exactly: an operator is an association j -> coefficient of delta^j,
	(g delta^a)(h delta^b) = g h(q^(a/2) X) delta^(a+b); b(X) = X, b(delta) = q^(1/4) X delta ---------- *)
Module[{oclean, oadd, osc, omul, oeq, opow, one, mX1, dO, dOi, bd, bdi, bid, bidi, bmap, bimap, OAo, OBo, co},
	oclean[x_] := Select[Together /@ x, # =!= 0 &];
	oadd[] := <||>;
	oadd[xs__] := oclean[Merge[{xs}, Total]];
	osc[c_, x_] := oclean[c # & /@ x];
	omul[x_, y_] := oclean[Merge[Flatten@KeyValueMap[Function[{a, g}, KeyValueMap[Function[{b, h}, <|a + b -> g (h /. X -> p^(2 a) X)|>], y]], x], Total]];
	oeq[x_, y_] := oadd[x, osc[-1, y]] === <||>;
	one = <|0 -> 1|>; mX1 = <|0 -> X|>; dO = <|1 -> 1|>; dOi = <|-1 -> 1|>;
	opow[x_, n_] := Nest[omul[x, #] &, one, n];
	(* b(delta), and its inverse, which is b(delta^-1); b^-1(delta) and its inverse *)
	bd = <|1 -> p X|>; bdi = <|-1 -> p/X|>;
	bid = <|1 -> 1/(p X)|>; bidi = <|-1 -> X/p|>;
	bmap[x_] := oadd @@ KeyValueMap[Function[{j, g}, omul[<|0 -> g|>, If[j >= 0, opow[bd, j], opow[bdi, -j]]]], x];
	bimap[x_] := oadd @@ KeyValueMap[Function[{j, g}, omul[<|0 -> g|>, If[j >= 0, opow[bid, j], opow[bidi, -j]]]], x];
	Print["(4b) q^(1/4) X^-1 delta^-1 is the inverse of b(delta) = q^(1/4) X delta: ", oeq[omul[bd, bdi], one] && oeq[omul[bdi, bd], one],
		"; b respects delta X = q^(1/2) X delta: ", oeq[omul[bd, mX1], osc[p^2, omul[mX1, bd]]],
		"; q^(-1/4) X delta^-1 is the inverse of q^(-1/4) X^-1 delta: ", oeq[omul[bid, bidi], one] && oeq[omul[bidi, bid], one],
		"; b^-1 b = b b^-1 = id on delta, delta^-1: ", And @@ (oeq[bimap[bmap[#]], #] && oeq[bmap[bimap[#]], #] & /@ {dO, dOi})];
	OAo = <|1 -> cf[1], -1 -> cf[-1]|>; OBo = <|0 -> X + 1/X|>;
	co = osc[1/ep, oadd[osc[p, omul[OBo, OAo]], osc[-1/p, omul[OAo, OBo]]]];
	Print["(4b) b(OB) = OB: ", oeq[bmap[OBo], OBo],
		"; b(OA) = q^(1/4) sum_a cf_a X^a delta^a: ", oeq[bmap[OAo], <|1 -> p X cf[1], -1 -> p cf[-1]/X|>],
		" = (q^(1/4) A B - q^(-1/4) B A)/eps: ", oeq[bmap[OAo], osc[1/ep, oadd[osc[p, omul[OAo, OBo]], osc[-1/p, omul[OBo, OAo]]]]],
		"; b^-1(OA) = c: ", oeq[bimap[OAo], co], "; c = q^(-1/4) sum_a cf_a X^-a delta^a: ", oeq[co, <|1 -> cf[1]/(p X), -1 -> X cf[-1]/p|>],
		"; b(c) = OA: ", oeq[bmap[co], OAo],
		"; b^-1(c) = q^(-1/2) sum_a cf_a X^(-2a) delta^a: ", oeq[bimap[co], <|1 -> cf[1]/(p^2 X^2), -1 -> X^2 cf[-1]/p^2|>],
		" = q^(-1/4) B c - q^(-1/2) A: ", oeq[bimap[co], oadd[osc[1/p, omul[OBo, co]], osc[-p^-2, OAo]]]];
];
(* ---------- (5) the abstract torus algebra: letters 1 = B, 2 = A, 3 = C, normal words B^i A^j C^k ---------- *)
Module[{rule, clean, add, sc, mul, nfw, nf, el, applyAt, rel, Om, sig, bi, bb, subst, cub1, cub2, ov1, ov2, mk},
	rule[{2, 1}] = {{{1, 2}, p^2}, {{3}, -p ep}};
	rule[{3, 2}] = {{{2, 3}, p^2}, {{1}, -p ep}};
	rule[{3, 1}] = {{{1, 3}, p^-2}, {{2}, ep/p}};
	clean[as_] := Select[Together /@ as, # =!= 0 &];
	add[] := <||>;
	add[xs__] := clean[Merge[{xs}, Total]];
	sc[c_, x_] := clean[c # & /@ x];
	mul[x_, y_] := clean[Merge[Flatten@KeyValueMap[Function[{w1, c1}, KeyValueMap[Function[{w2, c2}, <|Join[w1, w2] -> c1 c2|>], y]], x], Total]];
	applyAt[w_, i_] := add @@ (<|Join[w[[;; i - 1]], #[[1]], w[[i + 2 ;;]]] -> #[[2]]|> & /@ rule[w[[i ;; i + 1]]]);
	nfw[w_] := nfw[w] = Module[{i = SelectFirst[Range[Length[w] - 1], w[[#]] > w[[# + 1]] &]},
		If[MissingQ[i], <|w -> 1|>, nf[applyAt[w, i]]]];
	nf[x_] := add @@ KeyValueMap[Function[{w, c}, sc[c, nfw[w]]], x];
	mk[w_] := <|w -> 1|>;
	el = {mk[{1}], mk[{2}], mk[{3}]};
	subst[x_, img_] := add @@ KeyValueMap[Function[{w, c}, sc[c, Fold[mul, mk[{}], img[[w]]]]], x];
	(* diamond lemma: the overlap C A B *)
	ov1 = nf[mul[applyAt[{3, 2}, 1], mk[{1}]]];
	ov2 = nf[mul[mk[{3}], applyAt[{2, 1}, 1]]];
	Print["(5) overlap C A B resolves: ", add[ov1, sc[-1, ov2]] === <||>];
	rel = {add[sc[p, mk[{1, 2}]], sc[-1/p, mk[{2, 1}]], sc[-ep, mk[{3}]]],
		add[sc[p, mk[{2, 3}]], sc[-1/p, mk[{3, 2}]], sc[-ep, mk[{1}]]],
		add[sc[p, mk[{3, 1}]], sc[-1/p, mk[{1, 3}]], sc[-ep, mk[{2}]]]};
	Print["(5) the three relations reduce to 0: ", nf /@ rel === {<||>, <||>, <||>}];
	cub1 = add[sc[ep^2, mk[{1}]], mk[{2, 2, 1}], sc[-br, mk[{2, 1, 2}]], mk[{1, 2, 2}]];
	cub2 = add[sc[ep^2, mk[{2}]], mk[{1, 1, 2}], sc[-br, mk[{1, 2, 1}]], mk[{2, 1, 1}]];
	Print["(5) cubic relations hold: ", {nf[cub1], nf[cub2]} === {<||>, <||>}];
	Om = add[sc[-p, mk[{1, 2, 3}]], sc[p^2, mk[{1, 1}]], sc[p^-2, mk[{2, 2}]], sc[p^2, mk[{3, 3}]]];
	Print["(5) Omega central: ", Table[nf[add[mul[Om, g], sc[-1, mul[g, Om]]]] === <||>, {g, el}]];
	sig = {mk[{2}], mk[{3}], mk[{1}]};
	bi = {mk[{1}], mk[{3}], add[sc[1/p, mk[{1, 3}]], sc[-p^-2, mk[{2}]]]};
	bb = {mk[{1}], sc[1/ep, add[sc[p, mk[{2, 1}]], sc[-1/p, mk[{1, 2}]]]], mk[{2}]};
	Print["(5) sigma, b^-1, b preserve the relations: ", Table[nf[subst[r, img]] === <||>, {img, {sig, bi, bb}}, {r, rel}]];
	Print["(5) sigma, b^-1, b fix Omega: ", Table[nf[add[subst[Om, img], sc[-1, Om]]] === <||>, {img, {sig, bi, bb}}]];
	Print["(5) b b^-1 = id and b^-1 b = id on B, A, C: ",
		Table[nf[add[subst[bi[[k]], bb], sc[-1, el[[k]]]]] === <||> && nf[add[subst[bb[[k]], bi], sc[-1, el[[k]]]]] === <||>, {k, 3}]];
	Print["(5) normal form of Omega: ", nf[Om]];
];
(* ---------- (6) Noumi-Stokman, base Q = P^2 (P = q^(1/2) in the note), symbolic k0, k1, u0, u1 ---------- *)
Q = P^2; aa = k1 u1; bb = -k1/u1; cc = P k0 u0; dd = -P k0/u0; kap = k0 k1;
T1[f_] := Together[k1 f + (1 - aa X) (1 - bb X)/(k1 (1 - X^2)) (sx[f] - f)];
T0[f_] := Together[k0 f + (1 - cc/X) (1 - dd/X)/(k0 (1 - Q/X^2)) ((f /. X -> Q/X) - f)];
T1i[f_] := Together[T1[f] + (1/k1 - k1) f];
T0i[f_] := Together[T0[f] + (1/k0 - k0) f];
V1v[f_] := Together[T1i[f]/X];
V0v[f_] := Together[T0i[X f]/P];
Yn[f_] := T1[T0[f]];
Yni[f_] := T0i[T1i[f]];
Aw[y_] := (1 - aa y) (1 - bb y) (1 - cc y) (1 - dd y)/(kap (1 - y^2) (1 - Q y^2));
Lop[f_] := Together[Aw[X] ((f /. X -> Q X) - f) + Aw[1/X] ((f /. X -> X/Q) - f) + (kap + 1/kap) f];
Pplus[n_, {a_, b_, c_, d_}, bs_] := Together[poch[a b, bs, n] poch[a c, bs, n] poch[a d, bs, n]/(a^n poch[a b c d bs^(n - 1), bs, n]) *
	Sum[poch[bs^-n, bs, j] poch[a b c d bs^(n - 1), bs, j] poch[a X, bs, j] poch[a/X, bs, j]/
		(poch[a b, bs, j] poch[a c, bs, j] poch[a d, bs, j] poch[bs, bs, j]) bs^j, {j, 0, n}]];
tfn = Table[X^n, {n, -5, 5}];
symn = Table[X^n + X^-n, {n, 0, 6}];
Print["(6) (T_1 - k_1)(T_1 + 1/k_1) = 0: ", allz[T1[T1[#]] - (k1 - 1/k1) T1[#] - # & /@ tfn],
	"; (T_0 - k_0)(T_0 + 1/k_0) = 0: ", allz[T0[T0[#]] - (k0 - 1/k0) T0[#] - # & /@ tfn]];
Print["(6) (V_1^v - u_1)(V_1^v + 1/u_1) = 0: ", allz[V1v[V1v[#]] - (u1 - 1/u1) V1v[#] - # & /@ tfn],
	"; (V_0^v - u_0)(V_0^v + 1/u_0) = 0: ", allz[V0v[V0v[#]] - (u0 - 1/u0) V0v[#] - # & /@ tfn],
	"; V_1^v V_1 V_0 V_0^v = q^(-1/2): ", allz[V1v[T1[T0[V0v[#]]]] - #/P & /@ tfn]];
Print["(6) [Y + Y^-1, T_1] = 0: ", allz[Yn[T1[#]] + Yni[T1[#]] - T1[Yn[#]] - T1[Yni[#]] & /@ tfn],
	"; [Y + Y^-1, T_0] = 0: ", allz[Yn[T0[#]] + Yni[T0[#]] - T0[Yn[#]] - T0[Yni[#]] & /@ tfn],
	"; (Y + Y^-1) f = L f, f = X^n + X^-n, n = 0..6: ", allz[Yn[#] + Yni[#] - Lop[#] & /@ symn],
	"; abcd = q kappa^2: ", z[aa bb cc dd - Q kap^2]];
eF[f_] := Together[(T1[f] + f/k1)/(k1 + 1/k1)];
Print["(6) e = (T_1 + 1/k_1)/(k_1 + 1/k_1): e^2 = e: ", allz[eF[eF[#]] - eF[#] & /@ tfn], "; T_1 e = k_1 e: ", allz[T1[eF[#]] - k1 eF[#] & /@ tfn],
	"; e f = f for symmetric f: ", allz[eF[#] - # & /@ symn], "; e X^n symmetric: ", allz[eF[#] - sx[eF[#]] & /@ tfn],
	"; e (Y + Y^-1) e = L e: ", allz[eF[Yn[eF[#]] + Yni[eF[#]]] - Lop[eF[#]] & /@ tfn],
	"; e (X + X^-1) e = (X + X^-1) e: ", allz[eF[Together[(X + 1/X) eF[#]]] - (X + 1/X) eF[#] & /@ tfn]];
Print["(6) P^+_n Laurent, symmetric, monic, L-eigenvalue kappa q^n + 1/(kappa q^n), n = 0..3 (symbolic): ",
	Table[Module[{f = Pplus[n, {aa, bb, cc, dd}, Q]},
		{PolynomialQ[Together[f X^n], X], z[f - sx[f]], z[Coefficient[Expand[Together[f X^n]], X, 2 n] - 1], z[Lop[f] - (kap Q^n + 1/(kap Q^n)) f]}], {n, 0, 3}]];
Module[{num = {P -> 3/2, k0 -> 5/7, k1 -> 2/11, u0 -> 13/3, u1 -> 7/5}},
	Print["(6) same for n = 4, 5 at numeric parameters: ", Table[Module[{f = Pplus[n, {aa, bb, cc, dd} /. num, Q /. num]},
		{PolynomialQ[Together[f X^n], X], z[f - sx[f]], z[Coefficient[Expand[Together[f X^n]], X, 2 n] - 1],
			z[(Lop[f] /. num) - ((kap Q^n + 1/(kap Q^n)) /. num) f]}], {n, 4, 5}]];
	Print["(6) leading coefficient of p_n = (abcd q^(n-1); q)_n P^+_n is (abcd q^(n-1); q)_n: p_n defined by the 4phi3 with prefactor a^-n (ab,ac,ad;q)_n, n = 1..4: ",
		Table[Module[{a = aa /. num, b = bb /. num, c = cc /. num, d = dd /. num, bs = Q /. num, f},
			f = Pplus[n, {a, b, c, d}, bs] poch[a b c d bs^(n - 1), bs, n];
			z[Coefficient[Expand[Together[f X^n]], X, 2 n] - poch[a b c d bs^(n - 1), bs, n]]], {n, 1, 4}]];
];
(* ---------- (7) specialisations to A_1 ---------- *)
Module[{s1 = {P -> p, k0 -> 1, u0 -> 1, u1 -> 1, k1 -> t}, s2 = {P -> p^2, k1 -> t, u1 -> 1, k0 -> t, u0 -> 1}},
	Print["(7a) q -> q^(1/2), k_0 = u_0 = u_1 = 1, k_1 = t: (a,b,c,d) = ", {aa, bb, cc, dd} /. s1, ", kappa = ", kap /. s1,
		"; T_1 = T: ", allz[(T1[#] /. s1) - Tt[#] & /@ tf], "; T_0 = pi: ", allz[(T0[#] /. s1) - pi[#] & /@ tf],
		"; V_1^v = X^-1 T^-1: ", allz[(V1v[#] /. s1) - mXi[Tti[#]] & /@ tf], "; V_0^v = q^(-1/4) pi X: ", allz[(V0v[#] /. s1) - pi[mX[#]]/p & /@ tf],
		"; L = OA: ", allz[(Lop[#] /. s1) - OA[#] & /@ sym],
		"; P^+_n(X; t,-t,q^(1/4),-q^(1/4) | q^(1/2)) = P_n(X;q,t^2), n = 0..6: ", allz[Table[Pplus[n, {t, -t, p, -p}, p^2] - Pn[n], {n, 0, 6}]]];
	Print["(7b) base q, k_1 = k_0 = t, u_0 = u_1 = 1: (a,b,c,d) = ", {aa, bb, cc, dd} /. s2, ", kappa = ", kap /. s2,
		"; L = OA^2 - 2 on symmetric f: ", allz[(Lop[#] /. s2) - OA[OA[#]] + 2 # & /@ sym],
		"; P^+_n(X; t,-t,q^(1/2) t,-q^(1/2) t | q) = P_n(X;q,t^2), n = 0..6: ", allz[Table[Pplus[n, {t, -t, p^2 t, -p^2 t}, p^4] - Pn[n], {n, 0, 6}]]];
];
(* ---------- (8) base ring: e_1, e_2, e_3, kappa free, base q = p^4 ---------- *)
Module[{AAe, Le, chiO, lhs1, rhs1, lhs2, rhs2, sym10 = Table[X^n + X^-n, {n, 0, 9}], esub},
	AAe[y_] := (1 - e1 y + e2 y^2 - e3 y^3 + q ka^2 y^4)/(ka (1 - y^2) (1 - q y^2));
	Le[f_] := Together[AAe[X] ((f /. X -> q X) - f) + AAe[1/X] ((f /. X -> X/q) - f) + (ka + 1/ka) f];
	chiO[f_] := Together[(X + 1/X) f];
	Print["(8) L maps X^n + X^-n (n <= 9) to symmetric Laurent polynomials: ",
		And @@ (PolynomialQ[Together[Le[#] X^20], X] && z[Le[#] - sx[Le[#]]] & /@ sym10)];
	Print["(8) L(X^n + X^-n) = (kappa q^n + kappa^-1 q^-n) X^n + lower, n = 1..6: ",
		And @@ Table[Module[{g = Expand[Together[Le[X^n + X^-n] X^n]]}, Exponent[g, X] == 2 n && z[Coefficient[g, X, 2 n] - (ka q^n + 1/(ka q^n))]], {n, 1, 6}],
		"; L 1 = kappa + 1/kappa: ", z[Le[1] - ka - 1/ka]];
	(* coefficients of lem:zhed for base s^2 (s = base^(1/2)): relation 1 {of L, of chi, of 1}, relation 2 {of chi, of L, of 1} *)
	co1[s_, f1_, f2_, f3_, k_] := {-(s - 1/s)^2 (s + 1/s)^2, -(s - 1/s)^2/k (f1 + f3/s^2), (s - 1/s)^2 (s + 1/s)/(s k) (f2 + s^2 + k^2)};
	co2[s_, f1_, f2_, f3_, k_] := {-(s - 1/s)^2 (s + 1/s)^2, -(s - 1/s)^2/k (f1 + f3/s^2), (s - 1/s)^2 (s + 1/s)/s (f1 + f3/k^2)};
	lhs1[f_] := Together[chiO[chiO[Le[f]]] - (q + 1/q) chiO[Le[chiO[f]]] + Le[chiO[chiO[f]]]];
	rhs1[f_] := Together[{Le[f], chiO[f], f} . co1[p^2, e1, e2, e3, ka]];
	lhs2[f_] := Together[Le[Le[chiO[f]]] - (q + 1/q) Le[chiO[Le[f]]] + chiO[Le[Le[f]]]];
	rhs2[f_] := Together[{chiO[f], Le[f], f} . co2[p^2, e1, e2, e3, ka]];
	Print["(8) lem:zhed first relation on X^n + X^-n, n = 0..9: ", allz[lhs1[#] - rhs1[#] & /@ sym10],
		"; second relation: ", allz[lhs2[#] - rhs2[#] & /@ sym10],
		"; the coefficients are those of the note (eps, [2], q^(-1/2)): ",
		allz[co1[p^2, e1, e2, e3, ka] - {-ep^2 br^2, -ep^2/ka (e1 + e3/q), ep^2 br/(p^2 ka) (e2 + q + ka^2)}] &&
			allz[co2[p^2, e1, e2, e3, ka] - {-ep^2 br^2, -ep^2/ka (e1 + e3/q), ep^2 br/p^2 (e1 + e3/ka^2)}]];
	esub = {e1 -> aa + bb + cc + dd, e2 -> aa bb + aa cc + aa dd + bb cc + bb dd + cc dd, e3 -> aa bb cc + aa bb dd + aa cc dd + bb cc dd, ka -> kap, p -> Sqrt[P]};
	Print["(8) L through e_1, e_2, e_3, kappa equals L of (6) (q = P^2): ", allz[(Le[#] /. esub) - Lop[#] & /@ symn]];
	(* lem:zhed at the A_1 specialisation (7a): base q^(1/2) (s = q^(1/4)), (a, b, c, d) = (t, -t, q^(1/4), -q^(1/4)), kappa = t *)
	Module[{v = {t, -t, p, -p}, ee},
		ee = Factor[Table[SymmetricPolynomial[r, v], {r, 1, 3}]];
		Print["(8) at (7a): e_1, e_2, e_3 = ", ee, "; relation 1 coefficients {L, chi, 1} = ", Factor[co1[p, Sequence @@ ee, t]],
			"; relation 2 coefficients {chi, L, 1} = ", Factor[co2[p, Sequence @@ ee, t]],
			"; (q^(1/4) - q^(-1/4))^2 (q^(1/4) + q^(-1/4))^2 = eps^2: ", z[(p - 1/p)^2 (p + 1/p)^2 - ep^2], "; q^(1/2) + q^(-1/2) = [2]: ", z[p^2 + p^-2 - br]];
	];
];
(* ---------- (9) sec:g2 at the datum of ssec:casimir: {a,b,c,d} = {t X_1^(+-1) X_2^(+-1)}, kappa = q^(-1/2) t^2, variable X = X_3;
	L here is L_12 = Omega_12 - [2] (Theorem 3.1(b), checked by aw.wl) ---------- *)
Module[{pars, ch1, ch2, ch3, ee, kg, th, thp, rel1, rel2, aw5a, aw5b, Ag, Lg},
	pars = {t X1 X2, t/(X1 X2), t X1/X2, t X2/X1};
	ch1 = X1 + 1/X1; ch2 = X2 + 1/X2; ch3 = X3 + 1/X3; kg = t^2/p^2;
	ee = Table[SymmetricPolynomial[r, pars], {r, 1, 4}];
	Print["(9) e_1, e_2, e_3, e_4 of {t X_1^(+-1) X_2^(+-1)} = {t chi_1 chi_2, t^2 (chi_1^2 + chi_2^2 - 2), t^3 chi_1 chi_2, t^4}: ",
		allz[ee - {t ch1 ch2, t^2 (ch1^2 + ch2^2 - 2), t^3 ch1 ch2, t^4}], "; e_4 = q kappa^2 for kappa = q^(-1/2) t^2: ", z[t^4 - q kg^2]];
	(* theta form of Theorem 3.1(e): relation 1 {of L, of chi_3, of 1}, relation 2 {of chi_3, of L, of 1} *)
	th = p^2/t + t/p^2; thp = p^2/t - t/p^2;
	rel1[c1_, c2_] := {-(q - 1/q)^2, -ep^2 th c1 c2, ep^2 br (c1^2 + c2^2 + thp^2)};
	rel2[c1_, c2_] := {-(q - 1/q)^2, -ep^2 th c1 c2, ep^2 br th c1 c2};
	Print["(9) Theorem 3.1(e): the coefficients of Lemma 1.14 at this datum are the theta form, relation 1: ",
		allz[co1[p^2, t ch1 ch2, t^2 (ch1^2 + ch2^2 - 2), t^3 ch1 ch2, kg] - rel1[ch1, ch2]],
		"; relation 2: ", allz[co2[p^2, t ch1 ch2, t^2 (ch1^2 + ch2^2 - 2), t^3 ch1 ch2, kg] - rel2[ch1, ch2]]];
	(* aw.wl block (5): Omega_13 = M_2 + [2], variable X_2, parameters t X_1^(+-1) X_3^(+-1); {b1, g1, d1} and {b2, g2, d2}
		copied from data/operators/aw_out.txt (lines (5a), (5b); there e2 = 0) *)
	aw5a = {-(((-1 + p)^2*(1 + p)^2*(1 + p^2)^2*(1 + p^4)^2)/p^8),
		-(((-1 + p)^2*(1 + p)^2*(1 + p^2)^2*(p^4 + t^2)*(1 + X1^2)*(1 + X3^2))/(p^6*t*X1*X3)),
		((-1 + p)^2*(1 + p)^2*(1 + p^2)^2*(1 + p^4)*(p^4*t^2*X1^2 + p^4*t^2*X3^2 + p^8*X1^2*X3^2 + 2*p^4*t^2*X1^2*X3^2 + t^4*X1^2*X3^2 + p^4*t^2*X1^4*X3^2 + p^4*t^2*X1^2*X3^4))/(p^10*t^2*X1^2*X3^2)};
	aw5b = {-(((-1 + p)^2*(1 + p)^2*(1 + p^2)^2*(1 + p^4)^2)/p^8),
		-(((-1 + p)^2*(1 + p)^2*(1 + p^2)^2*(p^4 + t^2)*(1 + X1^2)*(1 + X3^2))/(p^6*t*X1*X3)),
		((-1 + p)^2*(1 + p)^2*(1 + p^2)^2*(1 + p^4)*(p^4 + t^2)*(1 + X1^2)*(1 + X3^2))/(p^8*t*X1*X3)};
	Print["(9) the theta form for Omega_13 (chi_1, chi_3) equals the coefficients fitted by aw.wl (5a): ", allz[aw5a - rel1[ch1, ch3]],
		"; (5b): ", allz[aw5b - rel2[ch1, ch3]]];
	(* Corollary 3.5: P^+_n of (eq:Pplus) at these parameters is the monic L_12-eigenfunction, with coefficients in k[chi_1, chi_2] *)
	Ag[y_] := (1 - ee[[1]] y + ee[[2]] y^2 - ee[[3]] y^3 + ee[[4]] y^4)/(kg (1 - y^2) (1 - q y^2));
	Lg[f_] := Together[Ag[X] ((f /. X -> q X) - f) + Ag[1/X] ((f /. X -> X/q) - f) + (kg + 1/kg) f];
	Print["(9) Corollary 3.5, P^+_n(X; t X_1 X_2, t/(X_1 X_2), t X_1/X_2, t X_2/X_1 | q), n = 0..3: {Laurent of degree n in X, symmetric in X, monic, ",
		"L P = (kappa q^n + 1/(kappa q^n)) P, coefficients Laurent polynomials in X_1, X_2 invariant under X_1 -> 1/X_1 and X_2 -> 1/X_2}: ",
		Table[Module[{f = Pplus[n, pars, q], h, den, cs},
			h = Together[f X^n]; den = Denominator[h];
			cs = Together[#/den] & /@ CoefficientList[Numerator[h], X];
			{FreeQ[den, X] && Length[cs] == 2 n + 1, z[f - sx[f]], z[Last[cs] - 1], z[Lg[f] - (kg q^n + 1/(kg q^n)) f],
				And @@ (Function[c, PolynomialQ[Together[c X1^(2 n + 2) X2^(2 n + 2)], {X1, X2}] && z[c - (c /. X1 -> 1/X1)] && z[c - (c /. X2 -> 1/X2)]] /@ cs)}], {n, 0, 3}]];
];
(* ---------- (10) sec:glued, the path of AKS, and rem:nonsph: (eq:abcd) with q replaced by q^2, k_1 = sqrt(-1) q t_i,
	k_0 = -sqrt(-1) t_(i+1), u_1 = -sqrt(-1) X_(i-1), u_0 = sqrt(-1) X_(i+1); ti, tj, Xm, Xp stand for t_i, t_(i+1), X_(i-1), X_(i+1) ---------- *)
Module[{k1p = I q ti, k0p = -I tj, u1p = -I Xm, u0p = I Xp, a, b, c, d, chm = Xm + 1/Xm, chp = Xp + 1/Xp},
	a = k1p u1p; b = -k1p/u1p; c = q k0p u0p; d = -q k0p/u0p;
	Print["(10) {a, b} = {q t_i X_(i-1)^(+-1)}: ", allz[{a - q ti Xm, b - q ti/Xm}], "; {c, d} = {q t_(i+1) X_(i+1)^(+-1)}: ", allz[{c - q tj Xp, d - q tj/Xp}],
		"; k_0 k_1 = q t_i t_(i+1): ", z[k0p k1p - q ti tj], "; k_1^2 = -ab, q^2 k_0^2 = -cd: ", allz[{k1p^2 + a b, q^2 k0p^2 + c d}],
		"; u_1 - 1/u_1 = (a + b)/k_1 = -sqrt(-1) chi_(i-1): ", allz[{u1p - 1/u1p - (a + b)/k1p, u1p - 1/u1p + I chm}],
		"; u_0 - 1/u_0 = (c + d)/(q k_0) = +sqrt(-1) chi_(i+1): ", allz[{u0p - 1/u0p - (c + d)/(q k0p), u0p - 1/u0p - I chp}],
		"; e_1, e_2, e_3, e_4 of the path paragraph: ", allz[Table[SymmetricPolynomial[r, {a, b, c, d}], {r, 1, 4}] -
			{q (ti chm + tj chp), q^2 (ti^2 + tj^2 + ti tj chm chp), q^3 ti tj (tj chm + ti chp), q^2 (q ti tj)^2}]];
];
], 2*10^9, Print["MEMORY LIMIT HIT"]], 300, Print["TIME LIMIT HIT"]];
