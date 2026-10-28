(* twists.wl -- the Dehn twists of Arthamonov--Shakirov (arXiv:1704.02947, Def. 15, Def. 18) and their product
	I = a_1 b_12 a_2 b_23 a_3 (AS Prop. 20): each step of the proof of glued-daha.tex, Theorem thm:dual (the dual sphere),
	and of Proposition prop:torus(f) (the Casimir formula is symmetric). The proof does not rely on this script.
	Notation of the note = of the paper arXiv:2608.13278: X1, X2, X3, t; q = p^4; aop[l] = O_{A_l}, chi[k] = X_k + 1/X_k = O_{B_ij}
	for {i,j,k} = {1,2,3}. Hexagon (Arthamonov's labelling, glued-daha.tex 3.1): O_1, ..., O_6 = O_{A_1}, O_{B_12}, O_{A_2}, O_{B_23},
	O_{A_3}, O_{B_13}; consecutive ones (indices mod 6) are the intersecting pairs, the others commute; the twist along O_m is
	a_1, b_12, a_2, b_23, a_3, b_13 for m = 1, ..., 6; it sends a neighbour Z of Y = O_m to (q^(1/4) Z Y - q^(-1/4) Y Z)/eps, its
	inverse sends Z to (q^(1/4) Y Z - q^(-1/4) Z Y)/eps, and both fix Y and the three generators commuting with Y.
	Blocks (numbered as the steps of the proof in the note):
	(1) free algebra: eps^2 Omega expanded, and eps (Omega(x,y) - Omega(y,x)) = R1 y - x R2, R1, R2 the cubic relations;
	(2) b_ij : delta_k -> q^(1/4) X_k delta_k as a map of difference operators: multiplicative on samples, values of b_ij and
	    of b_ij^-1 on the six generators (AS Lemma 16);
	(3) a_k: the scalar identities behind AS Lemma 19 for a_k and a_k^-1 (A_k Psi = q^(j_k^2/4) t^(j_k) Psi, a_k(h) = A_k^-1 h A_k);
	(4) the cubic relations of the six intersecting pairs (AS (9d), (9e)); AS (17) for all twelve ordered pairs, as operators;
	    and, in the free algebra, eps^2 ((twist_Y twist_Z)(Y) - Z) = -R(Y,Z), the same for the expression used for I(O_B13);
	(5) AS (9f), (9g) as operator identities; (9f) is R5b_1 of glued-daha.tex 3.5, and (9g) is R5a_1 modulo R5b_1, (9a), (9b)
	    (free algebra, (5b')); the hexagon identity (H): (a_2 b_23)(O_A3) = (b_12^-1 a_1^-1)(O_B13), in the free algebra
	    eps^2 (lhs - rhs) = [(9g) left - right] + q^(-1/2) [(9f) right - left], and as operators;
	(6) I on the six generators, as operators: Phi_r = twist_1 ... twist_r, Phi_r(g) = twist_r(g) evaluated at Phi_(r-1);
	    I = Phi_5, and I(O_m) = O_(m+1);
	(7) J = I^3 fixes each Omega_ij: Omega(O_Bjk, O_Aj) = Omega(O_Ai, O_Bik).
	Controls must print False.
	Loads GenusTwoOperators.wl by a path relative to this file.
	Run from the repository root: wolframscript -file code/operators/twists.wl > data/operators/twists_out.txt
	Estimate before the first run: every operator step is a product of two operators with at most 27 shifts, as in dual.wl;
	seconds, well under 1 GB. Measured 24.09.2026: 66 s (blocks (5f)-(5g) expand degree-3 and degree-5 words into operators). *)
SetOptions[$Output, FormatType -> InputForm, PageWidth -> Infinity];
TimeConstrained[MemoryConstrained[Module[{},
Get[FileNameJoin[{DirectoryName[$InputFileName], "..", "GenusTwoOperators.wl"}]];
q = p^4; eps = p^2 - p^-2; br2 = p^2 + p^-2;
t0 = AbsoluteTime[];
(* ---------- free algebra: an element is an Association word -> coefficient, a word being a list of symbols ---------- *)
ncClean[P_] := Select[Together /@ P, # =!= 0 &];
ncAdd[Ps__] := ncClean@Merge[{Ps}, Total];
ncSc[c_, P_] := ncClean[c # & /@ P];
ncMul[P_, Q_] := ncClean@Merge[Flatten@Table[Join[u, v] -> P[u] Q[v], {u, Keys[P]}, {v, Keys[Q]}], Total];
ncMulN[Ps__] := Fold[ncMul, {Ps}];
ncOne = <|{} -> 1|>;
gen[s_] := <|{s} -> 1|>;
ncZero[P_] := Length[ncClean[P]] == 0;
(* substitution of generators (a homomorphism of the free algebra) *)
ncSubst[P_, rules_Association] := ncAdd[ncClean[<||>], Sequence @@ Table[ncSc[P[w],
	If[w === {}, ncOne, ncMulN @@ (Lookup[rules, #, gen[#]] & /@ w)]], {w, Keys[P]}]];
(* q-commutator (q^(1/4) Z Y - q^(-1/4) Y Z)/eps: the value of the twist along Y on a neighbour Z; same shape for operators *)
twNC[Z_, Y_] := ncSc[1/eps, ncAdd[ncSc[p, ncMul[Z, Y]], ncSc[-1/p, ncMul[Y, Z]]]];
twOp[Z_, Y_] := sc[1/eps, add[sc[p, mul[Z, Y]], sc[-1/p, mul[Y, Z]]]];
(* the value of the inverse twist along Y on a neighbour Z is twNC[Y, Z], resp. twOp[Y, Z] *)
(* R(Y, Z) = Y^2 Z - [2] Y Z Y + Z Y^2 + eps^2 Z: one cubic relation of the pair (Y, Z) *)
cubNC[Y_, Z_] := ncAdd[ncMulN[Y, Y, Z], ncSc[-br2, ncMulN[Y, Z, Y]], ncMulN[Z, Y, Y], ncSc[eps^2, Z]];
(* the Casimir formula (eq:Omega) with c = c(x, y) = (q^(1/4) y x - q^(-1/4) x y)/eps, i.e. c = twist along x of y *)
omegaNC[x_, y_] := Module[{c = twNC[y, x]},
	ncAdd[ncSc[-p, ncMulN[y, x, c]], ncSc[p^2, ncMul[y, y]], ncSc[p^-2, ncMul[x, x]], ncSc[p^2, ncMul[c, c]]]];
omegaOp[x_, y_] := Module[{c = twOp[y, x]},
	add[sc[-p, mulN[y, x, c]], sc[p^2, mul[y, y]], sc[p^-2, mul[x, x]], sc[p^2, mul[c, c]]]];

(* ---------- (1) the Casimir formula is symmetric modulo the cubic relations ---------- *)
Module[{x = gen[xx], y = gen[yy], R1, R2, lhs, symm},
	R1 = ncAdd[ncMulN[x, x, y], ncSc[-br2, ncMulN[x, y, x]], ncMulN[y, x, x], ncSc[eps^2, y]];
	R2 = ncAdd[ncMulN[y, y, x], ncSc[-br2, ncMulN[y, x, y]], ncMulN[x, y, y], ncSc[eps^2, x]];
	symm = ncAdd[ncMulN[x, y, x, y], ncMulN[y, x, y, x], ncSc[-p^-2, ncMulN[y, x, x, y]], ncSc[-p^2, ncMulN[x, y, y, x]],
		ncSc[eps^2 p^2, ncMul[y, y]], ncSc[eps^2 p^-2, ncMul[x, x]]];
	Print["(1a) eps^2 Omega(x,y) = xyxy + yxyx - q^(-1/2) yxxy - q^(1/2) xyyx + eps^2 (q^(1/2) y^2 + q^(-1/2) x^2) in the free algebra: ",
		ncZero[ncAdd[ncSc[eps^2, omegaNC[x, y]], ncSc[-1, symm]]]];
	lhs = ncSc[eps, ncAdd[omegaNC[x, y], ncSc[-1, omegaNC[y, x]]]];
	Print["(1b) eps (Omega(x,y) - Omega(y,x)) = R1 y - x R2 in the free algebra: ",
		ncZero[ncAdd[lhs, ncSc[-1, ncAdd[ncMul[R1, y], ncSc[-1, ncMul[x, R2]]]]]]];
	Print["(1c) control, Omega(x,y) = Omega(y,x) in the free algebra without the cubic relations (must be False): ",
		ncZero[ncAdd[omegaNC[x, y], ncSc[-1, omegaNC[y, x]]]]]];

(* ---------- (2) b_ij : delta_k -> q^(1/4) X_k delta_k, i.e. c delta^l -> c q^(m^2/4) X_k^m delta^l with m = 2 l_k ---------- *)
bOp[k_][op_] := clean@Association@KeyValueMap[#1 -> #2 p^((2 #1[[k]])^2) XX[[k]]^(2 #1[[k]]) &, op];
(* b^-1 : delta_k -> q^(-1/4) X_k^-1 delta_k, i.e. c delta^l -> c q^(-m^2/4) X_k^-m delta^l *)
bInvOp[k_][op_] := clean@Association@KeyValueMap[#1 -> #2 p^(-(2 #1[[k]])^2) XX[[k]]^(-2 #1[[k]]) &, op];
gens = <|"A1" -> aop[1], "A2" -> aop[2], "A3" -> aop[3], "B12" -> chi[3], "B13" -> chi[2], "B23" -> chi[1]|>;
Module[{ok1 = True, ok2 = True, ok3 = True},
	Do[ok1 = ok1 && iszero[add[bOp[k][mul[g1, g2]], sc[-1, mul[bOp[k][g1], bOp[k][g2]]]]],
		{k, 3}, {g1, {aop[1], aop[2], aop[3]}}, {g2, {aop[1], aop[2], aop[3], chi[1], chi[2], chi[3]}}];
	Print["(2a) b along X_k is multiplicative on all products aop[l] g (k = 1..3, 18 products each): ", ok1];
	Do[Module[{i, j}, {i, j} = other[k];
		ok2 = ok2 && iszero[add[bOp[k][aop[k]], sc[-1, aop[k]]]] && And @@ (iszero[add[bOp[k][chi[#]], sc[-1, chi[#]]]] & /@ {1, 2, 3}) &&
			And @@ (iszero[add[bOp[k][aop[#]], sc[-1, twOp[aop[#], chi[k]]]]] & /@ {i, j})], {k, 3}];
	Print["(2b) AS Lemma 16: b_ij fixes O_Ak and the O_B, and b_ij(O_Al) = (q^(1/4) O_Al O_Bij - q^(-1/4) O_Bij O_Al)/eps for l in {i,j}: ", ok2];
	Do[Module[{i, j}, {i, j} = other[k];
		ok3 = ok3 && iszero[add[bInvOp[k][aop[k]], sc[-1, aop[k]]]] &&
			And @@ (iszero[add[bInvOp[k][aop[#]], sc[-1, twOp[chi[k], aop[#]]]]] & /@ {i, j}) &&
			And @@ (iszero[add[bInvOp[k][bOp[k][aop[#]]], sc[-1, aop[#]]]] & /@ {1, 2, 3})], {k, 3}];
	Print["(2c) b_ij^-1 fixes O_Ak, b_ij^-1(O_Al) = (q^(1/4) O_Bij O_Al - q^(-1/4) O_Al O_Bij)/eps for l in {i,j}, b^-1 b = id on the O_A: ", ok3]];

(* ---------- (3) a_k: A_k Psi_j = q^(j_k^2/4) t^(j_k) Psi_j, O_Bkl changes j_k by a = +-1; with Q = q^(j_k/2),
	q^((j^2 - (j+a)^2)/4) t^(-a) = Q^(-a) q^(-1/4) t^(-a) must equal (q^(1/4) lam(j) - q^(-1/4) lam(j+a))/eps ---------- *)
Module[{lam},
	lam[Q_] := t Q + 1/(t Q);
	Print["(3) AS Lemma 19 scalar identity, a = +1, -1: ",
		Table[Together[Q^(-a) p^-1 t^(-a) - (p lam[Q] - p^-1 lam[Q p^(2 a)])/eps] === 0, {a, {1, -1}}]];
	(* a_k^-1 = conjugation by A_k^-1: factor q^(((j+a)^2 - j^2)/4) t^a = Q^a q^(1/4) t^a against (q^(1/4) lam(j+a) - q^(-1/4) lam(j))/eps *)
	Print["(3b) the same for a_k^-1(O_Bij) = (q^(1/4) O_Ak O_Bij - q^(-1/4) O_Bij O_Ak)/eps, a = +1, -1: ",
		Table[Together[Q^a p t^a - (p lam[Q p^(2 a)] - p^-1 lam[Q])/eps] === 0, {a, {1, -1}}]];
	Print["    control, a_k^-1 with the factor of a_k (must be False): ",
		Together[Q^(-1) p^-1 t^(-1) - (p lam[Q p^2] - p^-1 lam[Q])/eps] === 0]];

(* ---------- (4) cubic relations and AS (17) ---------- *)
Module[{ok1 = True, ok2 = True, ok3 = True},
	Do[If[l != m, Module[{A = aop[l], B = chi[m], c, bA},
		(* (A, B) = (O_Al, O_Bln), n the third index: an intersecting pair *)
		ok1 = ok1 && iszero[add[mulN[A, A, B], sc[-br2, mulN[A, B, A]], mulN[B, A, A], sc[eps^2, B]]] &&
			iszero[add[mulN[B, B, A], sc[-br2, mulN[B, A, B]], mulN[A, B, B], sc[eps^2, A]]];
		c = twOp[B, A];    (* a_l(O_B) = c_{l,ln} *)
		bA = twOp[A, B];   (* b(O_Al), the twist along O_B *)
		ok2 = ok2 && iszero[add[twOp[A, c], sc[-1, B]]];      (* (a_l o b)(O_Al) = a_l(twOp[A, B]) = twOp[A, c] = O_B *)
		ok3 = ok3 && iszero[add[twOp[B, bA], sc[-1, A]]]]],   (* (b o a_l)(O_B) = b(twOp[B, A]) = twOp[B, bA] = O_Al *)
		{l, 3}, {m, 3}];
	Print["(4) cubic relations (9d), (9e) for the six pairs: ", ok1, "; AS (17): (a_k b_kl)(O_Ak) = O_Bkl: ", ok2,
		", (b_kl a_k)(O_Bkl) = O_Ak: ", ok3]];
Module[{Y = gen[yy], Z = gen[zz]},
	(* (twist_Y twist_Z)(Y) = (q^(1/4) Y Z' - q^(-1/4) Z' Y)/eps with Z' = twist_Y(Z) = twNC[Z, Y]; the expression for I(O_B13) is
		(q^(1/4) Z'' Y - q^(-1/4) Y Z'')/eps with Z'' = twNC[Y, Z] (Y = O_B13, Z = O_A1, Z'' = a_1(O_B13) there) *)
	Print["(4b) free algebra: eps^2 (twNC[Y, twNC[Z, Y]] - Z) = -R(Y, Z) and eps^2 (twNC[twNC[Y, Z], Y] - Z) = -R(Y, Z): ",
		ncZero[ncAdd[ncSc[eps^2, ncAdd[twNC[Y, twNC[Z, Y]], ncSc[-1, Z]]], cubNC[Y, Z]]], ", ",
		ncZero[ncAdd[ncSc[eps^2, ncAdd[twNC[twNC[Y, Z], Y], ncSc[-1, Z]]], cubNC[Y, Z]]]]];

(* ---------- (5) AS (9f), (9g) and the hexagon identity ---------- *)
Module[{A1 = aop[1], A2 = aop[2], A3 = aop[3], B12 = chi[3], B13 = chi[2], B23 = chi[1], f, g},
	f = add[mulN[A2, B23, A3], sc[-1, mulN[A3, B23, A2]], sc[-1, mulN[B13, A1, B12]], mulN[B12, A1, B13]];
	g = add[mulN[A1, B12, B13], sc[-br2, mulN[B12, A1, B13]], mulN[B13, B12, A1],
		sc[-1, mulN[A3, A2, B23]], sc[br2, mulN[A3, B23, A2]], sc[-1, mulN[B23, A2, A3]]];
	Print["(5a) AS (9f) = R5b_1: O_A2 O_B23 O_A3 - O_A3 O_B23 O_A2 = O_B13 O_A1 O_B12 - O_B12 O_A1 O_B13: ", iszero[f]];
	Print["(5b) AS (9g): O_A1 O_B12 O_B13 - [2] O_B12 O_A1 O_B13 + O_B13 O_B12 O_A1 = O_A3 O_A2 O_B23 - [2] O_A3 O_B23 O_A2 + O_B23 O_A2 O_A3: ",
		iszero[g]]];
Module[{hex = {"A1", "B12", "A2", "B23", "A3", "B13"}, H, tw, twInv, W1, W2, F, G, w, toOp},
	H = gen /@ hex;
	w[names__] := ncMulN @@ (gen /@ {names});
	(* rules of the twist along O_m, and of its inverse, on the free algebra of the six hexagon symbols *)
	tw[m_] := Association[Table[hex[[Mod[m + s - 1, 6] + 1]] -> twNC[H[[Mod[m + s - 1, 6] + 1]], H[[m]]], {s, {-1, 1}}]];
	twInv[m_] := Association[Table[hex[[Mod[m + s - 1, 6] + 1]] -> twNC[H[[m]], H[[Mod[m + s - 1, 6] + 1]]], {s, {-1, 1}}]];
	toOp[P_] := add[Sequence @@ KeyValueMap[sc[#2, mulN @@ (gens /@ #1)] &, P]];
	W1 = ncSubst[ncSubst[gen["A3"], tw[4]], tw[3]];          (* (a_2 o b_23)(O_A3) = a_2(b_23(O_A3)) *)
	W2 = ncSubst[ncSubst[gen["B13"], twInv[1]], twInv[2]];   (* (b_12^-1 o a_1^-1)(O_B13) = b_12^-1(a_1^-1(O_B13)) *)
	F = ncAdd[w["A2", "B23", "A3"], ncSc[-1, w["A3", "B23", "A2"]], ncSc[-1, w["B13", "A1", "B12"]], w["B12", "A1", "B13"]];   (* (9f): right - left *)
	G = ncAdd[w["A1", "B12", "B13"], ncSc[-br2, w["B12", "A1", "B13"]], w["B13", "B12", "A1"],
		ncSc[-1, w["A3", "A2", "B23"]], ncSc[br2, w["A3", "B23", "A2"]], ncSc[-1, w["B23", "A2", "A3"]]];                      (* (9g): left - right *)
	(* R5a_1 of glued-daha.tex 3.5, left - right; (9g) = -R5a_1 - [2] (9f) up to the commutators [A2,A3] B23 and A1 [B12,B13] *)
	Print["(5b') free algebra: G + R5a_1 + [2] F = [A2,A3] B23 + A1 [B12,B13], i.e. (9g) is R5a_1 modulo R5b_1 = (9f), (9a), (9b): ",
		ncZero[ncAdd[G, w["A2", "A3", "B23"], ncSc[-br2, w["A2", "B23", "A3"]], w["B23", "A2", "A3"], ncSc[-1, w["B13", "B12", "A1"]],
			ncSc[br2, w["B13", "A1", "B12"]], ncSc[-1, w["A1", "B13", "B12"]], ncSc[br2, F],
			ncSc[-1, w["A2", "A3", "B23"]], w["A3", "A2", "B23"], ncSc[-1, w["A1", "B12", "B13"]], w["A1", "B13", "B12"]]]];
	Print["(5c) eps^2 (a_2 b_23)(O_A3) = q^(1/2) A3 B23 A2 + q^(-1/2) A2 B23 A3 - A3 A2 B23 - B23 A2 A3: ",
		ncZero[ncAdd[ncSc[eps^2, W1], ncSc[-p^2, w["A3", "B23", "A2"]], ncSc[-p^-2, w["A2", "B23", "A3"]], w["A3", "A2", "B23"], w["B23", "A2", "A3"]]]];
	Print["(5d) eps^2 (b_12^-1 a_1^-1)(O_B13) = q^(1/2) B12 A1 B13 + q^(-1/2) B13 A1 B12 - A1 B12 B13 - B13 B12 A1: ",
		ncZero[ncAdd[ncSc[eps^2, W2], ncSc[-p^2, w["B12", "A1", "B13"]], ncSc[-p^-2, w["B13", "A1", "B12"]], w["A1", "B12", "B13"], w["B13", "B12", "A1"]]]];
	Print["(5e) free algebra: eps^2 ((a_2 b_23)(O_A3) - (b_12^-1 a_1^-1)(O_B13)) = [(9g) left - right] + q^(-1/2) [(9f) right - left]: ",
		ncZero[ncAdd[ncSc[eps^2, ncAdd[W1, ncSc[-1, W2]]], ncSc[-1, G], ncSc[-p^-2, F]]]];
	Print["    control, with q^(1/2) in place of q^(-1/2) (must be False): ",
		ncZero[ncAdd[ncSc[eps^2, ncAdd[W1, ncSc[-1, W2]]], ncSc[-1, G], ncSc[-p^2, F]]]];
	Print["(5f) hence, as operators, (a_2 b_23)(O_A3) = (b_12^-1 a_1^-1)(O_B13): ", iszero[toOp[ncAdd[W1, ncSc[-1, W2]]]]];
	Print["(5g) (a_1 b_12)((b_12^-1 a_1^-1)(O_B13)) = O_B13 as operators: ", iszero[add[toOp[ncSubst[ncSubst[W2, tw[2]], tw[1]]], sc[-1, gens["B13"]]]]];
	Print["    control, the same in the free algebra without the cubic relations (must be False): ",
		ncZero[ncAdd[ncSubst[ncSubst[W2, tw[2]], tw[1]], ncSc[-1, gen["B13"]]]]]];

(* ---------- (6) I = a_1 b_12 a_2 b_23 a_3 on the six generators, as operators ---------- *)
Module[{G0 = {aop[1], chi[3], aop[2], chi[1], aop[3], chi[2]}, G, step, names = {"O_A1", "O_B12", "O_A2", "O_B23", "O_A3", "O_B13"}},
	(* Phi_r(O_n) = twist_r(O_n) evaluated at Phi_(r-1)(O_1..O_6); Phi_0 = identity *)
	step[Gp_, r_] := Table[If[Mod[n - r, 6] == 1 || Mod[r - n, 6] == 1, twOp[Gp[[n]], Gp[[r]]], Gp[[n]]], {n, 6}];
	G = Fold[step, G0, {1, 2, 3, 4, 5}];
	Print["(6) I(O_m) = O_(m+1), m = 1..6 (", names, " -> next, O_B13 -> O_A1): ",
		Table[iszero[add[G[[n]], sc[-1, G0[[Mod[n, 6] + 1]]]]], {n, 6}]];
	Print["    control: I(O_A3) = O_A1 must be False: ", iszero[add[G[[5]], sc[-1, G0[[1]]]]]]];

(* ---------- (7) J = I^3 fixes the Casimirs: Omega(O_Bjk, O_Aj) = Omega(O_Ai, O_Bik), O_Bik = chi[j], O_Bjk = chi[i] ---------- *)
Print["(7) Omega(O_Bjk, O_Aj) = Omega(O_Ai, O_Bik) for {i,j} = {1,2}, {1,3}, {2,3}: ",
	Table[Module[{i, j}, {i, j} = other[k]; iszero[add[omegaOp[chi[i], aop[j]], sc[-1, omegaOp[aop[i], chi[j]]]]]], {k, {3, 2, 1}}]];
Print["total time ", Round[AbsoluteTime[] - t0, 0.1], " s"];
], 2*10^9, Print["MEMORY LIMIT HIT"]], 600, Print["TIME LIMIT HIT"]];
