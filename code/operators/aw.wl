(* aw.wl -- the Casimirs of the one-holed-torus pairs of A_{q,t} are Askey-Wilson operators in one variable
	whose four parameters are built from the other two variables (notes/glued-daha.tex, Theorem 3.1 and Lemma 1.14).
	Notation of the note = of the paper arXiv:2608.13278: X1, X2, X3, t here are the note's X_1, X_2, X_3, t;
	aop[l] = O_{A_l} (paper eq:Cab, note (13)-(14)), chi[k] = X_k + 1/X_k = O_{B_{ij}} with {i,j,k} = {1,2,3}.
	The pair (aop[l], chi[i]) is the note's (O_{A_l}, O_{B_{lm}}), m the third index; its Casimir is Omega_{li}, in X_m.
	Dictionary with Arthamonov-Shakirov arXiv:1704.02947 (checked in block (9)): X1 = x23, X2 = x13, X3 = x12,
	aop[l] = their O_{A_l} (their (7)), and t here = t_AS^(1/2).
	For each ordered pair (l, i), l != i, put k = the third index, a = aop[l] (shifts by q^(+-1/2) in the two
	variables other than l), chi = chi[i], c = [chi, a]_{q^(1/4)} / (q^(1/2) - q^(-1/2)), and
	Om = -p chi a c + p^2 chi^2 + p^-2 a^2 + p^2 c^2 (as in rel1.wl). Checks:
	(1) Om is central in <a, chi, c> and shifts only X_m for one m;
	(2) Om = kappa * AW[X_m; t X_r^(+-1) X_s^(+-1); base q] + const, {r, s} = {1,2,3} minus {m}, with kappa, const found;
	(3) the pairs with the same m give the same Om (relation R7 of k0-routes.tex);
	(4) Om = M + q^(1/2) + q^(-1/2), M = (Y + Y^-1)_sym of Noumi-Stokman (arXiv:math/0001033, Prop. 5.8) for these parameters;
	(5) the two Zhedanov relations for (chi_m, M_m), coefficients Laurent polynomials in chi_r, chi_s;
	(6) Om_m commutes with a_r, a_s, chi_r, chi_s and not with a_m, chi_m; (7) the M_m do not commute pairwise.
	(8) the two relations (Lemma 1.14) for generic a, b, c, d; (9) the dictionary with Arthamonov-Shakirov (7), (8), (9a), (9c).
	Loads the operator engine GenusTwoOperators.wl from the parent folder code/.
	Run from the repository root: wolframscript -file code/operators/aw.wl > data/operators/aw_out.txt ; seconds. *)
SetOptions[$Output, FormatType -> InputForm, PageWidth -> Infinity];
TimeConstrained[MemoryConstrained[Module[{},
Get[FileNameJoin[{DirectoryName[$InputFileName], "..", "GenusTwoOperators.wl"}]];
q = p^4;
(* Askey-Wilson operator in X_m with base q: A(x)(T - 1) + A(1/x)(T^-1 - 1), T : X_m -> q X_m *)
awOp[m_, pars_] := Module[{x = XX[[m]], A, e = unit[m]},
	A[y_] := Times @@ (1 - # y & /@ pars)/((1 - y^2) (1 - q y^2));
	clean@<|e -> A[x], -e -> A[1/x], {0, 0, 0} -> -A[x] - A[1/x]|>];
casimir[l_, i_] := Module[{a = aop[l], b = chi[i], c},
	c = sc[1/(p^2 - p^-2), qc[b, a, p]];
	{a, b, c, add[sc[-p, mulN[b, a, c]], sc[p^2, mul[b, b]], sc[p^-2, mul[a, a]], sc[p^2, mul[c, c]]]}];
res = Association[];
Do[If[l != i,
	Module[{a, b, c, Om, keys, m, r, s, pars, D, kap, cst, diff},
		{a, b, c, Om} = casimir[l, i];
		keys = Keys[Om];
		m = First@Complement[{1, 2, 3}, {l, i}];
		{r, s} = Complement[{1, 2, 3}, {m}];
		pars = Flatten@Table[t XX[[r]]^u XX[[s]]^v, {u, {-1, 1}}, {v, {-1, 1}}];
		D = awOp[m, pars];
		kap = Together[Om[unit[m]]/D[unit[m]]];
		diff = add[Om, sc[-kap, D]];
		cst = If[Keys[diff] === {{0, 0, 0}} || diff === <||>, Factor[Lookup[diff, Key[{0, 0, 0}], 0]], "NOT A CONSTANT"];
		res[{l, i}] = Om;
		Print["pair (a_", l, ", chi_", i, "): central in <a,chi,c>: ",
			And @@ (iszero[comm[Om, #]] & /@ {a, b, c}), "; shifts: ", Sort[keys], "; variable X_", m];
		Print["   Om = kappa AW + const with kappa = ", Factor[kap], ", const = ", cst,
			", kappa free of X: ", FreeQ[kap, X1 | X2 | X3]];
	]], {l, 3}, {i, 3}];
(* (3) same m, same Casimir *)
Print["(3) Om(a_1,chi_2) = Om(a_2,chi_1): ", iszero[add[res[{1, 2}], sc[-1, res[{2, 1}]]]],
	"; Om(a_1,chi_3) = Om(a_3,chi_1): ", iszero[add[res[{1, 3}], sc[-1, res[{3, 1}]]]],
	"; Om(a_2,chi_3) = Om(a_3,chi_2): ", iszero[add[res[{2, 3}], sc[-1, res[{3, 2}]]]]];
(* (4) normalisation of Noumi-Stokman Prop. 5.8: M = (Y + Y^-1)_sym = kinv D + k + kinv, k = k0 k1 = q^(-1/2) t^2
	(abcd = t^4 = q (k0 k1)^2); then Om = M + q^(1/2) + q^(-1/2) *)
kk = p^-2 t^2;
Mop[m_] := Module[{r, s, pars}, {r, s} = Complement[{1, 2, 3}, {m}];
	pars = Flatten@Table[t XX[[r]]^u XX[[s]]^v, {u, {-1, 1}}, {v, {-1, 1}}];
	add[sc[1/kk, awOp[m, pars]], sc[kk + 1/kk, one]]];
Print["(4) Om(a_3,chi_1) = M_2 + q^(1/2) + q^(-1/2): ", iszero[add[res[{3, 1}], sc[-1, Mop[2]], sc[-(p^2 + p^-2), one]]]];
(* (5) both Zhedanov relations for (chi_m, M_m), m = 2; qq = q + q^-1 *)
Module[{m = 2, M, x, qq = p^4 + p^-4, lhs1, lhs2, an1, an2, eq, sol1, sol2, b1, g1, d1, b2, g2, d2, e2, keys},
	M = Mop[m]; x = chi[m];
	lhs1 = add[mulN[x, x, M], sc[-qq, mulN[x, M, x]], mulN[M, x, x]];
	lhs2 = add[mulN[M, M, x], sc[-qq, mulN[M, x, M]], mulN[x, M, M]];
	an1 = add[sc[b1, M], sc[g1, x], sc[d1, one]];
	an2 = add[sc[b2, x], sc[g2, M], sc[e2, mul[M, M]], sc[d2, one]];
	eq[l_, an_] := Flatten@Table[CoefficientList[Numerator[Together[Lookup[add[l, sc[-1, an]], Key[k], 0]]], XX[[m]]],
		{k, Union[Keys[l], Keys[an]]}];
	sol1 = Solve[Thread[eq[lhs1, an1] == 0], {b1, g1, d1}];
	sol2 = Solve[Thread[eq[lhs2, an2] == 0], {b2, g2, e2, d2}];
	Print["(5a) chi^2 M - (q+1/q) chi M chi + M chi^2 = b1 M + g1 chi + d1: ", If[sol1 === {}, "NO SOLUTION", Factor /@ First[sol1]]];
	Print["(5b) M^2 chi - (q+1/q) M chi M + chi M^2 = b2 chi + g2 M + e2 M^2 + d2: ", If[sol2 === {}, "NO SOLUTION", Factor /@ First[sol2]]];
	Print["   coefficients invariant under X1 -> 1/X1, X3 -> 1/X3, Laurent polynomial in X1, X3: ",
		And @@ (Function[f, Together[f - (f /. X1 -> 1/X1)] === 0 && Together[f - (f /. X3 -> 1/X3)] === 0 &&
			PolynomialQ[Together[f X1^20 X3^20], {X1, X3}]] /@ Join[{b1, g1, d1} /. First[sol1], {b2, g2, e2, d2} /. First[sol2]])];
];
(* (6) what Om_m commutes with *)
Module[{Om2 = res[{3, 1}]},
	Print["(6) Om_2 commutes with a_1: ", iszero[comm[Om2, aop[1]]], ", a_3: ", iszero[comm[Om2, aop[3]]],
		", chi_1: ", iszero[comm[Om2, chi[1]]], ", chi_3: ", iszero[comm[Om2, chi[3]]],
		"; with a_2: ", iszero[comm[Om2, aop[2]]], ", chi_2: ", iszero[comm[Om2, chi[2]]]];
	Print["(7) [M_1, M_2] = 0: ", iszero[comm[Mop[1], Mop[2]]], "; [M_1, M_3] = 0: ", iszero[comm[Mop[1], Mop[3]]]];
];
(* (8) the same two relations for generic parameters a, b, c, d (one variable X1), k = k0 k1, abcd = q k^2:
	coefficients expressed through e1 = a+b+c+d, e2, e3 and k *)
Module[{a, b, c, d, pars, M, x, qq = p^4 + p^-4, lhs1, lhs2, an1, an2, eq, sol1, sol2, B1, G1, D1, B2, G2, E2, D2, toE},
	d = p^4 k^2/(a b c); pars = {a, b, c, d};
	M = add[sc[1/k, awOp[1, pars]], sc[k + 1/k, one]]; x = chi[1];
	lhs1 = add[mulN[x, x, M], sc[-qq, mulN[x, M, x]], mulN[M, x, x]];
	lhs2 = add[mulN[M, M, x], sc[-qq, mulN[M, x, M]], mulN[x, M, M]];
	an1 = add[sc[B1, M], sc[G1, x], sc[D1, one]];
	an2 = add[sc[B2, x], sc[G2, M], sc[E2, mul[M, M]], sc[D2, one]];
	eq[l_, an_] := Flatten@Table[CoefficientList[Numerator[Together[Lookup[add[l, sc[-1, an]], Key[kk2], 0]]], X1],
		{kk2, Union[Keys[l], Keys[an]]}];
	sol1 = First@Solve[Thread[eq[lhs1, an1] == 0], {B1, G1, D1}];
	sol2 = First@Solve[Thread[eq[lhs2, an2] == 0], {B2, G2, E2, D2}];
	(* rewrite through e1, e3 (e2 enters D1 only); e1 = a+b+c+d, e3 = abc+abd+acd+bcd *)
	toE[f_] := Module[{E1, E3, E2, g}, g = Together[f];
		Simplify[g /. First@Solve[{E1 == a + b + c + d, E2 == a b + a c + a d + b c + b d + c d, E3 == a b c + a b d + a c d + b c d}, {a, b, c}]] // Factor];
	Print["(8a) generic: b1 = ", Factor[B1 /. sol1], "; g1 = ", Factor[G1 /. sol1], "; d1 = ", Factor[D1 /. sol1]];
	Print["(8b) generic: b2 = ", Factor[B2 /. sol2], "; g2 = ", Factor[G2 /. sol2], "; e2 = ", E2 /. sol2, "; d2 = ", Factor[D2 /. sol2]];
];
(* (9) dictionary with Arthamonov-Shakirov: their (7a)-(7c) with x12 = X3, x13 = X2, x23 = X1, T = t_AS^(1/2) *)
Module[{x12 = X3, x13 = X2, x23 = X1, key, OA, T = th},
	key[e12_, e13_, e23_] := {e23/2, e13/2, e12/2};
	OA[1] = clean@Association@Flatten@Table[key[a, b, 0] -> a b (1 - T x23 x12^a x13^b) (1 - T/x23 x12^a x13^b)/(T x12^a x13^b (x12 - 1/x12) (x13 - 1/x13)), {a, {-1, 1}}, {b, {-1, 1}}];
	OA[2] = clean@Association@Flatten@Table[key[a, 0, b] -> a b (1 - T x13 x12^a x23^b) (1 - T/x13 x12^a x23^b)/(T x12^a x23^b (x12 - 1/x12) (x23 - 1/x23)), {a, {-1, 1}}, {b, {-1, 1}}];
	OA[3] = clean@Association@Flatten@Table[key[0, a, b] -> a b (1 - T x12 x13^a x23^b) (1 - T/x12 x13^a x23^b)/(T x13^a x23^b (x13 - 1/x13) (x23 - 1/x23)), {a, {-1, 1}}, {b, {-1, 1}}];
	Print["(9) O_A_l (AS (7)) = aop[l] with t = t_AS^(1/2): ", Table[iszero[add[OA[l], sc[-1, aop[l] /. t -> th]]], {l, 3}],
		"; chi[1], chi[2], chi[3] = O_B_23, O_B_13, O_B_12: ",
		{Together[chi[1][{0, 0, 0}] - (x23 + 1/x23)] === 0, Together[chi[2][{0, 0, 0}] - (x13 + 1/x13)] === 0, Together[chi[3][{0, 0, 0}] - (x12 + 1/x12)] === 0},
		"; (9a): ", {iszero[comm[OA[1], OA[2]]], iszero[comm[OA[1], OA[3]]], iszero[comm[OA[2], OA[3]]]},
		"; (9c): ", {iszero[comm[OA[1], chi[1]]], iszero[comm[OA[2], chi[2]]], iszero[comm[OA[3], chi[3]]]}];
];
], 2*10^9, Print["MEMORY LIMIT HIT"]], 300, Print["TIME LIMIT HIT"]];
