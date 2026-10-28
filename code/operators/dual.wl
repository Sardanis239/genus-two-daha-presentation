(* dual.wl -- exact check of Theorem 3.3 (thm:dual) of notes/glued-daha.tex, the dual sphere: K = aop[k] = O_{A_k} and
	W = Omega_{ij} satisfy the two Zhedanov relations of Theorem 3.1(e) with O_{A_i}, O_{A_j} in place of O_{B_{ik}}, O_{B_{jk}}.
	Paper notation (arXiv:2608.13278): X1, X2, X3, t; q = p^4; aop[l] = O_{A_l}, chi[k] = X_k + 1/X_k = O_{B_{ij}}.
	(1) k = 2, W = Omega_{13} (the Casimir of (aop[3], chi[1]) and of (aop[1], chi[3]); it shifts only X2), exactly (symbolic in
	    X, p, t), with M = W - [2]:
	    K^2 M - (q+1/q) K M K + M K^2 = -(q-1/q)^2 M - eps^2 tau a1 a3 K + eps^2 [2] (a1^2 + a3^2 + tau^2 - 4)
	    M^2 K - (q+1/q) M K M + K M^2 = -(q-1/q)^2 K - eps^2 tau a1 a3 M + eps^2 [2] tau a1 a3
	    eps = q^(1/2) - q^(-1/2), [2] = q^(1/2) + q^(-1/2), tau = q^(-1/2) t + q^(1/2)/t (the note's theta);
	    (1c) two controls, which must print False.
	(2) the same exact test for k = 1, 3.
	(3) Omega(A, B) = Omega(B, A) for the pairs of Omega_{13}, and Omega(chi[1], aop[3]) = Omega_{13}.
	Loads code/GenusTwoOperators.wl by a path relative to this file. Run from the repository root: wolframscript -file code/operators/dual.wl > data/operators/dual_out.txt. *)
SetOptions[$Output, FormatType -> InputForm, PageWidth -> Infinity];
TimeConstrained[MemoryConstrained[Module[{},
Get[FileNameJoin[{DirectoryName[$InputFileName], "..", "GenusTwoOperators.wl"}]];
q = p^4;
casimir[l_, i_] := Module[{a = aop[l], b = chi[i], c},
	c = sc[1/(p^2 - p^-2), qc[b, a, p]];
	add[sc[-p, mulN[b, a, c]], sc[p^2, mul[b, b]], sc[p^-2, mul[a, a]], sc[p^2, mul[c, c]]]];
{tm, W} = AbsoluteTiming[casimir[3, 1]];
Print["Omega_13 computed in ", tm, " s; shifts ", Sort[Keys[W]], "; equals casimir(aop1, chi3): ", iszero[add[W, sc[-1, casimir[1, 3]]]]];
K = aop[2]; a1 = aop[1]; a3 = aop[3];
Print["[W, a1] = 0: ", iszero[comm[W, a1]], ", [W, a3] = 0: ", iszero[comm[W, a3]], ", [K, a1] = 0: ", iszero[comm[K, a1]],
	", [W, K] = 0: ", iszero[comm[W, K]]];
(* (1) exact test of the naive dual *)
eps = p^2 - p^-2; br2 = p^2 + p^-2; tau = p^-2 t + p^2/t; qq = p^4 + p^-4;
M = add[W, sc[-br2, one]];
{tm, ok1} = AbsoluteTiming[Module[{lhs, rhs, a13 = mul[a1, a3]},
	lhs = add[mulN[K, K, M], sc[-qq, mulN[K, M, K]], mulN[M, K, K]];
	rhs = add[sc[-(p^4 - p^-4)^2, M], sc[-eps^2 tau, mul[a13, K]], sc[eps^2 br2, add[mul[a1, a1], mul[a3, a3], sc[tau^2 - 4, one]]]];
	{iszero[add[lhs, sc[-1, rhs]]], Length[add[lhs, sc[-1, rhs]]]}]];
Print["(1a) naive dual R1 holds exactly: ", ok1, "  (", tm, " s)"];
{tm, ok2} = AbsoluteTiming[Module[{lhs, rhs, a13 = mul[a1, a3]},
	lhs = add[mulN[M, M, K], sc[-qq, mulN[M, K, M]], mulN[K, M, M]];
	rhs = add[sc[-(p^4 - p^-4)^2, K], sc[-eps^2 tau, mul[a13, M]], sc[eps^2 br2 tau, a13]];
	{iszero[add[lhs, sc[-1, rhs]]], Length[add[lhs, sc[-1, rhs]]]}]];
Print["(1b) naive dual R2 holds exactly: ", ok2, "  (", tm, " s)"];
(* (1c) control: the same R1 with tau -> tau + 1 in the K term, and R1 with W instead of M, must fail *)
Module[{lhs, rhs, a13 = mul[a1, a3]},
	lhs = add[mulN[K, K, M], sc[-qq, mulN[K, M, K]], mulN[M, K, K]];
	rhs = add[sc[-(p^4 - p^-4)^2, M], sc[-eps^2 (tau + 1), mul[a13, K]], sc[eps^2 br2, add[mul[a1, a1], mul[a3, a3], sc[tau^2 - 4, one]]]];
	Print["(1c) control, perturbed coefficient gives zero: ", iszero[add[lhs, sc[-1, rhs]]]];
	lhs = add[mulN[K, K, W], sc[-qq, mulN[K, W, K]], mulN[W, K, K]];
	rhs = add[sc[-(p^4 - p^-4)^2, W], sc[-eps^2 tau, mul[a13, K]], sc[eps^2 br2, add[mul[a1, a1], mul[a3, a3], sc[tau^2 - 4, one]]]];
	Print["     control, W in place of M = W - [2] gives zero: ", iszero[add[lhs, sc[-1, rhs]]]]];
(* (2) the other two index choices: K = aop[k], W = casimir(aop[i], chi[j]) = Omega_{ij}, coefficients aop[i], aop[j] *)
Do[Module[{i, j, Kk, Mk, ai, aj, lhs, rhs, aij, r1, r2},
	{i, j} = other[k]; Kk = aop[k]; ai = aop[i]; aj = aop[j]; aij = mul[ai, aj];
	Mk = add[casimir[i, j], sc[-br2, one]];
	lhs = add[mulN[Kk, Kk, Mk], sc[-qq, mulN[Kk, Mk, Kk]], mulN[Mk, Kk, Kk]];
	rhs = add[sc[-(p^4 - p^-4)^2, Mk], sc[-eps^2 tau, mul[aij, Kk]], sc[eps^2 br2, add[mul[ai, ai], mul[aj, aj], sc[tau^2 - 4, one]]]];
	r1 = iszero[add[lhs, sc[-1, rhs]]];
	lhs = add[mulN[Mk, Mk, Kk], sc[-qq, mulN[Mk, Kk, Mk]], mulN[Kk, Mk, Mk]];
	rhs = add[sc[-(p^4 - p^-4)^2, Kk], sc[-eps^2 tau, mul[aij, Mk]], sc[eps^2 br2 tau, aij]];
	r2 = iszero[add[lhs, sc[-1, rhs]]];
	Print["(2) k = ", k, ": K = aop[", k, "], W = Omega from (aop[", i, "], chi[", j, "]), shifts ", Sort[Keys[Mk]], ": R1 ", r1, ", R2 ", r2]],
	{k, {1, 3}}];
(* (3) the Casimir formula is symmetric under exchanging the two members of the pair: Omega(A, B) = Omega(B, A).
	With AS Prop. 20 (I(O_{A_i}) = O_{B_{i,i+1}}, I(O_{B_{i,i+1}}) = O_{A_{i+1}}) and the S3 symmetry, f = I o sigma_(23)
	swaps O_{A_1} <-> O_{B_12}, O_{A_3} <-> O_{B_23}, O_{A_2} <-> O_{B_13}; then f(Omega_13) = Omega(O_{B_23}, O_{A_3}). *)
casimirAB[a_, b_] := Module[{c}, c = sc[1/(p^2 - p^-2), qc[b, a, p]];
	add[sc[-p, mulN[b, a, c]], sc[p^2, mul[b, b]], sc[p^-2, mul[a, a]], sc[p^2, mul[c, c]]]];
Print["(3) Omega(aop3, chi1) = Omega(chi1, aop3): ", iszero[add[casimirAB[aop[3], chi[1]], sc[-1, casimirAB[chi[1], aop[3]]]]],
	"; Omega(aop1, chi3) = Omega(chi3, aop1): ", iszero[add[casimirAB[aop[1], chi[3]], sc[-1, casimirAB[chi[3], aop[1]]]]],
	"; Omega(chi1, aop3) = Omega_13: ", iszero[add[casimirAB[chi[1], aop[3]], sc[-1, W]]]];
], 2*10^9, Print["MEMORY LIMIT HIT"]], 600, Print["TIME LIMIT HIT"]];
