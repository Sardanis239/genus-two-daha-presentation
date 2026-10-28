(* casimir_proof.wl -- machine confirmation, identity by identity, of the hand proof of Theorem 3.1 (thm:casimir) of
	notes/glued-daha.tex, of Proposition 1.7(c),(d) (centrality of Omega in the torus algebra; (c) is cited in the note)
	and of the genus one case (Proposition 1.8(a),(b)). The proof does not rely on this script; each line of output is one
	displayed identity of the proof, tested exactly.
	Notation of the note = of the paper arXiv:2608.13278: X1, X2, X3, t; p = q^(1/4); aop[l] = O_{A_l}, chi[m] = X_m + 1/X_m.
	Engine GenusTwoOperators.wl (loaded by a path relative to this file): an operator is an Association
	shift -> coefficient, shift {l1,l2,l3} meaning X_m -> q^(l_m) X_m, so the paper's delta_m is shift 1/2 in slot m.
	For the pair (O_{A_i}, O_{B_{ik}}): O_{B_{ik}} = chi[j], O_{B_{jk}} = chi[i]; Ap[a] = O_{A_i}^{(a)}, the part with delta_j^a;
	x = X_j, y = X_k; "key" = eq:cas-key, the identity of Step 3.
	Blocks: (0)-(3) Steps 1-3 of the proof, (4) (b), (5) the cubic relations AS (9d)-(9e), (6) (a), all six pairs;
	(7) (c), (8) (d), all three k; (9) the coefficients of (e) from Lemma 1.14; (10) identities (i)-(iii) and sigma(Omega) = Omega
	in the abstract torus algebra (normal forms by the rewriting of Proposition 1.7(b), as in rank1.wl block (5));
	(11) genus one (Proposition 1.8(a),(b)); (12) controls, which must print False.
	Run from the repository root: wolframscript -file code/operators/casimir_proof.wl > data/operators/casimir_proof_out.txt ; ~10 s. *)
SetOptions[$Output, FormatType -> InputForm, PageWidth -> Infinity];
TimeConstrained[MemoryConstrained[Module[{},
Get[FileNameJoin[{DirectoryName[$InputFileName], "..", "GenusTwoOperators.wl"}]];
q = p^4; ep = p^2 - p^-2; br = p^2 + p^-2; kap = p^-2 t^2; om = kap + 1/kap + br;
z[e_] := Together[e] === 0;
(* numerator of the (G) form of the coefficients: t Z + 1/(t Z) - O_{B_{jk}}, O_{B_{jk}} = X_i + 1/X_i *)
gf[i_, Z_] := t Z + 1/(t Z) - (XX[[i]] + 1/XX[[i]]);
(* A(y) of eq:L for the parameters t X_r^(+-1) X_s^(+-1), kappa = q^(-1/2) t^2 *)
Aw[{r_, s_}, y_] := Product[1 - t XX[[r]]^u XX[[s]]^v y, {u, {-1, 1}}, {v, {-1, 1}}]/(kap (1 - y^2) (1 - q y^2));
Lop[m_] := Module[{rs = Complement[{1, 2, 3}, {m}], x = XX[[m]]},
	clean@<|unit[m] -> Aw[rs, x], -unit[m] -> Aw[rs, 1/x], {0, 0, 0} -> -Aw[rs, x] - Aw[rs, 1/x] + kap + 1/kap|>];
(* c and Omega of the pair (aop[i], chi[j]), by their definitions in ssec:casimir *)
cas[i_, j_] := Module[{A = aop[i], B = chi[j], c},
	c = sc[1/ep, add[sc[p, mul[B, A]], sc[-1/p, mul[A, B]]]];
	{A, B, c, add[sc[-p, mulN[B, A, c]], sc[p^2, mul[B, B]], sc[p^-2, mul[A, A]], sc[p^2, mul[c, c]]]}];
lead[f_, v_] := Module[{g = Together[f], n, d},
	n = Numerator[g]; d = Denominator[g];
	{Exponent[n, v] - Exponent[d, v], Factor[Coefficient[n, v, Exponent[n, v]]/Coefficient[d, v, Exponent[d, v]]]}];
show[title_, ok_] := (Print[title]; KeyValueMap[Print["   ", #1, ": ", #2] &, ok]);
tab[f_] := And @@ Flatten@Table[f[a, b], {a, {-1, 1}}, {b, {-1, 1}}];
(* ---------- (0)-(6), all six pairs ---------- *)
Do[If[i != j, Module[{k = First@Complement[{1, 2, 3}, {i, j}], A, B, c, Om, Ap, Cjk, x, y, xi, phi, star, Dm, beta, ok = <||>},
	{A, B, c, Om} = cas[i, j]; x = XX[[j]]; y = XX[[k]]; xi = XX[[i]];
	Ap[a_] := KeySelect[A, #[[j]] == a/2 &];
	Cjk[a_, b_] := a b (1 - t xi x^a y^b) (1 - t x^a y^b/xi)/(t x^a y^b (x - 1/x) (y - 1/y));
	(* (0) the operator *)
	ok["(0) O_A_i = sum C^{a,b}_{j,k} delta_j^a delta_k^b (eq:g2-OA with (i,j,k) -> (j,k,i))"] =
		iszero[add[A, sc[-1, clean@Association@Flatten@Table[(a unit[j]/2 + b unit[k]/2) -> Cjk[a, b], {a, {-1, 1}}, {b, {-1, 1}}]]]];
	(* Step 1 *)
	ok["(1) (1 - t X_i Z)(1 - t Z/X_i) = t Z (t Z + 1/(t Z) - O_B_jk)"] = z[(1 - t xi Z) (1 - t Z/xi) - t Z gf[i, Z]];
	ok["(1) C^{a,b}_{j,k} = (t X_j^a X_k^b + X_j^-a X_k^-b/t - O_B_jk)/((X_j^a - X_j^-a)(X_k^b - X_k^-b))"] =
		tab[z[Cjk[#1, #2] - gf[i, x^#1 y^#2]/((x^#1 - x^-#1) (y^#2 - y^-#2))] &];
	ok["(1) the numerators for b = 1 and b = -1 differ by (X_k - 1/X_k)(t X_j^a - X_j^-a/t)"] =
		And @@ Table[z[gf[i, x^a y] - gf[i, x^a/y] - (y - 1/y) (t x^a - x^-a/t)], {a, {-1, 1}}];
	ok["(1) eq:cas-sum: sum_b C^{a,b}_{j,k} = (t X_j^a - X_j^-a/t)/(X_j^a - X_j^-a)"] =
		And @@ Table[z[Sum[Cjk[a, b], {b, {-1, 1}}] - (t x^a - x^-a/t)/(x^a - x^-a)], {a, {-1, 1}}];
	(* Step 2 *)
	ok["(2) q^(1/4)(X_j + 1/X_j) - q^(-1/4)(q^(a/2) X_j + q^(-a/2)/X_j) = q^(-1/4) eps X_j^-a"] = And @@ Table[
		z[p (x + 1/x) - (p^(2 a) x + p^(-2 a)/x)/p - ep x^-a/p], {a, {-1, 1}}];
	ok["(2) eq:cas-c: c_{i,ik} = q^(-1/4) sum_a X_j^-a O_A_i^(a)"] = iszero[add[c, sc[-1/p, add[mul[fn[1/x], Ap[1]], mul[fn[x], Ap[-1]]]]]];
	phi[a_, a2_] := p^-2 - p^(-2 a a2) x^-a2 (x + 1/x) + p^(-2 a a2) x^(-a - a2);
	ok["(2) Omega = q^(1/2) O_B_ik^2 + sum_{a,a'} (q^(-1/2) - q^(-aa'/2) X_j^-a' (X_j + 1/X_j) + q^(-aa'/2) X_j^(-a-a')) O_A_i^(a) O_A_i^(a')"] =
		iszero[add[Om, sc[-p^2, mul[B, B]], sc[-1, add @@ Flatten@Table[mul[fn[phi[a, a2]], mul[Ap[a], Ap[a2]]], {a, {-1, 1}}, {a2, {-1, 1}}]]]];
	ok["(2) the bracket = q^(-1/2) - q^(-aa'/2) X_j^(a-a')"] = And @@ Flatten@Table[
		z[phi[a, a2] - (p^-2 - p^(-2 a a2) x^(a - a2))], {a, {-1, 1}}, {a2, {-1, 1}}];
	Dm[a_] := mul[fn[p^-2 - p^2 x^(2 a)], mul[Ap[a], Ap[-a]]];
	star = add[sc[p^2, mul[B, B]], Dm[1], Dm[-1]];
	ok["(2) eq:cas-star: Omega = q^(1/2) O_B_ik^2 + sum_a (q^(-1/2) - q^(1/2) X_j^(2a)) O_A_i^(a) O_A_i^(-a)"] = iszero[add[Om, sc[-1, star]]];
	ok["(2) Omega has only the shifts delta_k^0, delta_k^(+-2)"] = Sort[Keys[Om]] === Sort[{-unit[k], {0, 0, 0}, unit[k]}];
	(* Step 3 *)
	ok["(3) C^{-a,b}_{j,k} at X_j -> q^(a/2) X_j, X_k -> q^(b/2) X_k = -ab (1 - t X_i X_j^-a X_k^b)(1 - t X_j^-a X_k^b/X_i)/(t X_j^-a X_k^b (q^(a/2) X_j - q^(-a/2)/X_j)(q^(b/2) X_k - q^(-b/2)/X_k))"] =
		tab[z[(Cjk[-#1, #2] /. {x -> p^(2 #1) x, y -> p^(2 #2) y}) +
			#1 #2 (1 - t xi x^-#1 y^#2) (1 - t x^-#1 y^#2/xi)/(t x^-#1 y^#2 (p^(2 #1) x - p^(-2 #1)/x) (p^(2 #2) y - p^(-2 #2)/y))] &];
	ok["(3) -(q^(-1/2) - q^(1/2) X_j^(2a)) = X_j^a (q^(1/2) X_j^a - q^(-1/2) X_j^-a)"] =
		And @@ Table[z[-(p^-2 - p^2 x^(2 a)) - x^a (p^2 x^a - p^-2 x^-a)], {a, {-1, 1}}];
	ok["(3) (X_j - 1/X_j)(q^(a/2) X_j - q^(-a/2)/X_j) = (X_j^a - X_j^-a)(q^(1/2) X_j^a - q^(-1/2) X_j^-a)"] =
		And @@ Table[z[(x - 1/x) (p^(2 a) x - p^(-2 a)/x) - (x^a - x^-a) (p^2 x^a - p^-2 x^-a)], {a, {-1, 1}}];
	ok["(3) t^2 X_k^(2b) (X_k - 1/X_k)(q^(b/2) X_k - q^(-b/2)/X_k) = kappa (1 - X_k^(2b))(1 - q X_k^(2b))"] =
		And @@ Table[z[t^2 y^(2 b) (y - 1/y) (p^(2 b) y - p^(-2 b)/y) - kap (1 - y^(2 b)) (1 - q y^(2 b))], {b, {-1, 1}}];
	ok["(3) coefficient of delta_k^(2b) in the left side of (key) = X_j^a/(X_j^a - X_j^-a) A(X_k^b)"] =
		tab[z[Lookup[Dm[#1], Key[#2 unit[k]], 0] - x^#1/(x^#1 - x^-#1) Aw[{i, j}, y^#2]] &];
	ok["(3) value on 1 of the left side of (key), first form: (q^(-1/2) - q^(1/2) X_j^(2a)) (t X_j^a - X_j^-a/t)/(X_j^a - X_j^-a) (t q^(-1/2) X_j^-a - q^(1/2) X_j^a/t)/(q^(-1/2) X_j^-a - q^(1/2) X_j^a)"] =
		And @@ Table[z[Total[Values[Dm[a]]] - (p^-2 - p^2 x^(2 a)) (t x^a - x^-a/t)/(x^a - x^-a) (t p^-2 x^-a - p^2 x^a/t)/(p^-2 x^-a - p^2 x^a)], {a, {-1, 1}}];
	ok["(3) ... = X_j^a/(X_j^a - X_j^-a)(t X_j^a - X_j^-a/t)(t q^(-1/2) X_j^-a - q^(1/2) X_j^a/t) = X_j^a/(X_j^a - X_j^-a)(kappa + 1/kappa - q^(1/2) X_j^(2a) - q^(-1/2) X_j^(-2a))"] =
		And @@ Table[z[Total[Values[Dm[a]]] - x^a/(x^a - x^-a) (t x^a - x^-a/t) (t p^-2 x^-a - p^2 x^a/t)] &&
			z[Total[Values[Dm[a]]] - x^a/(x^a - x^-a) (kap + 1/kap - p^2 x^(2 a) - p^-2 x^(-2 a))], {a, {-1, 1}}];
	ok["(3) key: (q^(-1/2) - q^(1/2) X_j^(2a)) O_A_i^(a) O_A_i^(-a) = X_j^a/(X_j^a - X_j^-a)(L_ij - q^(1/2) X_j^(2a) - q^(-1/2) X_j^(-2a)), as operators"] =
		And @@ Table[iszero[add[Dm[a], sc[-1, mul[fn[x^a/(x^a - x^-a)], add[Lop[k], fn[-p^2 x^(2 a) - p^-2 x^(-2 a)]]]]]], {a, {-1, 1}}];
	(* (4) (b) *)
	ok["(4) eq:cas-pf: sum_a X_j^a/(X_j^a - X_j^-a) = 1, sum_a X_j^a (q^(1/2) X_j^(2a) + q^(-1/2) X_j^(-2a))/(X_j^a - X_j^-a) = q^(1/2)(X_j^2 + 1 + X_j^-2) - q^(-1/2)"] =
		z[Sum[x^a/(x^a - x^-a), {a, {-1, 1}}] - 1] && z[Sum[x^a (p^2 x^(2 a) + p^-2 x^(-2 a))/(x^a - x^-a), {a, {-1, 1}}] - (p^2 (x^2 + 1 + x^-2) - p^-2)];
	ok["(4) q^(1/2)(X_j + 1/X_j)^2 - q^(1/2)(X_j^2 + 1 + X_j^-2) + q^(-1/2) = [2]"] = z[p^2 (x + 1/x)^2 - p^2 (x^2 + 1 + x^-2) + p^-2 - br];
	ok["(4) (b): Omega_{i,ik} = L_ij + [2]"] = iszero[add[Om, sc[-1, Lop[k]], sc[-br, one]]];
	ok["(4) Omega_{i,ik} 1 = omega = kappa + 1/kappa + [2]"] = z[Total[Values[Om]] - om];
	(* (5) the cubic relations *)
	beta[m_] := p^(2 m) x + p^(-2 m)/x;
	ok["(5) O_A_i^(a) O_B_ik = beta_a O_A_i^(a)"] = And @@ Table[iszero[add[mul[Ap[a], B], sc[-1, mul[fn[beta[a]], Ap[a]]]]], {a, {-1, 1}}];
	ok["(5) -O_A_i^2 O_B_ik + [2] O_A_i O_B_ik O_A_i - O_B_ik O_A_i^2 = sum_{a,a'} (-beta_(a+a') + [2] beta_a - beta_0) O_A_i^(a) O_A_i^(a')"] =
		iszero[add[sc[-1, mulN[A, A, B]], sc[br, mulN[A, B, A]], sc[-1, mulN[B, A, A]],
			sc[-1, add @@ Flatten@Table[mul[fn[-beta[a + a2] + br beta[a] - beta[0]], mul[Ap[a], Ap[a2]]], {a, {-1, 1}}, {a2, {-1, 1}}]]]];
	ok["(5) [2] beta_a = beta_(a+1) + beta_(a-1)"] = And @@ Table[z[br beta[a] - beta[a + 1] - beta[a - 1]], {a, {-1, 1}}];
	ok["(5) beta_(2a) - beta_0 = (q^a - 1) X_j + (q^-a - 1)/X_j = -eps X_j^-a (q^(-1/2) - q^(1/2) X_j^(2a))"] = And @@ Table[
		z[beta[2 a] - beta[0] - ((q^a - 1) x + (q^-a - 1)/x)] && z[beta[2 a] - beta[0] + ep x^-a (p^-2 - p^2 x^(2 a))], {a, {-1, 1}}];
	ok["(5) sum_a 1/(X_j^a - X_j^-a) = 0; sum_a (q^(1/2) X_j^(2a) + q^(-1/2) X_j^(-2a))/(X_j^a - X_j^-a) = (q^(1/2) - q^(-1/2))(X_j^2 - X_j^-2)/(X_j - 1/X_j) = eps (X_j + 1/X_j)"] =
		z[Sum[1/(x^a - x^-a), {a, {-1, 1}}]] && z[Sum[(p^2 x^(2 a) + p^-2 x^(-2 a))/(x^a - x^-a), {a, {-1, 1}}] - ep (x^2 - x^-2)/(x - 1/x)] &&
			z[ep (x^2 - x^-2)/(x - 1/x) - ep (x + 1/x)];
	ok["(5) -eps sum_a (L_ij - q^(1/2) X_j^(2a) - q^(-1/2) X_j^(-2a))/(X_j^a - X_j^-a) = eps^2 O_B_ik, as operators"] =
		iszero[add[sc[-ep, add @@ Table[mul[fn[1/(x^a - x^-a)], add[Lop[k], fn[-p^2 x^(2 a) - p^-2 x^(-2 a)]]], {a, {-1, 1}}]], sc[-ep^2, B]]];
	ok["(5) beta_0^2 - [2] beta_0 beta_a + beta_a^2 = 4 - [2]^2 = -eps^2"] =
		And @@ Table[z[beta[0]^2 - br beta[0] beta[a] + beta[a]^2 - (4 - br^2)] && z[4 - br^2 + ep^2], {a, {-1, 1}}];
	ok["(5) AS (9d), (9e) as operators"] = {iszero[add[sc[-ep^2, B], sc[-1, mulN[A, A, B]], sc[br, mulN[A, B, A]], sc[-1, mulN[B, A, A]]]],
		iszero[add[sc[-ep^2, A], sc[-1, mulN[B, B, A]], sc[br, mulN[B, A, B]], sc[-1, mulN[A, B, B]]]]};
	(* (6) (a) *)
	ok["(6) (a) Omega_{i,ik} commutes with O_A_i, O_B_ik, c_{i,ik}"] = {iszero[comm[Om, A]], iszero[comm[Om, B]], iszero[comm[Om, c]]};
	ok["(6) (a) Omega_{i,ik} = Omega_{j,jk}"] = iszero[add[Om, sc[-1, Last[cas[j, i]]]]];
	show[StringJoin["pair (O_A", ToString[i], ", O_B", ToString[Sort[{i, k}]], " = X_", ToString[j], " + 1/X_", ToString[j],
		"), Casimir in X_", ToString[k], ":"], ok];
]], {i, 3}, {j, 3}];
(* ---------- (7) (c) and (8) (d) ---------- *)
Do[Module[{i, j, Om, Omik, cm, co, ok = <||>},
	{i, j} = Complement[{1, 2, 3}, {k}];
	Om = Last[cas[i, j]]; Omik = Last[cas[i, k]];
	ok["(7) Omega_ij commutes with O_A_i, O_A_j, O_B_ik, O_B_jk"] = iszero[comm[Om, #]] & /@ {aop[i], aop[j], chi[j], chi[i]};
	ok["(7) coefficient of delta_k^2 in [Omega_ij, O_B_ij] = A(X_k)((q - 1) X_k + (1/q - 1)/X_k)"] =
		z[comm[Om, chi[k]][unit[k]] - Aw[{i, j}, XX[[k]]] ((q - 1) XX[[k]] + (1/q - 1)/XX[[k]])];
	cm = comm[Om, aop[k]];
	ok["(7) coefficient of delta_i^a delta_j^b delta_k^2 in [Omega_ij, O_A_k] = A(X_k) C^{a,b}_{i,j}|_{X_k->qX_k} - C^{a,b}_{i,j} A(X_k)|_{X_i->q^(a/2)X_i, X_j->q^(b/2)X_j}"] =
		And @@ Flatten@Table[z[cm[a unit[i]/2 + b unit[j]/2 + unit[k]] -
			(Aw[{i, j}, XX[[k]]] (CAS[k, a, b] /. XX[[k]] -> q XX[[k]]) - CAS[k, a, b] (Aw[{i, j}, XX[[k]]] /. {XX[[i]] -> p^(2 a) XX[[i]], XX[[j]] -> p^(2 b) XX[[j]]}))],
			{a, {-1, 1}}, {b, {-1, 1}}];
	ok["(7) leading terms in X_k: A(X_k) and its substituted form -> kappa; C^{a,b}_{i,j} = -X_k/((X_i^a - X_i^-a)(X_j^b - X_j^-b)) + O(1)"] =
		lead[Aw[{i, j}, XX[[k]]], XX[[k]]] === {0, Factor[kap]} && And @@ Flatten@Table[
			lead[Aw[{i, j}, XX[[k]]] /. {XX[[i]] -> p^(2 a) XX[[i]], XX[[j]] -> p^(2 b) XX[[j]]}, XX[[k]]] === {0, Factor[kap]} &&
			lead[CAS[k, a, b], XX[[k]]] === {1, Factor[-1/((XX[[i]]^a - XX[[i]]^-a) (XX[[j]]^b - XX[[j]]^-b))]}, {a, {-1, 1}}, {b, {-1, 1}}];
	ok["(7) leading term of the coefficient: -(q - 1) kappa X_k/((X_i^a - X_i^-a)(X_j^b - X_j^-b))"] =
		And @@ Flatten@Table[lead[cm[a unit[i]/2 + b unit[j]/2 + unit[k]], XX[[k]]] ===
			{1, Factor[-kap (q - 1)/((XX[[i]]^a - XX[[i]]^-a) (XX[[j]]^b - XX[[j]]^-b))]}, {a, {-1, 1}}, {b, {-1, 1}}];
	co = comm[Om, Omik][unit[j] + unit[k]];
	ok["(8) coefficient of delta_j^2 delta_k^2 in [Omega_ij, Omega_ik] = A_ij(X_k) A_ik(X_j)|_{X_k->qX_k} - A_ik(X_j) A_ij(X_k)|_{X_j->qX_j}"] =
		z[co - (Aw[{i, j}, XX[[k]]] (Aw[{i, k}, XX[[j]]] /. XX[[k]] -> q XX[[k]]) - Aw[{i, k}, XX[[j]]] (Aw[{i, j}, XX[[k]]] /. XX[[j]] -> q XX[[j]]))];
	ok["(8) A_ij(X_k)|_{X_j->qX_j} -> kappa; the two factors v = 1: t^2 X_j^2 X_k^2 + O(X_k)"] =
		lead[Aw[{i, j}, XX[[k]]] /. XX[[j]] -> q XX[[j]], XX[[k]]] === {0, Factor[kap]} &&
		lead[Product[1 - t XX[[i]]^u XX[[k]] XX[[j]], {u, {-1, 1}}], XX[[k]]] === {2, Factor[t^2 XX[[j]]^2]};
	ok["(8) leading term of A_ik(X_j) in X_k: t^2 X_j^2 X_k^2/(kappa (1 - X_j^2)(1 - q X_j^2))"] =
		lead[Aw[{i, k}, XX[[j]]], XX[[k]]] === {2, Factor[t^2 XX[[j]]^2/(kap (1 - XX[[j]]^2) (1 - q XX[[j]]^2))]};
	ok["(8) leading term of the coefficient: (q^2 - 1) t^2 X_j^2 X_k^2/((1 - X_j^2)(1 - q X_j^2))"] =
		lead[co, XX[[k]]] === {2, Factor[(q^2 - 1) t^2 XX[[j]]^2/((1 - XX[[j]]^2) (1 - q XX[[j]]^2))]};
	show[StringJoin["Omega_ij in X_", ToString[k], " (i, j = ", ToString[i], ", ", ToString[j], "):"], ok];
], {k, 3}];
(* ---------- (9) the coefficients of (e) from Lemma 1.14 ---------- *)
Module[{Bi = X1 + 1/X1, Bj = X2 + 1/X2, e1, e2, e3, th = p^2/t + t/p^2, thp = p^2/t - t/p^2, el, sp, sm},
	el = Table[SymmetricPolynomial[m, Flatten@Table[t X1^u X2^v, {u, {-1, 1}}, {v, {-1, 1}}]], {m, 4}];
	sp = X1 X2 + 1/(X1 X2); sm = X1/X2 + X2/X1;
	Print["(9) prod_{u,v} (1 - t X_i^u X_j^v Y) = (1 - t s_+ Y + t^2 Y^2)(1 - t s_- Y + t^2 Y^2); s_+ + s_- = O O'; s_+ s_- = O^2 + O'^2 - 4: ",
		{z[Product[1 - t X1^u X2^v Y, {u, {-1, 1}}, {v, {-1, 1}}] - (1 - t sp Y + t^2 Y^2) (1 - t sm Y + t^2 Y^2)], z[sp + sm - Bi Bj],
			z[sp sm - (Bi^2 + Bj^2 - 4)]}];
	Print["(9) e_1..e_4 of {t X_i^(+-1) X_j^(+-1)}: t O O', t^2 (O^2 + O'^2 - 2), t^3 O O', t^4 = q kappa^2: ",
		{z[el[[1]] - t Bi Bj], z[el[[2]] - t^2 (Bi^2 + Bj^2 - 2)], z[el[[3]] - t^3 Bi Bj], z[el[[4]] - t^4], z[t^4 - q kap^2]}];
	e1 = t Bi Bj; e2 = t^2 (Bi^2 + Bj^2 - 2); e3 = t^3 Bi Bj;
	Print["(9) eps^2 [2]^2 = (q - 1/q)^2: ", z[ep^2 br^2 - (q - 1/q)^2],
		"; kappa^-1 (e1 + e3/q) = theta O O': ", z[(e1 + e3/q)/kap - th Bi Bj],
		"; q^(-1/2) (e1 + kappa^-2 e3) = theta O O': ", z[p^-2 (e1 + e3/kap^2) - th Bi Bj],
		"; q^(-1/2) kappa^-1 (e2 + q + kappa^2) = O^2 + O'^2 - 2 + q/t^2 + t^2/q = O^2 + O'^2 + theta'^2: ",
		z[p^-2 (e2 + q + kap^2)/kap - (Bi^2 + Bj^2 - 2 + q/t^2 + t^2/q)] && z[p^-2 (e2 + q + kap^2)/kap - (Bi^2 + Bj^2 + thp^2)]];
];
(* ---------- (10) the abstract torus algebra; letters 1 = O_B, 2 = O_A, 3 = c; normal words O_B^i O_A^j c^k ---------- *)
Module[{rule, cl, ad, scl, ml, nfw, nf, applyAt, mk, Om, sig, subst, is0},
	rule[{2, 1}] = {{{1, 2}, p^2}, {{3}, -p ep}};
	rule[{3, 2}] = {{{2, 3}, p^2}, {{1}, -p ep}};
	rule[{3, 1}] = {{{1, 3}, p^-2}, {{2}, ep/p}};
	cl[as_] := Select[Together /@ as, # =!= 0 &];
	ad[] := <||>;
	ad[xs__] := cl[Merge[{xs}, Total]];
	scl[c_, x_] := cl[c # & /@ x];
	ml[xs__] := Fold[Function[{u, v}, cl[Merge[Flatten@KeyValueMap[Function[{w1, c1}, KeyValueMap[Function[{w2, c2}, <|Join[w1, w2] -> c1 c2|>], v]], u], Total]]], {xs}];
	applyAt[w_, i_] := ad @@ (<|Join[w[[;; i - 1]], #[[1]], w[[i + 2 ;;]]] -> #[[2]]|> & /@ rule[w[[i ;; i + 1]]]);
	nfw[w_] := nfw[w] = Module[{i = SelectFirst[Range[Length[w] - 1], w[[#]] > w[[# + 1]] &]},
		If[MissingQ[i], <|w -> 1|>, nf[applyAt[w, i]]]];
	nf[x_] := ad @@ KeyValueMap[Function[{w, c}, scl[c, nfw[w]]], x];
	is0[x_] := nf[x] === <||>;
	mk[w_] := <|w -> 1|>;
	Om = ad[scl[-p, mk[{1, 2, 3}]], scl[p^2, mk[{1, 1}]], scl[p^-2, mk[{2, 2}]], scl[p^2, mk[{3, 3}]]];
	Print["(10) (i) O_B O_A c - O_A c O_B = q^(-1/4) eps (c^2 - O_A^2): ",
		is0[ad[mk[{1, 2, 3}], scl[-1, mk[{2, 3, 1}]], scl[-ep/p, mk[{3, 3}]], scl[ep/p, mk[{2, 2}]]]]];
	Print["(10) (ii) q^(1/2) O_B O_A^2 - q^(-1/2) O_A^2 O_B = eps (q^(-1/4) O_A c + q^(1/4) c O_A): ",
		is0[ad[scl[p^2, mk[{1, 2, 2}]], scl[-p^-2, mk[{2, 2, 1}]], scl[-ep/p, mk[{2, 3}]], scl[-ep p, mk[{3, 2}]]]]];
	Print["(10) (iii) q^(1/2) c^2 O_B - q^(-1/2) O_B c^2 = eps (q^(-1/4) O_A c + q^(1/4) c O_A): ",
		is0[ad[scl[p^2, mk[{3, 3, 1}]], scl[-p^-2, mk[{1, 3, 3}]], scl[-ep/p, mk[{2, 3}]], scl[-ep p, mk[{3, 2}]]]]];
	Print["(10) q^(-1/2) + eps = q^(1/2), q^(1/2) - eps = q^(-1/2): ", {z[p^-2 + ep - p^2], z[p^2 - ep - p^-2]}];
	sig = {mk[{2}], mk[{3}], mk[{1}]};
	subst[x_, img_] := ad @@ KeyValueMap[Function[{w, c}, scl[c, ml[mk[{}], Sequence @@ img[[w]]]]], x];
	Print["(10) sigma(Omega) = Omega: ", is0[ad[subst[Om, sig], scl[-1, Om]]],
		"; [O_B, Omega], [O_A, Omega], [c, Omega] = 0: ", Table[is0[ad[ml[mk[{g}], Om], scl[-1, ml[Om, mk[{g}]]]]], {g, 3}]];
	Print["(12) control, (i) with q^(1/4) in place of q^(-1/4) (must be False): ",
		is0[ad[mk[{1, 2, 3}], scl[-1, mk[{2, 3, 1}]], scl[-ep p, mk[{3, 3}]], scl[ep p, mk[{2, 2}]]]]];
];
(* ---------- (11) genus one in the variable X1 (Proposition 1.8(a),(b)) ---------- *)
Module[{A, B, c, Om, x = X1, f},
	f[a_, v_] := (t v^a - v^-a/t)/(v^a - v^-a);
	A = clean@<|{1/2, 0, 0} -> f[1, x], {-1/2, 0, 0} -> f[-1, x]|>;
	B = chi[1];
	c = sc[1/ep, add[sc[p, mul[B, A]], sc[-1/p, mul[A, B]]]];
	Om = add[sc[-p, mulN[B, A, c]], sc[p^2, mul[B, B]], sc[p^-2, mul[A, A]], sc[p^2, mul[c, c]]];
	Print["(11) genus one: c = q^(-1/4) sum_a f_a X^-a delta^a: ", iszero[add[c, sc[-1/p, <|{1/2, 0, 0} -> f[1, x]/x, {-1/2, 0, 0} -> f[-1, x] x|>]]],
		"; (q^(-1/2) - q^(1/2) X^(2a)) f_a(X) f_-a(q^(a/2) X) = X^a (omega - [2] - q^(1/2) X^(2a) - q^(-1/2) X^(-2a))/(X^a - X^-a): ",
		And @@ Table[z[(p^-2 - p^2 x^(2 a)) f[a, x] f[-a, p^(2 a) x] - x^a (om - br - p^2 x^(2 a) - p^-2 x^(-2 a))/(x^a - x^-a)], {a, {-1, 1}}],
		"; omega - [2] = q^(-1/2) t^2 + q^(1/2)/t^2: ", z[om - br - (t^2/p^2 + p^2/t^2)],
		"; Omega is multiplication by omega on K(X): ", iszero[add[Om, sc[-om, one]]],
		"; cubic relations as operators on K(X): ", {iszero[add[sc[-ep^2, B], sc[-1, mulN[A, A, B]], sc[br, mulN[A, B, A]], sc[-1, mulN[B, A, A]]]],
			iszero[add[sc[-ep^2, A], sc[-1, mulN[B, B, A]], sc[br, mulN[B, A, B]], sc[-1, mulN[A, B, B]]]]}];
];
(* ---------- (12) controls: perturbed identities, each must print False ---------- *)
Module[{A, B, c, Om, Ap, x = X2, y = X3},
	{A, B, c, Om} = cas[1, 2];
	Ap[a_] := KeySelect[A, #[[2]] == a/2 &];
	Print["(12) control, (star) with X_j^(-2a) in place of X_j^(2a): ",
		iszero[add[Om, sc[-p^2, mul[B, B]], sc[-1, add @@ Table[mul[fn[p^-2 - p^2 x^(-2 a)], mul[Ap[a], Ap[-a]]], {a, {-1, 1}}]]]]];
	Print["(12) control, key identity with X_j^-a/(X_j^a - X_j^-a) in place of X_j^a/(X_j^a - X_j^-a): ",
		iszero[add[mul[fn[p^-2 - p^2 x^2], mul[Ap[1], Ap[-1]]], sc[-1, mul[fn[x^-1/(x - x^-1)], add[Lop[3], fn[-p^2 x^2 - p^-2 x^-2]]]]]]];
	Print["(12) control, Omega = L_{12} + [2] + kappa - 1/kappa: ",
		iszero[add[Om, sc[-1, Lop[3]], sc[-br, one], sc[-(kap - 1/kap), one]]]];
	Print["(12) control, (d) leading term with q - 1 in place of q^2 - 1: ",
		lead[comm[Om, Last[cas[1, 3]]][unit[2] + unit[3]], X3] === {2, Factor[(q - 1) t^2 x^2/((1 - x^2) (1 - q x^2))]}];
];
], 2*10^9, Print["MEMORY LIMIT HIT"]], 600, Print["TIME LIMIT HIT"]];
