(* certificates.wl -- exact membership certificates for glued-daha.tex, the presentation theorem of section 3.5.3.

	Setting. The free algebra on six letters a1,a2,a3 = O_{A_1},O_{A_2},O_{A_3} and x1,x2,x3 = O_{B_23},O_{B_13},O_{B_12}
	(x_k = X_k + 1/X_k; letters 0..5 as in code/presentation/gl.py), modulo the nine commutations R1-R3
	(a_i a_j, x_i x_j, a_k x_k). Modulo R1-R3 a word is replaced by the lexicographically least word equal to it (nf below),
	so a polynomial modulo R1-R3 is an Association trace -> coefficient. Coefficients are rational functions of
	p = q^(1/4) and t (the t of the paper), handled exactly (Together).

	Certificate. For a target r and named relations s: a list of terms (u, s, v), u and v words. The script solves
	r = Sum_l c_l u_l s_l v_l exactly for the c_l in Q(p,t) and then checks the identity trace by trace. The terms (not the
	coefficients) come from a search modulo a prime, code/presentation/certs.py, which writes them to
	data/presentation/arth/cert_supports_s5.json; nothing proved here depends on how they were found. The terms of a
	certificate are linearly independent modulo the prime, so the c_l are unique; they are compared with the values of that
	search (a consistency check, not part of the proof).

	Relations are transcribed from glued-daha.tex (R4, R5, R6 of Section 3.5; R7 = Omega_{i,ik} - Omega_{j,jk} with the Casimir
	of Section 3.2; S = the first relation of Theorem 3.1(e)) and from gl.py (R8, D_6 orbit form, = glued-daha.tex,
	subsubsection sssec:rels); Arthamonov's relations (glued-daha.tex, Appendix A) from code/presentation/arth_rels.json (his Def. 1 and (5c), written in the six
	letters by substituting O_{i,i+1} = [O_i,O_{i+1}]_q and the first expression of (5c); coefficients sum n p^a t^b).

	Also checked here (PART = small): the identities displayed in glued-daha.tex (the six t-dependent entries of Table 1 as R6
	plus tori, the (5c) equalities as R5, R5b_1 from R6, R7 for the pair (1,2) from R4 and R6), with two controls that must fail;
	and the S_3 symmetry permuting the indices, which carries the certificate of R8 (containing S_12) to S_13 and S_23.

	usage (from the repository root):
		wolframscript -file code/presentation/certificates.wl small > data/presentation/certificates_small_out.txt   (4 s, 80 MB)
		wolframscript -file code/presentation/certificates.wl R8 > data/presentation/certificates_R8_out.txt         (200 s, 160 MB)
	PART = small (every certificate with at most 60 terms, and the checks above) or a comma-separated list of certificate
	names; the exact coefficients are written to data/presentation/certificates_PART.m. Arguments 3, 4 (optional): supports file,
	output file. Not built: (8b) (see glued-daha.tex), and S_1, S_2 directly (> 600 s each; they follow from R8 by S_3). *)
SetOptions[$Output, FormatType -> InputForm, PageWidth -> Infinity];
$HistoryLength = 0;
here = DirectoryName[$InputFileName];
part = If[Length[$ScriptCommandLine] >= 2, $ScriptCommandLine[[2]], "small"];
suppFile = If[Length[$ScriptCommandLine] >= 3, $ScriptCommandLine[[3]],
	FileNameJoin[{here, "..", "..", "data", "presentation", "arth", "cert_supports_s5.json"}]];
outFile = If[Length[$ScriptCommandLine] >= 4, $ScriptCommandLine[[4]],
	FileNameJoin[{here, "..", "..", "data", "presentation", "certificates_" <> StringReplace[part, "," -> "+"] <> ".m"}]];
arthFile = FileNameJoin[{here, "arth_rels.json"}];

res = TimeConstrained[MemoryConstrained[Module[{},

(* ---------- trace normal form: letters 0,1,2 = a_k, 3,4,5 = x_k; a_i a_j, x_i x_j, a_k x_k commute ---------- *)
commQ[g_, h_] := g == h || (g < 3 && h < 3) || (g >= 3 && h >= 3) || Abs[g - h] == 3;
(* greedy: the next letter is the least one that commutes with everything before it *)
nf[w_List] := nf[w] = Module[{rest = w, out = {}, best, n},
	While[rest =!= {},
		best = 0;
		Do[If[AllTrue[rest[[;; n - 1]], commQ[#, rest[[n]]] &] && (best == 0 || rest[[n]] < rest[[best]]), best = n], {n, Length[rest]}];
		AppendTo[out, rest[[best]]]; rest = Delete[rest, best]];
	out];

(* ---------- polynomials modulo R1-R3: Association trace -> coefficient ---------- *)
clean[a_] := Select[Together /@ a, # =!= 0 &];
padd[ps___] := clean@Merge[{ps}, Total];
psc[c_, a_] := clean[c # & /@ a];
pmul2[a_, b_] := clean@Merge[Flatten@Table[nf[Join[ka, kb]] -> a[ka] b[kb], {ka, Keys[a]}, {kb, Keys[b]}], Total];
pmul[ps__] := Fold[pmul2, {ps}];
pw[c_, w_List] := <|nf[w] -> c|>;
lt[g_] := <|{g} -> 1|>;
one = <|{} -> 1|>;
(* u s v for words u, v *)
ctx[u_, s_, v_] := clean@Merge[KeyValueMap[nf[Join[u, #1, v]] -> #2 &, s], Total];

(* ---------- scalars: p = q^(1/4); eps = q^(1/2) - q^(-1/2), [2], [3], theta, theta' ---------- *)
eps = p^2 - p^-2; br2 = p^2 + p^-2; br3 = p^4 + 1 + p^-4; th = p^2/t + t/p^2; thp = p^2/t - t/p^2;
qq = p^4 + p^-4; qmqi2 = (p^4 - p^-4)^2; c3 = p^6 + p^-6; kK = (t + 1/t) (t/p^4 + p^4/t);
aL[k_] := k - 1; xL[k_] := k + 2;
other[k_] := Complement[{1, 2, 3}, {k}];

(* ---------- the relations (names and order as in gl.py) ---------- *)
rel = <||>;
(* R4: the two cubic relations of each of the six tori (a_k, x_i), i != k *)
Module[{n = 0}, Do[Module[{a = aL[k], x = xL[i]},
	rel["R4_" <> ToString[n++]] = padd[pw[1, {a, a, x}], pw[-br2, {a, x, a}], pw[1, {x, a, a}], pw[eps^2, {x}]];
	rel["R4_" <> ToString[n++]] = padd[pw[1, {x, x, a}], pw[-br2, {x, a, x}], pw[1, {a, x, x}], pw[eps^2, {a}]]],
	{k, 3}, {i, other[k]}]];
Do[Module[{i, j, ai, aj, ak, xi, xj, xk},
	{i, j} = other[k]; {ai, aj, ak} = aL /@ {i, j, k}; {xi, xj, xk} = xL /@ {i, j, k};
	rel["R5a_" <> ToString[k]] = padd[pw[1, {ai, aj, xk}], pw[-br2, {ai, xk, aj}], pw[1, {xk, ai, aj}],
		pw[-1, {xi, xj, ak}], pw[br2, {xi, ak, xj}], pw[-1, {ak, xi, xj}]];
	rel["R5b_" <> ToString[k]] = padd[pw[1, {ai, xk, aj}], pw[-1, {aj, xk, ai}], pw[-1, {xi, ak, xj}], pw[1, {xj, ak, xi}]];
	rel["R6a_" <> ToString[k]] = padd[pw[1, {aj, xk, ai, xk}], pw[-br2, {xk, ai, aj, xk}], pw[1, {xk, ai, xk, aj}],
		pw[eps^2 br2, {ai, aj}], pw[-eps^2 th, {ak}]];
	rel["R6b_" <> ToString[k]] = padd[pw[1, {xj, ak, xi, ak}], pw[-br2, {ak, xi, xj, ak}], pw[1, {ak, xi, ak, xj}],
		pw[eps^2 br2, {xi, xj}], pw[-eps^2 th, {xk}]]], {k, 3}];
(* Casimir of the intersecting pair (a_l, x_i), glued-daha.tex Section 3.2 *)
casimir[l_, i_] := Module[{a = lt[aL[l]], b = lt[xL[i]], c},
	c = psc[1/eps, padd[psc[p, pmul[b, a]], psc[-1/p, pmul[a, b]]]];
	padd[psc[-p, pmul[b, a, c]], psc[p^2, pmul[b, b]], psc[p^-2, pmul[a, a]], psc[p^2, pmul[c, c]]]];
pairs = {{1, 2}, {1, 3}, {2, 3}};
Do[Module[{i, j, k, Lij, xi, xj, xk},
	{i, j} = pairs[[n]]; k = First[other[i] \[Intersection] other[j]];
	rel["R7_" <> ToString[n - 1]] = padd[casimir[i, j], psc[-1, casimir[j, i]]];
	Lij = padd[casimir[i, j], psc[-br2, one]];
	{xi, xj, xk} = lt /@ (xL /@ {i, j, k});
	rel["S_" <> ToString[n - 1]] = padd[pmul[xk, xk, Lij], psc[-qq, pmul[xk, Lij, xk]], pmul[Lij, xk, xk], psc[qmqi2, Lij],
		psc[eps^2 th, pmul[xi, xj, xk]], psc[-eps^2 br2, padd[pmul[xi, xi], pmul[xj, xj], psc[thp^2, one]]]]], {n, 3}];
(* R8: D_6 orbits of seven words, as in gl.py; rho: a1->x2->a3->x1->a2->x3->a1, sigma: 1<->2 *)
rho = <|0 -> 4, 4 -> 2, 2 -> 3, 3 -> 1, 1 -> 5, 5 -> 0|>; sig = <|0 -> 1, 1 -> 0, 2 -> 2, 3 -> 4, 4 -> 3, 5 -> 5|>;
d6 = FixedPoint[Union[#, Flatten[Table[h /@ g, {g, #}, {h, {rho, sig}}], 1]] &, {Range[0, 5]}];
If[Length[d6] =!= 12, Print["D6 has ", Length[d6], " elements"]; Abort[]];
orbit[w_] := Union[Table[nf[g[[# + 1]] & /@ w], {g, d6}]];
fam8 = {{6 br3, {0, 1, 2, 3, 4, 5}}, {-br2^3, {0, 1, 3, 2, 4, 5}}, {3, {0, 4, 2, 3, 1, 5}}, {c3, {0, 4, 2, 3, 5, 1}},
	{3 br3 eps^2, {0, 0, 4, 4}}, {-eps^2 (2 c3 + 3 br2), {0, 4, 0, 4}}, {6 br3 eps^4, {0, 0}}};
rel["R8"] = padd[Sequence @@ Flatten[Table[pw[f[[1]], w], {f, fam8}, {w, orbit[f[[2]]]}]], pw[-12 eps^4 kK, {}]];
Print["relations (number of traces): ", StringRiffle[KeyValueMap[#1 <> "(" <> ToString[Length[#2]] <> ")" &, rel], " "]];

(* ---------- Arthamonov's relations, six-letter form ---------- *)
arth = Association[Module[{r = #}, r["name"] -> padd @@ (pw[Total[(#[[1]] p^#[[2]] t^#[[3]]) & /@ #[[2]]], #[[1]]] & /@ r["terms"])] & /@
	Import[arthFile, "RawJSON"]];
Print["Arthamonov's relations: ", Length[arth], "; zero modulo R1-R3 (exactly): ", Count[Values[arth], <||>]];

(* ---------- exact solution on a given support ---------- *)
(* polys: the vectors u_l s_l v_l; tg: the target. LinearSolve over Q(p,t) on all traces that occur. *)
solve[polys_, tg_] := Module[{m = Length[polys], keys, pos, mat, rhs},
	keys = Union[Keys[tg], Flatten[Keys /@ polys, 1]];
	pos = AssociationThread[keys, Range[Length[keys]]];
	mat = SparseArray[Flatten[Table[{pos[w0], l0} -> polys[[l0]][w0], {l0, m}, {w0, Keys[polys[[l0]]]}], 1], {Length[keys], m}];
	rhs = Lookup[tg, Key[#], 0] & /@ keys;
	Together /@ LinearSolve[mat, rhs]];
(* exact check of tg = Sum_l c_l polys_l, trace by trace *)
residual[polys_, tg_, cs_] := Module[{terms},
	terms = Merge[Join[{tg}, MapThread[Function[{c, pl}, (-c # &) /@ pl], {cs, polys}]], Identity];
	Select[Keys[terms], Together[Total[terms[#]]] =!= 0 &]];

(* ---------- run ---------- *)
supp = Import[suppFile, "RawJSON"];
{u0, t0, P} = {supp["u"], supp["t"], supp["P"]};
modp[c_] := Module[{e = Together[c]}, Mod[Mod[Numerator[e] /. {p -> u0, t -> t0}, P] PowerMod[Mod[Denominator[e] /. {p -> u0, t -> t0}, P], -1, P], P]];
target[{"rel", n_}] := rel[n];
target[{"arth", n_}] := arth[n];
certs = Select[supp["certs"], If[part === "small", Length[#["terms"]] <= 60, MemberQ[StringSplit[part, ","], #["name"]]] &];
out = {};
okAll = True;
Do[Module[{tg = target[cert["target"]], polys, cs, bad, tm, tv, agree},
	polys = ctx[#[[1]], rel[#[[2]]], #[[3]]] & /@ cert["terms"];
	{tm, cs} = AbsoluteTiming[solve[polys, tg]];
	{tv, bad} = AbsoluteTiming[residual[polys, tg, cs]];
	agree = modp /@ cs === (Mod[#[[4]], P] & /@ cert["terms"]);
	okAll = okAll && bad === {};
	Print[cert["name"], ": ", Length[cs], " terms, solved in ", Round[tm, 0.1],
		" s, checked in ", Round[tv, 0.1], " s; identity exact: ", bad === {}, "; coefficients agree with the mod-p search: ", agree,
		"; relations used: ", StringRiffle[Union[#[[2]] & /@ cert["terms"]], ","]];
	(* the sphere relation: R8 = (12 eps^2/[2]) S_0 + (terms from R4-R7), i.e. 12 eps^2 S_12 - [2] R8 in (R1-R7)_{<=6} *)
	MapThread[If[#1[[2]] === "S_0", Print["    term ", #1[[1]], " S_0 ", #1[[3]], ": coefficient ", Factor[#2],
		"; equals 12 eps^2/[2]: ", Together[#2 - 12 eps^2/br2] === 0]] &, {cert["terms"], cs}];
	AppendTo[out, {cert["name"], cert["target"], MapThread[{#1[[1]], #1[[2]], #1[[3]], Factor[#2]} &, {cert["terms"], cs}]}]],
	{cert, certs}];
Put[out, outFile];
Print["all ", Length[certs], " identities exact: ", okAll, "; certificates written to ", outFile];

(* ---------- the t-dependent entries of Table 1 and the equalities (5c), as printed ---------- *)
(* [O_J,O_K]_{q^j} - s X for the entry (s i | X), j = s i, bracket (6) [A,B]_{q^j} = (q^(j/4) A B - q^(-j/4) B A)/eps;
	O_1..O_6 = a1, x3, a2, x1, a3, x2; O_{i,i+1} = [O_i,O_{i+1}]_q; O_{123} = [O_12,O_3]_q etc. (first expression of (5c)) *)
If[part === "small", Module[{o6 = <||>, qbr, printed, wname},
	qbr[a_, b_, j_] := psc[1/eps, padd[psc[p^j, pmul[a, b]], psc[-p^-j, pmul[b, a]]]];
	MapThread[(o6[#1] = lt[#2]) &, {Range[6], {0, 5, 1, 3, 2, 4}}];
	Do[o6[10 i + Mod[i, 6] + 1] = qbr[o6[i], o6[Mod[i, 6] + 1], 1], {i, 6}];
	o6[123] = qbr[o6[12], o6[3], 1]; o6[234] = qbr[o6[23], o6[4], 1]; o6[345] = qbr[o6[34], o6[5], 1];
	(* entry (s 2 | [2] O_a O_b - theta O_c):  [O_J,O_K]_{q^(2s)} - s([2] O_a O_b - theta O_c) *)
	printed = <|
		"T(23,12)" -> padd[qbr[o6[23], o6[12], 2], psc[-br2, pmul[o6[1], o6[3]]], psc[th, o6[5]]],
		"T(34,23)" -> padd[qbr[o6[34], o6[23], 2], psc[-br2, pmul[o6[2], o6[4]]], psc[th, o6[6]]],
		"T(45,34)" -> padd[qbr[o6[45], o6[34], 2], psc[-br2, pmul[o6[3], o6[5]]], psc[th, o6[1]]],
		"T(56,45)" -> padd[qbr[o6[56], o6[45], 2], psc[-br2, pmul[o6[4], o6[6]]], psc[th, o6[2]]],
		"T(61,12)" -> padd[qbr[o6[61], o6[12], -2], psc[br2, pmul[o6[2], o6[6]]], psc[-th, o6[4]]],
		"T(61,56)" -> padd[qbr[o6[61], o6[56], 2], psc[-br2, pmul[o6[1], o6[5]]], psc[th, o6[3]]],
		"E123" -> padd[qbr[o6[12], o6[3], 1], psc[-1, qbr[o6[45], o6[6], 1]]],
		"E234" -> padd[qbr[o6[23], o6[4], 1], psc[-1, qbr[o6[56], o6[1], 1]]],
		"E345" -> padd[qbr[o6[34], o6[5], 1], psc[-1, qbr[o6[61], o6[2], 1]]]|>;
	wname[w_] := If[w === {}, "1", StringRiffle[{"a1", "a2", "a3", "x1", "x2", "x3"}[[# + 1]] & /@ w, "."]];
	Print["\nAs printed (O_{i,i+1}, O_{i,i+1,i+2} substituted), each relation = Sum c u s v; terms u | s | v | c:"];
	KeyValueMap[Function[{nm, tg}, Module[{cert, polys, cs},
		cert = SelectFirst[supp["certs"], #["name"] == "A:" <> nm &];
		polys = ctx[#[[1]], rel[#[[2]]], #[[3]]] & /@ cert["terms"];
		cs = solve[polys, tg];
		Print[nm, ": identity exact: ", residual[polys, tg, cs] === {}];
		MapThread[Print["    ", wname[#1[[1]]], " | ", #1[[2]], " | ", wname[#1[[3]]], " | ", Factor[#2]] &, {cert["terms"], cs}]]],
		printed];

	(* the identities displayed in glued-daha.tex, checked directly (no solving): cub[A,B] = A^2 B - [2] A B A + B A^2 + eps^2 B
		is the relation (eq:cubic) of the torus <A,B> with A squared; qb2[A,B] = [A,B]_{q^2} *)
	Module[{cub, qb2, w, R, O, disp, a1 = lt[0], a2 = lt[1], x1 = lt[3], x2 = lt[4], x3 = lt[5]},
		cub[A_, B_] := padd[pmul[A, A, B], psc[-br2, pmul[A, B, A]], pmul[B, A, A], psc[eps^2, B]];
		qb2[A_, B_] := qbr[A, B, 2];
		O = o6; R[i_, j_] := cub[O[i], O[j]];
		w[ps__] := pmul[ps];
		disp = <|
			"E123 = -eps^-2 (R5a_3 + q^(-1/2) R5b_3)" -> {printed["E123"], psc[-eps^-2, padd[rel["R5a_3"], psc[p^-2, rel["R5b_3"]]]]},
			"E234 = eps^-2 (R5a_2 + q^(1/2) R5b_2)" -> {printed["E234"], psc[eps^-2, padd[rel["R5a_2"], psc[p^2, rel["R5b_2"]]]]},
			"E345 = -eps^-2 (R5a_1 + q^(-1/2) R5b_1)" -> {printed["E345"], psc[-eps^-2, padd[rel["R5a_1"], psc[p^-2, rel["R5b_1"]]]]},
			"T_1 = [O23,O12]_{q^2} - [2] O1 O3 + theta O5" -> {printed["T(23,12)"],
				padd[psc[-eps^-2, rel["R6a_3"]], psc[eps^-2/br2, padd[qb2[R[2, 3], O[1]], psc[-1, qb2[R[2, 1], O[3]]]]]]},
			"T_2 = [O34,O23]_{q^2} - [2] O2 O4 + theta O6" -> {printed["T(34,23)"],
				padd[psc[-eps^-2, rel["R6b_2"]], psc[eps^-2/br2, padd[qb2[O[4], R[3, 2]], psc[-1, qb2[O[2], R[3, 4]]]]]]},
			"T_3 = [O45,O34]_{q^2} - [2] O3 O5 + theta O1" -> {printed["T(45,34)"],
				padd[psc[-eps^-2, rel["R6a_1"]], psc[eps^-2/br2, padd[qb2[R[4, 5], O[3]], psc[-1, qb2[R[4, 3], O[5]]]]]]},
			"T_4 = [O56,O45]_{q^2} - [2] O4 O6 + theta O2" -> {printed["T(56,45)"],
				padd[psc[-eps^-2, rel["R6b_3"]], psc[eps^-2/br2, padd[qb2[R[5, 6], O[4]], psc[-1, qb2[R[5, 4], O[6]]]]]]},
			"T_5 = [O61,O56]_{q^2} - [2] O5 O1 + theta O3" -> {printed["T(61,56)"],
				padd[psc[-eps^-2, rel["R6a_2"]], psc[eps^-2/br2, padd[qb2[O[1], R[6, 5]], psc[-1, qb2[O[5], R[6, 1]]]]]]},
			"T_6 = [O12,O61]_{q^2} - [2] O6 O2 + theta O4 = -T(61,12)" -> {psc[-1, printed["T(61,12)"]],
				padd[psc[-eps^-2, rel["R6b_1"]], psc[eps^-2/br2, padd[qb2[R[1, 2], O[6]], psc[-1, qb2[R[1, 6], O[2]]]]]]},
			"R5b_1 = (eps^2 theta)^-1 (R6b_2 a1 x3 - x3 a1 R6b_2 + R6a_3 x1 a2 - a2 x1 R6a_3)" -> {rel["R5b_1"],
				psc[1/(eps^2 th), padd[w[rel["R6b_2"], a1, x3], psc[-1, w[x3, a1, rel["R6b_2"]]], w[rel["R6a_3"], x1, a2], psc[-1, w[a2, x1, rel["R6a_3"]]]]]},
			"R7_0 = Omega_{1,13} - Omega_{2,23} (twelve terms, R4 and R6a)" -> {rel["R7_0"],
				padd[psc[p^2/eps^2, padd[w[x2, cub[a1, x2]], psc[-1, w[cub[x2, a1], a1]], psc[-1, w[x1, cub[a2, x1]]], w[cub[x1, a2], a2]]],
					psc[br2/(eps^2 th), padd[w[rel["R6a_2"], a2], psc[-1, w[rel["R6a_1"], a1]]]],
					psc[1/(eps^4 th), padd[psc[-1, w[rel["R6a_1"], x2, a1, x2]], psc[br2, w[x2, rel["R6a_1"], a1, x2]], psc[-1, w[x2, a1, x2, rel["R6a_1"]]],
						w[rel["R6a_2"], x1, a2, x1], psc[-br2, w[x1, rel["R6a_2"], a2, x1]], w[x1, a2, x1, rel["R6a_2"]]]]]},
			(* controls: must come out False *)
			"control (must be False): T_1 with the correction terms in the order of T_2" -> {printed["T(23,12)"],
				padd[psc[-eps^-2, rel["R6a_3"]], psc[eps^-2/br2, padd[qb2[O[3], R[2, 1]], psc[-1, qb2[O[1], R[2, 3]]]]]]},
			"control (must be False): R5b_1 without its last term" -> {rel["R5b_1"],
				psc[1/(eps^2 th), padd[w[rel["R6b_2"], a1, x3], psc[-1, w[x3, a1, rel["R6b_2"]]], w[rel["R6a_3"], x1, a2]]]}|>;
		Print["\nDisplayed identities (glued-daha.tex), checked exactly modulo R1-R3:"];
		KeyValueMap[Print["  ", #1, ": ", padd[#2[[1]], psc[-1, #2[[2]]]] === <||>] &, disp]];

	(* ---------- the S_3 symmetry permuting the indices 1,2,3 (both a_k and x_k) ---------- *)
	(* R5, R6 with the order of i, j reversed (gl.py takes i < j):  R5a(j,i) = R5a(i,j) + [2] R5b(i,j), R5b(j,i) = -R5b(i,j),
		R6a(j,i) = R6a(i,j) + [R5b(i,j), x_k], R6b(j,i) = R6b(i,j) - [R5b(i,j), a_k]; so the S_3 image of any of R1-R7 lies in the
		ideal of R1-R7. S_3 fixes R8 (a D_6 orbit sum) and maps S_0 = S_12 to S_13 = S_1, S_23 = S_2. *)
	Module[{act, comm, s23, s123, eqQ, inR4, inR7, both},
		act[perm_, pl_] := padd @@ KeyValueMap[pw[#2, perm /@ #1] &, pl];
		comm[A_, B_] := padd[pmul[A, B], psc[-1, pmul[B, A]]];
		Print["\nS_3 symmetry, checked exactly modulo R1-R3:"];
		Do[Module[{i, j, ai, aj, ak, xi, xj, xk, sw, r5a, r5b, r6a, r6b},
			{i, j} = other[k]; {ai, aj, ak} = aL /@ {i, j, k}; {xi, xj, xk} = xL /@ {i, j, k};
			(* the relations with i, j exchanged: swap the letters a_i <-> a_j, x_i <-> x_j *)
			sw = <|ai -> aj, aj -> ai, xi -> xj, xj -> xi, ak -> ak, xk -> xk|>;
			{r5a, r5b, r6a, r6b} = act[sw, rel[# <> ToString[k]]] & /@ {"R5a_", "R5b_", "R6a_", "R6b_"};
			Print["  k=", k, ": R5a(j,i) = R5a + [2] R5b: ", padd[r5a, psc[-1, rel["R5a_" <> ToString[k]]], psc[-br2, rel["R5b_" <> ToString[k]]]] === <||>,
				"; R5b(j,i) = -R5b: ", padd[r5b, rel["R5b_" <> ToString[k]]] === <||>,
				"; R6a(j,i) = R6a + [R5b, x_k]: ", padd[r6a, psc[-1, rel["R6a_" <> ToString[k]]], psc[-1, comm[rel["R5b_" <> ToString[k]], lt[xk]]]] === <||>,
				"; R6b(j,i) = R6b - [R5b, a_k]: ", padd[r6b, psc[-1, rel["R6b_" <> ToString[k]]], comm[rel["R5b_" <> ToString[k]], lt[ak]]] === <||>]],
			{k, 3}];
		s23 = <|0 -> 0, 1 -> 2, 2 -> 1, 3 -> 3, 4 -> 5, 5 -> 4|>;     (* indices 2 <-> 3 *)
		s123 = <|0 -> 1, 1 -> 2, 2 -> 0, 3 -> 4, 4 -> 5, 5 -> 3|>;    (* indices 1 -> 2 -> 3 -> 1 *)
		(* equality of polynomials independent of the order of keys *)
		eqQ[f_, g_] := padd[f, psc[-1, g]] === <||>;
		inR4[pl_] := AnyTrue[Table[rel["R4_" <> ToString[n]], {n, 0, 11}], eqQ[#, pl] &];
		inR7[pl_] := AnyTrue[Flatten[Table[psc[s, rel["R7_" <> ToString[n]]], {n, 0, 2}, {s, {1, -1}}], 1], eqQ[#, pl] &];
		(* the R5, R6 with either order of i, j *)
		both = Flatten[Table[Module[{i2, j2}, {i2, j2} = other[m];
			{rel[nm <> ToString[m]], act[<|aL[i2] -> aL[j2], aL[j2] -> aL[i2], xL[i2] -> xL[j2], xL[j2] -> xL[i2], aL[m] -> aL[m], xL[m] -> xL[m]|>,
				rel[nm <> ToString[m]]]}], {nm, {"R5a_", "R5b_", "R6a_", "R6b_"}}, {m, 3}], 2];
		Do[Print["  ", First[pr], ": R8 fixed: ", eqQ[act[Last[pr], rel["R8"]], rel["R8"]],
			"; S_0 goes to ", First[Select[{"S_0", "S_1", "S_2"}, eqQ[act[Last[pr], rel["S_0"]], rel[#]] &], "none"],
			"; R4 to R4: ", AllTrue[Table[act[Last[pr], rel["R4_" <> ToString[n]]], {n, 0, 11}], inR4],
			"; R7 to +-R7: ", AllTrue[Table[act[Last[pr], rel["R7_" <> ToString[n]]], {n, 0, 2}], inR7],
			"; R5, R6 to R5, R6 with i<j or with i>j: ",
			AllTrue[Flatten[Table[act[Last[pr], rel[nm <> ToString[k]]], {nm, {"R5a_", "R5b_", "R6a_", "R6b_"}}, {k, 3}]],
				Function[img, AnyTrue[both, eqQ[#, img] &]]]],
			{pr, {{"indices 2<->3", s23}, {"indices 1->2->3->1", s123}}}]]]];
"done"], 2*10^9, "MEMORY LIMIT HIT"], 600, "TIME LIMIT HIT"];
Print[res, "; time ", Round[SessionTime[], 0.1], " s, peak memory ", Round[MaxMemoryUsed[]/10.^6], " MB"];
