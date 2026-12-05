(* arth_rels.m -- the defining relations of Arthamonov, arXiv:2309.01011v2,
	Definition 1, transcribed as data: all 102 entries of Table 1 (8a), the three relations below the table
	([O123,O345]_{q^2} etc., also (8a)), the q-Casimir (8b); plus the three (5c) equalities of the two expressions
	of O123, O234, O345. Substituted into the six letters, verified on the operators, exported for the Python ideal code.
	Reading of Table 1 (text after (7)): entry (s i | X) in row O_J, column O_K means [O_J,O_K]_{q^(s i)} = s X, s = +-1;
	entry 0 means O_J O_K = O_K O_J. Bracket (6): [A,B]_{q^j} = (q^(j/4) A B - q^(-j/4) B A)/(q^(1/2) - q^(-1/2)).
	Transcription variables: q, tA = his q, t; his t is t_AS = t^2 (t of the paper arXiv:2608.13278), so
	q -> p^4 (p = q^(1/4)), tA -> t^2 (sqrt(tA) = t) as in GenusTwoOperators.wl.
	(8b) as printed has no sign in front of its last two lines (the O_i^2 line and the constant); they are s6, s7 below,
	determined by verification (mode "points" solves for them) and fixed in casSigns.
	Dictionary (his (5a), Fig. 1; glued-daha.tex, the hexagon of subsection ssec:aqt):
	O1..O6 = O_{A_1}, O_{B_12}, O_{A_2}, O_{B_23}, O_{A_3}, O_{B_13} = aop[1], chi[3], aop[2], chi[1], aop[3], chi[2]
	= letters 0, 5, 1, 3, 2, 4 of code/presentation/gl.py (0,1,2 = a_1,a_2,a_3; 3,4,5 = x_1,x_2,x_3, x_k = X_k + 1/X_k).
	Six-letter form: O_{i,i+1} -> [O_i,O_{i+1}]_q (5b); O_{i,i+1,i+2} -> the FIRST expression of (5c),
	O123 -> [O12,O3]_q, O234 -> [O23,O4]_q, O345 -> [O34,O5]_q; the second one gives the relations E123, E234, E345.
	Run from the repository root:  wolframscript -file code/presentation/arth_rels.m points > scratch/out_points.txt
	Exact rationals at two points. It solves for s6, s7 and rewrites code/presentation/arth_rels.json, which
	arthamonov_compare.sing reads. 20 s.
	Or:  wolframscript -file code/presentation/arth_rels.m sym > scratch/out_sym.txt
	Exact and symbolic in X1, X2, X3, p, t, plus perturbed controls that must fail. 15 s.
	The saved outputs are data/presentation/arth/out_points.txt and out_sym.txt. *)

SetOptions[$Output, FormatType -> InputForm, PageWidth -> Infinity];
$HistoryLength = 0;
here = DirectoryName[$InputFileName];
Get[FileNameJoin[{here, "..", "GenusTwoOperators.wl"}]];
mode = If[Length[$ScriptCommandLine] >= 2, $ScriptCommandLine[[2]], "points"];

(* ===================== 1. Transcription (as printed) ===================== *)
(* tt[c, J1, J2, ...] = the term c O_J1 O_J2 ... ; labels 1..6, 12, 23, 34, 45, 56, 61, 123, 234, 345 *)
tt[c_, w___Integer] := {c, {w}};
(* the entries "2|(q+1) O_a O_b / sqrt q - O_c (q+t)/(sqrt q sqrt t)" *)
two[a_, b_, c_] := {tt[(q + 1)/q^(1/2), a, b], tt[-(q + tA)/(q^(1/2) tA^(1/2)), c]};
(* the entries "+0| O_a O_b - O_c O_d" *)
dif[{a_, b_}, {c_, d_}] := {tt[1, a, b], tt[-1, c, d]};

table1 = {
	(* rows O2..O6, columns O1..O5 *)
	ent[2, 1, -1, 1, {tt[1, 12]}],
	zer[3, 1], ent[3, 2, -1, 1, {tt[1, 23]}],
	zer[4, 1], zer[4, 2], ent[4, 3, -1, 1, {tt[1, 34]}],
	zer[5, 1], zer[5, 2], zer[5, 3], ent[5, 4, -1, 1, {tt[1, 45]}],
	ent[6, 1, 1, 1, {tt[1, 61]}], zer[6, 2], zer[6, 3], zer[6, 4], ent[6, 5, -1, 1, {tt[1, 56]}],
	(* rows O12..O61, columns O1..O6 *)
	ent[12, 1, 1, 1, {tt[1, 2]}], ent[12, 2, -1, 1, {tt[1, 1]}], ent[12, 3, 1, 1, {tt[1, 123]}], zer[12, 4], zer[12, 5], ent[12, 6, -1, 1, {tt[1, 345]}],
	ent[23, 1, -1, 1, {tt[1, 123]}], ent[23, 2, 1, 1, {tt[1, 3]}], ent[23, 3, -1, 1, {tt[1, 2]}], ent[23, 4, 1, 1, {tt[1, 234]}], zer[23, 5], zer[23, 6],
	zer[34, 1], ent[34, 2, -1, 1, {tt[1, 234]}], ent[34, 3, 1, 1, {tt[1, 4]}], ent[34, 4, -1, 1, {tt[1, 3]}], ent[34, 5, 1, 1, {tt[1, 345]}], zer[34, 6],
	zer[45, 1], zer[45, 2], ent[45, 3, -1, 1, {tt[1, 345]}], ent[45, 4, 1, 1, {tt[1, 5]}], ent[45, 5, -1, 1, {tt[1, 4]}], ent[45, 6, 1, 1, {tt[1, 123]}],
	ent[56, 1, 1, 1, {tt[1, 234]}], zer[56, 2], zer[56, 3], ent[56, 4, -1, 1, {tt[1, 123]}], ent[56, 5, 1, 1, {tt[1, 6]}], ent[56, 6, -1, 1, {tt[1, 5]}],
	ent[61, 1, -1, 1, {tt[1, 6]}], ent[61, 2, 1, 1, {tt[1, 345]}], zer[61, 3], zer[61, 4], ent[61, 5, -1, 1, {tt[1, 234]}], ent[61, 6, 1, 1, {tt[1, 1]}],
	(* rows O123, O234, O345, columns O1..O6 *)
	ent[123, 1, 1, 1, {tt[1, 23]}], zer[123, 2], ent[123, 3, -1, 1, {tt[1, 12]}], ent[123, 4, 1, 1, {tt[1, 56]}], zer[123, 5], ent[123, 6, -1, 1, {tt[1, 45]}],
	ent[234, 1, -1, 1, {tt[1, 56]}], ent[234, 2, 1, 1, {tt[1, 34]}], zer[234, 3], ent[234, 4, -1, 1, {tt[1, 23]}], ent[234, 5, 1, 1, {tt[1, 61]}], zer[234, 6],
	zer[345, 1], ent[345, 2, -1, 1, {tt[1, 61]}], ent[345, 3, 1, 1, {tt[1, 45]}], zer[345, 4], ent[345, 5, -1, 1, {tt[1, 34]}], ent[345, 6, 1, 1, {tt[1, 12]}],
	(* rows O23..O61, columns O12..O56 *)
	ent[23, 12, 1, 2, two[1, 3, 5]],
	ent[34, 12, -1, 1, {tt[1, 56]}], ent[34, 23, 1, 2, two[2, 4, 6]],
	zer[45, 12], ent[45, 23, -1, 1, {tt[1, 61]}], ent[45, 34, 1, 2, two[3, 5, 1]],
	ent[56, 12, 1, 1, {tt[1, 34]}], zer[56, 23], ent[56, 34, -1, 1, {tt[1, 12]}], ent[56, 45, 1, 2, two[4, 6, 2]],
	ent[61, 12, -1, 2, two[2, 6, 4]], ent[61, 23, 1, 1, {tt[1, 45]}], zer[61, 34], ent[61, 45, -1, 1, {tt[1, 23]}], ent[61, 56, 1, 2, two[1, 5, 3]],
	(* rows O123, O234, O345, columns O12..O61 *)
	ent[123, 12, 1, 1, {tt[1, 3]}], ent[123, 23, -1, 1, {tt[1, 1]}], ent[123, 34, 1, 0, dif[{3, 56}, {4, 12}]],
	ent[123, 45, 1, 1, {tt[1, 6]}], ent[123, 56, -1, 1, {tt[1, 4]}], ent[123, 61, 1, 0, dif[{6, 23}, {1, 45}]],
	ent[234, 12, 1, 0, dif[{1, 34}, {2, 56}]], ent[234, 23, 1, 1, {tt[1, 4]}], ent[234, 34, -1, 1, {tt[1, 2]}],
	ent[234, 45, 1, 0, dif[{4, 61}, {5, 23}]], ent[234, 56, 1, 1, {tt[1, 1]}], ent[234, 61, -1, 1, {tt[1, 5]}],
	ent[345, 12, -1, 1, {tt[1, 6]}], ent[345, 23, 1, 0, dif[{2, 45}, {3, 61}]], ent[345, 34, 1, 1, {tt[1, 5]}],
	ent[345, 45, -1, 1, {tt[1, 3]}], ent[345, 56, 1, 0, dif[{5, 12}, {6, 34}]], ent[345, 61, 1, 1, {tt[1, 2]}]
};

(* the three relations printed below Table 1 *)
ex[J_, K_, {a_, b_, c_}, {d_, e_}, {f_, g_}, h_, {i_, j_}] := ent[J, K, 1, 2, {
	tt[-(q + tA)/(q^(1/2) tA^(1/2)), a, b, c], tt[(q + tA)/(q^(3/4) tA^(1/2)), d, e], tt[(q + tA)/(q^(1/4) tA^(1/2)), f, g],
	tt[-(q + tA)/(q^(1/2) tA^(1/2)), h], tt[(q + 1)/q^(1/2), i, j]}];
extras = {
	ex[123, 345, {1, 5, 6}, {5, 61}, {1, 56}, 234, {3, 6}],
	ex[234, 123, {2, 6, 1}, {6, 12}, {2, 61}, 345, {4, 1}],
	ex[345, 234, {3, 1, 2}, {1, 23}, {3, 12}, 123, {5, 2}]};

(* (8b); s6, s7 = the signs missing in print in front of the O_i^2 line and of the constant *)
casX[s6_, s7_] := Join[
	{tt[1/3, 123, 234, 345], tt[1/3, 234, 345, 123], tt[1/3, 345, 123, 234]},
	tt[-1/6 q^(-1/2) (q^2 + 2), Sequence @@ #] & /@ {{1, 4, 345}, {2, 5, 123}, {3, 6, 234}, {4, 1, 345}, {5, 2, 123}, {6, 3, 234}},
	tt[1/6 q^(-5/4) tA^(-1/2) (2 q + 1) (q + tA), Sequence @@ #] & /@ {{1, 6, 61}, {2, 1, 12}, {3, 2, 23}, {4, 3, 34}, {5, 4, 45}, {6, 5, 56}},
	tt[-1/3 q^(1/2), Sequence @@ #] & /@ {{1, 3, 5}, {2, 4, 6}, {3, 5, 1}, {4, 6, 2}, {5, 1, 3}, {6, 2, 4}},
	tt[-1/6 q^(-3/2) tA^(-1/2) (2 q + 1) (q + tA), #, #] & /@ {12, 23, 34, 45, 56, 61},
	tt[s6/6 q^(-3/2) tA^(-1/2) (q - 1) (q + tA), #, #] & /@ Range[6],
	{tt[s7 q^(-3/2) tA^(-3/2) (tA + 1) (q + tA) (q^2 + tA)]}];
(* found by mode "points" (both points, unique solution); the classical limit (26d) confirms s7 = +1 *)
casSigns = {s6 -> 1, s7 -> 1};

(* (5c): O_ijk = [[O_i,O_{i+1}]_q,O_{i+2}]_q = [[O_{i+3},O_{i+4}]_q,O_{i+5}]_q *)
fivec = {{123, {12, 3}, {45, 6}}, {234, {23, 4}, {56, 1}}, {345, {34, 5}, {61, 2}}};

(* ===================== 2. Free-algebra polynomials: Association word -> coefficient ===================== *)
cf[c_] := Together[PowerExpand[c /. {q -> p^4, tA -> t^2}]];
pclean[a_] := Select[Together /@ a, # =!= 0 &];
padd[ps___] := pclean@Merge[{ps}, Total];
psc[c_, a_] := pclean[c # & /@ a];
pmul[a_, b_] := pclean@Merge[Flatten@Table[Join[ka, kb] -> a[ka] b[kb], {ka, Keys[a]}, {kb, Keys[b]}], Total];
pone = <|{} -> 1|>;
qbr[a_, b_, j_] := psc[1/(p^2 - p^-2), padd[psc[p^j, pmul[a, b]], psc[-p^-j, pmul[b, a]]]];
g15[l_] := <|{l} -> 1|>;
xpoly[X_] := padd @@ (<|#[[2]] -> cf[#[[1]]]|> & /@ X);
rel15[ent[J_, K_, s_, i_, X_]] := padd[qbr[g15[J], g15[K], s i], psc[-s, xpoly[X]]];
rel15[zer[J_, K_]] := padd[pmul[g15[J], g15[K]], psc[-1, pmul[g15[K], g15[J]]]];

(* six-letter images of the 15 generators *)
letter = <|1 -> 0, 2 -> 5, 3 -> 1, 4 -> 3, 5 -> 2, 6 -> 4|>;
lname = {"a1", "a2", "a3", "x1", "x2", "x3"};
cname = {"O_A1", "O_A2", "O_A3", "O_B23", "O_B13", "O_B12"};
six = Association[Table[i -> <|{letter[i]} -> 1|>, {i, 6}]];
Do[six[10 i + Mod[i, 6] + 1] = qbr[six[i], six[Mod[i, 6] + 1], 1], {i, 6}];
Do[six[f[[1]]] = qbr[six[f[[2, 1]]], six[f[[2, 2]]], 1], {f, fivec}];
toSix[r_] := padd @@ KeyValueMap[psc[#2, Fold[pmul, pone, six /@ #1]] &, r];

(* ===================== 3. The list of relations ===================== *)
fmtW[w_] := If[w === {}, "1", StringRiffle["O" <> ToString[#] & /@ w, " "]];
fmtX[X_] := StringRiffle[("(" <> ToString[#[[1]], InputForm] <> ") " <> fmtW[#[[2]]]) & /@ X, " + "];
src[ent[J_, K_, s_, i_, X_]] := "[O" <> ToString[J] <> ",O" <> ToString[K] <> "]_{q^" <> ToString[s i] <> "} = " <>
	If[s == 1, fmtX[X], "-(" <> fmtX[X] <> ")"];
src[zer[J_, K_]] := "O" <> ToString[J] <> " O" <> ToString[K] <> " = O" <> ToString[K] <> " O" <> ToString[J];
mk[name_, kind_, J_, K_, e_, s_, r_] := <|"name" -> name, "kind" -> kind, "J" -> J, "K" -> K, "exp" -> e, "src" -> s, "r15" -> r|>;
rels = Join[
	(mk["T(" <> ToString[#[[1]]] <> "," <> ToString[#[[2]]] <> ")", "table", #[[1]], #[[2]],
		If[Head[#] === ent, #[[3]] #[[4]], "comm"], src[#], rel15[#]] & /@ table1),
	(mk["X(" <> ToString[#[[1]]] <> "," <> ToString[#[[2]]] <> ")", "extra", #[[1]], #[[2]], 2, src[#], rel15[#]] & /@ extras),
	{mk["C(8b)", "casimir", 0, 0, 0, "(8b) with the O_i^2 line and the constant taken with signs " <> ToString[{s6, s7} /. casSigns],
		xpoly[casX @@ ({s6, s7} /. casSigns)]]},
	(mk["E" <> ToString[#[[1]]], "5c", #[[1]], 0, 1,
		"[[O" <> ToString[Floor[#[[2, 1]]/10]] <> ",O" <> ToString[Mod[#[[2, 1]], 10]] <> "]_q,O" <> ToString[#[[2, 2]]] <> "]_q = [[O" <>
		ToString[Floor[#[[3, 1]]/10]] <> ",O" <> ToString[Mod[#[[3, 1]], 10]] <> "]_q,O" <> ToString[#[[3, 2]]] <> "]_q",
		padd[qbr[g15[#[[2, 1]]], g15[#[[2, 2]]], 1], psc[-1, qbr[g15[#[[3, 1]]], g15[#[[3, 2]]], 1]]]] & /@ fivec)];

(* ===================== 4. Operators ===================== *)
obr[A_, B_, j_] := sc[1/(p^2 - p^-2), add[sc[p^j, mul[A, B]], sc[-p^-j, mul[B, A]]]];
makeOps[] := Module[{o = <||>},
	o[1] = aop[1]; o[2] = chi[3]; o[3] = aop[2]; o[4] = chi[1]; o[5] = aop[3]; o[6] = chi[2];
	Do[o[10 i + Mod[i, 6] + 1] = obr[o[i], o[Mod[i, 6] + 1], 1], {i, 6}];
	Do[o[f[[1]]] = obr[o[f[[2, 1]]], o[f[[2, 2]]], 1], {f, fivec}];
	o];
(* operator of a 15-generator polynomial; word products cached per operator set *)
evalOp[r_, o_, cache_Symbol] := Module[{terms},
	terms = KeyValueMap[sc[#2, wordOp[#1, o, cache]] &, r];
	If[terms === {}, <||>, add @@ terms]];
wordOp[{}, o_, cache_] := one;
wordOp[w_List, o_, cache_Symbol] := If[KeyExistsQ[cache, w], cache[w],
	cache[w] = mul[wordOp[Most[w], o, cache], o[Last[w]]]];
SetAttributes[{evalOp, wordOp}, HoldRest];

(* ===================== 5. Normal form for export ===================== *)
(* primitive polynomial coefficients in p = q^(1/4) and t (paper t): clear denominators, divide by the gcd *)
normRel[r6_] := Module[{ks, cs, den, g, sg},
	If[Length[r6] == 0, Return[<||>]];
	ks = SortBy[Keys[r6], {-Length[#], #} &];
	cs = Together /@ (r6 /@ ks);
	den = PolynomialLCM @@ (Denominator /@ cs);
	cs = Expand[Cancel[cs den]];
	g = PolynomialGCD @@ cs;
	cs = Expand[Cancel[cs/g]];
	sg = Sign[First[CoefficientRules[cs[[1]], {p, t}]][[2]]];
	AssociationThread[ks, Expand[sg cs]]];
info[r6n_] := <|"length" -> If[Length[r6n] == 0, 0, Max[Length /@ Keys[r6n]]],
	"has_t" -> ! FreeQ[Values[r6n], t],
	"letters" -> (lname[[# + 1]] & /@ Union[Flatten[Keys[r6n]]]),
	"curves" -> (cname[[# + 1]] & /@ Union[Flatten[Keys[r6n]]])|>;
jsonTerms[r6n_] := KeyValueMap[{#1, Map[Join[{#[[2]]}, #[[1]]] &, CoefficientRules[#2, {p, t}]]} &, r6n];

(* ===================== 6. Run ===================== *)
pts = {{5/3, 7/4}, {3/11, 13/5}};
res = TimeConstrained[MemoryConstrained[Module[{},
	Print["relations: table ", Length[table1], ", extra ", Length[extras], ", (8b) 1, (5c) ", Length[fivec], "; total ", Length[rels]];
	Print["O12 as six-letter poly: ", six[12]];
	If[mode === "points",
		Module[{sol = {}, okAll = <||>, t0 = AbsoluteTime[], r6, out},
			(* (8b) signs: the operator of (8b) is linear in s6, s7; solve at each point *)
			Do[Block[{p = pt[[1]], t = pt[[2]]}, Module[{o = makeOps[], cache = <||>, op, eqs},
				op = evalOp[xpoly[casX[s6, s7]], o, cache];
				eqs = Flatten[Values[CoefficientRules[Numerator[Together[#]], {X1, X2, X3}]] & /@ Values[op]];
				AppendTo[sol, Solve[Thread[eqs == 0], {s6, s7}]];
				Do[okAll[{rl["name"], pt}] = iszero[evalOp[rl["r15"], o, cache]], {rl, rels}];
			]], {pt, pts}];
			Print["(8b) signs solved at the two points: ", sol];
			Print["time for both points: ", Round[AbsoluteTime[] - t0], " s"];
			out = Table[Module[{r6n = normRel[toSix[rl["r15"]]], ok = And @@ Table[okAll[{rl["name"], pt}], {pt, pts}]},
				Join[KeyDrop[rl, "r15"], info[r6n], <|"verified_points" -> ok, "identity_after_subst" -> (Length[r6n] == 0),
					"terms" -> jsonTerms[r6n]|>]], {rl, rels}];
			Print["not vanishing at some point: ", Select[out, ! #["verified_points"] &][[All, "name"]]];
			Print["identically zero after the substitution (5b), (5c) first form: ", Select[out, #["identity_after_subst"] &][[All, "name"]]];
			Print["name | kind | length | has_t | curves | verified | source"];
			Scan[Print[StringRiffle[ToString /@ {#["name"], #["kind"], #["length"], #["has_t"], StringRiffle[#["curves"], ","],
				#["verified_points"], #["src"]}, " | "]] &, out];
			Print["integer coefficients: ", AllTrue[Flatten[out[[All, "terms"]]], IntegerQ]];
			Export[FileNameJoin[{here, "arth_rels.json"}], out, "RawJSON"];
			Print["wrote arth_rels.json"];
		]];
	If[mode === "sym",
		Module[{o, cache = <||>, t0 = AbsoluteTime[], r},
			o = makeOps[];
			Print["operators of the 15 generators: ", Round[AbsoluteTime[] - t0], " s; supports ", Length /@ Values[o]];
			Do[Module[{t1 = AbsoluteTime[]},
				r = TimeConstrained[iszero[evalOp[rl["r15"], o, cache]], 120, "timeout"];
				Print[rl["name"], " exact: ", r, "  [", Round[AbsoluteTime[] - t1, 0.1], " s]"]], {rl, rels}];
			Print["total ", Round[AbsoluteTime[] - t0], " s"];
			(* controls: one-symbol perturbations of the transcription must NOT vanish *)
			Scan[Print["control, must be False: ", #[[1]], ": ", iszero[evalOp[#[[2]], o, cache]]] &, {
				{"T(23,12) with q^2 -> q", rel15[ent[23, 12, 1, 1, two[1, 3, 5]]]},
				{"T(12,1) with the sign flipped", rel15[ent[12, 1, -1, 1, {tt[1, 2]}]]},
				{"T(123,34) with q^0 -> q", rel15[ent[123, 34, 1, 1, dif[{3, 56}, {4, 12}]]]},
				{"X(234,123) with O2 O6 O1 -> O2 O1 O6", rel15[ent[234, 123, 1, 2, {
					tt[-(q + tA)/(q^(1/2) tA^(1/2)), 2, 1, 6], tt[(q + tA)/(q^(3/4) tA^(1/2)), 6, 12], tt[(q + tA)/(q^(1/4) tA^(1/2)), 2, 61],
					tt[-(q + tA)/(q^(1/2) tA^(1/2)), 345], tt[(q + 1)/q^(1/2), 4, 1]}]]},
				{"X(123,345) with q^(3/4) <-> q^(1/4)", rel15[ent[123, 345, 1, 2, {
					tt[-(q + tA)/(q^(1/2) tA^(1/2)), 1, 5, 6], tt[(q + tA)/(q^(1/4) tA^(1/2)), 5, 61], tt[(q + tA)/(q^(3/4) tA^(1/2)), 1, 56],
					tt[-(q + tA)/(q^(1/2) tA^(1/2)), 234], tt[(q + 1)/q^(1/2), 3, 6]}]]},
				{"(8b) with s6 = -1", xpoly[casX[-1, 1]]},
				{"(8b) with s7 = -1", xpoly[casX[1, -1]]}}];
		]];
	"done"], 2*10^9, "MEMORY LIMIT HIT"], 600, "TIME LIMIT HIT"];
Print[res];
