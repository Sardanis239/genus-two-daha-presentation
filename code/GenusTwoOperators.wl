(* GenusTwoOperators.wl -- crossed-product arithmetic for the genus two operators of Arthamonov-Shakirov
	(arXiv:1704.02947): exact products of difference operators in X1, X2, X3, for checking operator identities.
	An operator is an Association  shift -> coefficient,  shift = {l1,l2,l3} in (1/2)Z^3,
	meaning  Sum c_l(X) delta^l,  delta^l : X_i -> q^(l_i) X_i.   q = p^4, so q^(1/2) = p^2, q^(1/4) = p.
	Dictionary: X1 = x23, X2 = x13, X3 = x12, aop[k] = O_{A_k} (their (7)), chi[k] = O_{B_ij} for {i,j,k} = {1,2,3},
	t here = t_AS^(1/2); checked in code/operators/aw.wl, block (9).
	Not a package: plain definitions in Global`, so that a script can load it inside its TimeConstrained wrapper
	(names exported by a package would not reach code the wrapper has already parsed). Defines sh, clean, mul, add, sc,
	mulN, pow, one, fn, XX, other, unit, CAS, aop, chi, qc, comm, iszero; formal symbols X1, X2, X3, p, t.
	Loaded, by paths relative to themselves, by the Wolfram scripts in the subfolders of code/. After
	changing this file rerun code/operators/aw.wl and compare with data/operators/aw_out.txt. *)

sh[f_, l_] := f /. {X1 -> p^(4 l[[1]]) X1, X2 -> p^(4 l[[2]]) X2, X3 -> p^(4 l[[3]]) X3};
clean[op_] := Select[Together /@ op, # =!= 0 &];
mul[A_, B_] := clean@Merge[Flatten@Table[(la + lb) -> A[la] sh[B[lb], la], {la, Keys[A]}, {lb, Keys[B]}], Total];
add[ops__] := clean@Merge[{ops}, Total];
sc[c_, A_] := clean[c # & /@ A];
mulN[ops__] := Fold[mul, {ops}];
pow[A_, 0] := one; pow[A_, n_] := mul[pow[A, n - 1], A];
one = <|{0, 0, 0} -> 1|>;
fn[f_] := <|{0, 0, 0} -> f|>;
XX = {X1, X2, X3};
other[k_] := Complement[{1, 2, 3}, {k}];
unit[i_] := UnitVector[3, i];
CAS[k_, a_, b_] := Module[{i, j}, {i, j} = other[k];
	a b (1 - t XX[[k]] XX[[i]]^a XX[[j]]^b) (1 - t XX[[k]]^-1 XX[[i]]^a XX[[j]]^b)/(t XX[[i]]^a XX[[j]]^b (XX[[i]] - XX[[i]]^-1) (XX[[j]] - XX[[j]]^-1))];
aop[k_] := Module[{i, j}, {i, j} = other[k];
	clean@Association@Flatten@Table[(a unit[i]/2 + b unit[j]/2) -> CAS[k, a, b], {a, {-1, 1}}, {b, {-1, 1}}]];
chi[k_] := fn[XX[[k]] + 1/XX[[k]]];
(* q-commutator [A,B]_s = s A B - s^-1 B A *)
qc[A_, B_, s_] := add[sc[s, mul[A, B]], sc[-1/s, mul[B, A]]];
comm[A_, B_] := add[mul[A, B], sc[-1, mul[B, A]]];
iszero[A_] := Length[clean[A]] == 0;
