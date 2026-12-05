// opcheck.cpp: checks, modulo a prime p, that relations in the six generators of A_{q,t} vanish as difference operators.
// It replaces rels.py of the Computer check of section sec:conj of notes/glued-daha.tex (Part IV), which is lost, and it is
// independent of the Python engine code/presentation/engine.py: the operators are implemented here from the formulas of the
// note, eq. g2-OA and g2-Cab of ssec:aqt, nothing else.
//
// WHAT IT CHECKS. Every relation in the input files, in the export format of code/presentation/stepf_export.sing:
//   label|coefficient|letters      one line per term, letters = hexagon indices 1..6 of O_1..O_6 = OA1, OB12, OA2, OB23,
//                                  OA3, OB13 (sssec:hexagon), comma separated, empty for the constant term
// Lines starting with # are comments. A first line "# p=... Q=... th=..." (written by opcheck_export.sing) is compared with
// the command line, and opcheck stops if they differ. With the two exporters it covers:
//   - opcheck_export.sing (next to this file): (i), (ii), (iii), (iii'), (iv), (iv') of ssec:piecelist (Theorem
//     thm:ghostpres), R6a_k, R6b_k, R7 in both forms (the relations of Conjecture rem:r6check), Theorem thm:casimir(b), (c)
//     and Theorem thm:dual for every pair and both tori, and 13 controls CTRL_*. 61 distinct relations.
//   - code/presentation/stepf_export.sing: R1-R3, R4, R5a, R5b, R6a, R6b, R7 (Om form) and their rotations, R8 and its
//     rotations, S_12, the three forms of (8b) (eq. arth-cas), all of sssec:rels and Theorem thm:pieces, and its three
//     controls C8b_first_plus1, C8b_first_s6minus, R6a_1_perturbed. Its 121 relations are 58 distinct ones up to a scalar
//     (rotations repeat), and it overlaps the first file in R1-R4, R6 and R7.
// Each relation must vanish at both values of t that give the chosen theta (t and q/t, Remark rem:theta), each control
// must not vanish, and at a wrong t every relation that depends on theta must fail while the theta-free ones still vanish.
//
// THE OPERATORS (sec:g2op, ssec:aqt). OB_ij = X_k + X_k^{-1} (multiplication) and
//   OA_k = sum_{a,b = +-1} C^{a,b}_{i,j} delta_i^a delta_j^b,
//   C^{a,b}_{i,j} = ab (1 - t X_k X_i^a X_j^b)(1 - t X_k^{-1} X_i^a X_j^b) / (t X_i^a X_j^b (X_i - X_i^{-1})(X_j - X_j^{-1})),
// with delta_l: X_l -> q^{1/2} X_l, so (OA_k g)(X) = sum C^{a,b}_{i,j}(X) g(X with X_i -> q^{a/2} X_i, X_j -> q^{b/2} X_j).
// A word w = l_1 l_2 ... l_m acts as the composition l_1(l_2(...(l_m g))), as in the free algebra. Here q^{1/4} = Q, so
// q^{1/2} = Q^2 and q = Q^4. t is recovered from theta = q^{1/2} t^{-1} + q^{-1/2} t (the export has theta, not t): t is a
// root of t^2 - theta q^{1/2} t + q = 0, and the two roots are t and q/t.
//
// WHY A PRINTED "vanishes" MEANS WHAT IT SAYS. A relation r acts as r = sum_n r_n(X) delta^n, a finite sum over n in Z^3 with
// rational coefficients r_n. Take a point X^0 and a function f whose values at the points X^0 q^{n/2} are independent random
// numbers mod p. Then (r f)(X^0) = sum_n r_n(X^0) f(X^0 q^{n/2}), a linear form in independent random values: it is 0 for
// every f iff every r_n(X^0) = 0, and if some r_n(X^0) != 0 a random f gives 0 with probability 1/p. Doing this at NPTS
// random points X^0 (default 3) detects a non-zero r_n except with probability about deg/p per point. So "vanishes" means:
// at this (q^{1/4}, t) mod p, r is the zero operator, up to probability ~1e-8. It is evidence over Q(q^{1/4}, t), not a
// proof (a specialisation mod p can kill a non-zero coefficient), the same status as the other checks modulo a prime.
// The points X^0 q^{n/2} for |n_l| <= 31 are distinct because the order of q^{1/2} mod p is checked to exceed 62, and no
// coefficient has a zero denominator at them (checked: X_l != 0, +-1 at every shifted point).
// The value (w f)(X^0) is computed by recursion over the letters, memoised over (suffix of the word, accumulated shift):
// the suffixes of all words of all relations share one trie, so a long word costs at most a few lattice points per letter.
//
// WHICH RELATIONS DEPEND ON THETA. Every input file comes with a second export of the same relations at theta + 1 (the
// files are given in pairs). A relation is theta-free iff its coefficients are the same in both exports. No label is
// interpreted for this. If the second file carries a header, its th must be theta + 1, else opcheck stops. (A relation whose
// coefficients agree at theta and theta + 1 by accident would be called theta-free and then fail at the wrong t, a MISMATCH.)
//
// CONTROLS THAT MUST FAIL. (1) The controls of the input files: labels starting with CTRL, and the labels of
// stepf_export.sing containing "plus1", "s6minus" or "perturbed". They must not vanish. (2) A wrong t: t + 1 in the
// operators (its theta is checked to differ). Every theta-dependent relation must fail there, every theta-free one must still
// vanish. (3) The deliberately broken copies of opcheck.cpp in opcheck_mutations.log (under data/conjecture/), all
// of which end in "RESULT: FAIL" except words_reversed (see WHAT IS NOT TESTED). A mismatch prints "MISMATCH" on the
// relation's line and the last line is "RESULT: FAIL".
// EMPTY OR CUT-OFF INPUT. A file pair with no relation or no control gives "FAIL: ..." and "RESULT: FAIL". A file written by
// opcheck_export.sing (it has the header) must end in the line "# end: 61 relations, 13 controls", and opcheck stops with an
// error if that line is missing or its counts differ from the labels read, so a file cut off anywhere is refused. The
// exports of stepf_export.sing have no end line: opcheck prints a note, and their counts are to be compared with the
// expected output below. These cases are in opcheck_errors.log (under data/conjecture/).
// DUPLICATES. A relation that is a scalar multiple of an earlier one in the same file is printed as "duplicate of ..." and is
// not counted in the summary. opcheck_export.sing writes none (it checks its duplicates on its own screen instead).
//
// WHAT IS NOT TESTED. Reading every word backwards (applying l_m first) gives the same verdicts on all inputs (see
// opcheck_mutations.log): the reversal is an anti-automorphism fixing the six generators that maps these relations to
// relations. So vanishing cannot test the order of application. opcheck uses the order of the free algebra stated above.
//
// BUILD AND RUN on Windows, step by step. A C++ compiler with g++ (MinGW-w64 or MSYS2. Visual C++ lacks unsigned __int128).
//   1. Open cmd, type cd /d and the path of the repository folder, press Enter. Type mkdir scratch and Enter (once).
//   2. Build:  g++ -O2 -std=c++17 -o scratch\opcheck.exe code/conjecture/opcheck.cpp   (a few seconds, prints nothing)
//   3. Choose a point:  scratch\opcheck.exe theta 2147483629 123457 4242
//      It prints the command, then "theta = 1919541246" (p = 2147483629, q^(1/4) = 123457, t = 4242). theta + 1 = 1919541247.
//   4. Export the pieces (both files, at theta and at theta + 1), each line followed by Enter:
//        set P=2147483629
//        set QV=123457
//        set TV=1919541246
//        set OUT=scratch/opcheck_pieces.txt
//        Singular.cmd -q code/conjecture/opcheck_export.sing
//      It prints three lines ending in "1 1" and writes scratch/opcheck_pieces.txt and scratch/opcheck_pieces_th1.txt.
//   5. Export step (f) twice (stepf_export.sing runs in its own folder and only with p = 2147483629):
//        cd code\presentation
//        set OUT=../../scratch/opcheck_stepf.txt
//        Singular.cmd -q stepf_export.sing
//        set TV=1919541247
//        set OUT=../../scratch/opcheck_stepf_th1.txt
//        Singular.cmd -q stepf_export.sing
//        cd ..\..
//   6. Check (one line):
//        scratch\opcheck.exe check 2147483629 123457 1919541246 scratch/opcheck_pieces.txt scratch/opcheck_pieces_th1.txt scratch/opcheck_stepf.txt scratch/opcheck_stepf_th1.txt > scratch\opcheck_check.log
//      Type  type scratch\opcheck_check.log  to see the result.
// On Linux, steps 1 to 6 in the repository folder. A setting written in front of a command holds for that command only, so
// QV and TV are repeated in step 5 (without them stepf_export.sing takes its default point, and the check fails):
//   mkdir -p scratch
//   g++ -O2 -std=c++17 -o scratch/opcheck code/conjecture/opcheck.cpp
//   scratch/opcheck theta 2147483629 123457 4242
//   P=2147483629 QV=123457 TV=1919541246 OUT=scratch/opcheck_pieces.txt Singular -q code/conjecture/opcheck_export.sing
//   cd code/presentation
//   QV=123457 TV=1919541246 OUT=../../scratch/opcheck_stepf.txt Singular -q stepf_export.sing
//   QV=123457 TV=1919541247 OUT=../../scratch/opcheck_stepf_th1.txt Singular -q stepf_export.sing
//   cd ../..
//   scratch/opcheck check 2147483629 123457 1919541246 scratch/opcheck_pieces.txt scratch/opcheck_pieces_th1.txt scratch/opcheck_stepf.txt scratch/opcheck_stepf_th1.txt > scratch/opcheck_check.log
//   cat scratch/opcheck_check.log
// Any prime p < 2^31 works for steps 3, 4, 6 (Singular's limit). theta must come from step 3: for a theta with theta^2 - 4
// not a square mod p no t exists, and opcheck stops with an error saying so.
//   opcheck theta <p> <q^(1/4)> <t>
//   opcheck check <p> <q^(1/4)> <theta> FILE FILE_AT_THETA_PLUS_1 [FILE FILE_AT_THETA_PLUS_1 ...] [options]
// Options: --points N (random points X^0 per value of t, default 3), --seed S (default 1), --quiet (print only mismatches,
// duplicates and the summary).
//
// EXPECTED OUTPUT (measured on Linux, g++ 13.3, Singular 4.3.2: opcheck_test_A.log under data/conjecture/). The
// first line repeats the command, then two notes on the step (f) files (no header line, no end line). Then one line per
// relation: label, number of terms, degree, at how many of the N points it is non-zero at t, at q/t and at the wrong t,
// what is expected, and OK or MISMATCH. Every line ends in OK. Then, per file:
//   scratch/opcheck_pieces.txt: relations vanishing at t and q/t: 61/61, controls non-zero at t and q/t: 13/13,
//     wrong t: theta-dependent relations non-zero 30/30, theta-free relations still zero 31/31, duplicates 0
//   scratch/opcheck_stepf.txt: relations vanishing at t and q/t: 58/58, controls non-zero at t and q/t: 3/3,
//     wrong t: theta-dependent relations non-zero 22/22, theta-free relations still zero 36/36, duplicates 63
//   RESULT: PASS
// The theta-free relations found by comparing the exports are (i), (ii), R1-R5, both forms of R7 and comm_L_*, as expected.
// Time: about 0.1 s for both files with 3 points, under 15 MB. Steps 4 and 5 take about 2 s each.
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <map>
#include <sstream>
#include <string>
#include <unordered_map>
#include <vector>

typedef uint64_t u64;
typedef int64_t i64;

static u64 P = 0;
static inline u64 addm(u64 a, u64 b) { u64 c = a + b; return c >= P ? c - P : c; }
static inline u64 subm(u64 a, u64 b) { return a >= b ? a - b : a + P - b; }
static inline u64 mulm(u64 a, u64 b) { return (u64)((unsigned __int128)a * b % P); }
static u64 powm(u64 a, u64 e) { u64 r = 1; a %= P; while (e) { if (e & 1) r = mulm(r, a); a = mulm(a, a); e >>= 1; } return r; }
static u64 invm(u64 a) { if (a % P == 0) { fprintf(stderr, "error: inverse of 0\n"); exit(2); } return powm(a, P - 2); }
static u64 redm(i64 a) { i64 r = a % (i64)P; if (r < 0) r += (i64)P; return (u64)r; }

static bool isPrime(u64 n) {
  if (n < 2) return false;
  for (u64 d = 2; d * d <= n; d++) if (n % d == 0) return false;
  return true;
}

// square root modulo P (Tonelli-Shanks), false if a is not a square
static bool sqrtm(u64 a, u64 &r) {
  a %= P;
  if (a == 0) { r = 0; return true; }
  if (P == 2) { r = a; return true; }
  if (powm(a, (P - 1) / 2) != 1) return false;
  u64 Qd = P - 1; int S = 0; while ((Qd & 1) == 0) { Qd >>= 1; S++; }
  u64 z = 2; while (powm(z, (P - 1) / 2) != P - 1) z++;
  u64 M = S, c = powm(z, Qd), t = powm(a, Qd), R = powm(a, (Qd + 1) / 2);
  while (t != 1) {
    u64 i = 0, tt = t; while (tt != 1) { tt = mulm(tt, tt); i++; }
    u64 b = c; for (u64 j = 0; j + 1 < M - i; j++) b = mulm(b, b);
    M = i; c = mulm(b, b); t = mulm(t, c); R = mulm(R, b);
  }
  r = R; return true;
}

static u64 splitmix(u64 x) {
  x += 0x9E3779B97F4A7C15ULL;
  x = (x ^ (x >> 30)) * 0xBF58476D1CE4E5B9ULL;
  x = (x ^ (x >> 27)) * 0x94D049BB133111EBULL;
  return x ^ (x >> 31);
}

// ---------------------------------------------------------------- input
// poly: word (letters as a string such as "5,6,1") -> coefficient mod P, zero coefficients dropped
typedef std::map<std::string, u64> PolyMap;
struct Rel {
  std::string label, file; std::vector<std::pair<u64, int>> terms; int maxdeg = 0;
  bool control = false, thetaFree = false; std::string dupOf; PolyMap poly;
};

static bool startsWith(const std::string &s, const char *p) { return s.compare(0, strlen(p), p) == 0; }
static bool contains(const std::string &s, const char *p) { return s.find(p) != std::string::npos; }

// the suffix trie: node 0 is the empty suffix, node n has first letter letter[n] and rest parent[n]
static std::vector<int> trieParent, trieLetter;
static std::unordered_map<u64, int> trieChild;
static int trieNode(int parent, int letter) {
  u64 key = (u64)parent * 8 + letter;
  auto it = trieChild.find(key);
  if (it != trieChild.end()) return it->second;
  int id = (int)trieParent.size();
  trieParent.push_back(parent); trieLetter.push_back(letter); trieChild[key] = id;
  return id;
}

static const int MAXLEN = 31;  // word length bound: shifts stay in [-31, 31]

// one export file: the relations in order of first appearance, and the header "# p=... Q=... th=..." if there is one
struct Export {
  std::vector<std::string> order; std::map<std::string, PolyMap> polys; std::map<std::string, std::vector<std::vector<int>>> words;
  std::map<std::string, std::vector<u64>> coefs; bool hasHeader = false; u64 hp = 0, hQ = 0, hth = 0;
  bool hasEnd = false; int endRel = 0, endCtl = 0;  // the last line "# end: N relations, M controls", if there is one
};

// a control: a deliberately wrong relation that must not vanish
static bool isControl(const std::string &lab) {
  return startsWith(lab, "CTRL") || contains(lab, "plus1") || contains(lab, "s6minus") || contains(lab, "perturbed");
}

static u64 headerValue(const std::string &line, const char *key, const std::string &fn) {
  size_t k = line.find(key);
  if (k == std::string::npos) { fprintf(stderr, "error: %s: the header has no %s\n", fn.c_str(), key); exit(2); }
  return redm(std::stoll(line.substr(k + strlen(key))));
}

static Export readExport(const std::string &fn) {
  std::ifstream in(fn);
  if (!in) { fprintf(stderr, "error: cannot open %s\n", fn.c_str()); exit(2); }
  Export ex; std::string line; int lineno = 0;
  while (std::getline(in, line)) {
    lineno++;
    if (!line.empty() && line.back() == '\r') line.pop_back();
    if (line.empty()) continue;
    if (ex.hasEnd) { fprintf(stderr, "error: %s line %d: text after the end line\n", fn.c_str(), lineno); exit(2); }
    if (startsWith(line, "# end:")) {
      if (sscanf(line.c_str(), "# end: %d relations, %d controls", &ex.endRel, &ex.endCtl) != 2) {
        fprintf(stderr, "error: %s line %d: expected # end: N relations, M controls\n", fn.c_str(), lineno); exit(2);
      }
      ex.hasEnd = true; continue;
    }
    if (line[0] == '#') {
      if (!ex.hasHeader && startsWith(line, "# p=")) {
        ex.hasHeader = true;
        size_t k = line.find("p="); u64 p = std::stoull(line.substr(k + 2));
        if (p != P) { fprintf(stderr, "error: %s was written for p = %llu, not %llu\n", fn.c_str(), (unsigned long long)p, (unsigned long long)P); exit(2); }
        ex.hp = p; ex.hQ = headerValue(line, " Q=", fn); ex.hth = headerValue(line, " th=", fn);
      }
      continue;
    }
    size_t a = line.find('|'), b = (a == std::string::npos) ? a : line.find('|', a + 1);
    if (b == std::string::npos) { fprintf(stderr, "error: %s line %d: expected label|coefficient|letters\n", fn.c_str(), lineno); exit(2); }
    std::string lab = line.substr(0, a), cs = line.substr(a + 1, b - a - 1), ws = line.substr(b + 1);
    i64 c = 0;
    try { c = std::stoll(cs); } catch (...) { fprintf(stderr, "error: %s line %d: bad coefficient '%s'\n", fn.c_str(), lineno, cs.c_str()); exit(2); }
    std::vector<int> w;
    std::stringstream ss(ws); std::string tok;
    while (std::getline(ss, tok, ',')) {
      if (tok.empty()) continue;
      int l = atoi(tok.c_str());
      if (l < 1 || l > 6) { fprintf(stderr, "error: %s line %d: letter %d not in 1..6\n", fn.c_str(), lineno, l); exit(2); }
      w.push_back(l);
    }
    if ((int)w.size() > MAXLEN) { fprintf(stderr, "error: %s line %d: word longer than %d\n", fn.c_str(), lineno, MAXLEN); exit(2); }
    if (!ex.polys.count(lab)) { ex.order.push_back(lab); ex.polys[lab]; }
    std::string key; for (size_t k = 0; k < w.size(); k++) key += (k ? "," : "") + std::to_string(w[k]);
    u64 &v = ex.polys[lab][key]; v = addm(v, redm(c));
    if (v == 0) ex.polys[lab].erase(key);
    ex.words[lab].push_back(w); ex.coefs[lab].push_back(redm(c));
  }
  return ex;
}

// a scalar multiple of p normalised: divided by the coefficient of its first word
static std::string signature(const PolyMap &p) {
  if (p.empty()) return "0";
  u64 iv = invm(p.begin()->second); std::string s;
  for (auto &kv : p) s += kv.first + ":" + std::to_string(mulm(kv.second, iv)) + ";";
  return s;
}

// reads the pair (fn at theta, fn1 at theta + 1) and appends the relations of fn to rels
static void readPair(const std::string &fn, const std::string &fn1, u64 Q, u64 th, std::vector<Rel> &rels) {
  Export ex = readExport(fn), ex1 = readExport(fn1);
  if (ex.hasHeader && (ex.hQ != Q || ex.hth != th)) { fprintf(stderr, "error: %s was written for another q^(1/4) or theta (its first line)\n", fn.c_str()); exit(2); }
  if (ex1.hasHeader && (ex1.hQ != Q || ex1.hth != addm(th, 1))) { fprintf(stderr, "error: %s is not the export at theta + 1 (its first line)\n", fn1.c_str()); exit(2); }
  if (!ex1.hasHeader) printf("note: %s has no header line, so it is not verified to be at theta + 1\n", fn1.c_str());
  if (ex.order != ex1.order) { fprintf(stderr, "error: %s and %s do not have the same labels in the same order\n", fn.c_str(), fn1.c_str()); exit(2); }
  // completeness: a file with a header (written by opcheck_export.sing) must end in "# end: N relations, M controls" with the
  // counts of its labels. A file without a header (stepf_export.sing) has no end line: its counts are only printed.
  for (const Export *e : {&ex, &ex1}) {
    const std::string &f = (e == &ex) ? fn : fn1;
    if (e->hasHeader && !e->hasEnd) { fprintf(stderr, "error: %s has a header but no end line, so it is cut off\n", f.c_str()); exit(2); }
    if (e->hasEnd) {
      int nc = 0; for (auto &lab : e->order) if (isControl(lab)) nc++;
      int nr = (int)e->order.size() - nc;
      if (nr != e->endRel || nc != e->endCtl) {
        fprintf(stderr, "error: %s has %d relations and %d controls, but its end line says %d and %d\n", f.c_str(), nr, nc, e->endRel, e->endCtl);
        exit(2);
      }
    }
  }
  if (!ex.hasEnd) printf("note: %s has no end line, so it is not verified to be complete: compare its counts with the header of opcheck.cpp\n", fn.c_str());
  std::map<std::string, std::string> seen;  // signature -> first label
  for (auto &lab : ex.order) {
    Rel r; r.label = lab; r.file = fn; r.poly = ex.polys[lab];
    r.control = isControl(lab);
    r.thetaFree = (ex.polys[lab] == ex1.polys[lab]);
    for (auto &kv : r.poly) {
      std::vector<int> w; std::stringstream ss(kv.first); std::string tok;
      while (std::getline(ss, tok, ',')) if (!tok.empty()) w.push_back(atoi(tok.c_str()));
      int node = 0;
      for (int k = (int)w.size() - 1; k >= 0; k--) node = trieNode(node, w[k]);
      r.terms.push_back({kv.second, node});
      r.maxdeg = std::max(r.maxdeg, (int)w.size());
    }
    std::string sg = signature(r.poly);
    auto it = seen.find(sg);
    if (it != seen.end()) r.dupOf = it->second; else seen[sg] = lab;
    rels.push_back(r);
  }
}

// ---------------------------------------------------------------- the operators at one point
struct Evaluator {
  u64 Q, q12, t, tinv;
  u64 X[4][2 * MAXLEN + 1], Xi[4][2 * MAXLEN + 1], dinv[4][2 * MAXLEN + 1];  // X_l, X_l^{-1}, 1/(X_l - X_l^{-1}) at shift s
  u64 fseed;
  std::unordered_map<u64, u64> memo;

  static u64 pack(int s1, int s2, int s3) { return (u64)(s1 + 32) | ((u64)(s2 + 32) << 6) | ((u64)(s3 + 32) << 12); }

  // returns false if some shifted point is degenerate (X_l = 0 or +-1)
  bool setup(u64 Q_, u64 t_, const u64 X0[4], u64 fseed_) {
    Q = Q_; q12 = mulm(Q, Q); t = t_; tinv = invm(t); fseed = fseed_;
    u64 qinv = invm(q12);
    for (int l = 1; l <= 3; l++) {
      for (int s = -MAXLEN; s <= MAXLEN; s++) {
        u64 x = mulm(X0[l], s >= 0 ? powm(q12, s) : powm(qinv, -s));
        if (x == 0 || x == 1 || x == P - 1) return false;
        X[l][s + MAXLEN] = x; Xi[l][s + MAXLEN] = invm(x);
        dinv[l][s + MAXLEN] = invm(subm(x, Xi[l][s + MAXLEN]));
      }
    }
    memo.clear(); memo.reserve(1 << 20);
    return true;
  }

  u64 f(int s1, int s2, int s3) { return splitmix(fseed ^ splitmix(pack(s1, s2, s3))) % P; }

  // value of (suffix node applied to f) at the point X^0 q^{s/2}
  u64 val(int node, int s[4]) {
    if (node == 0) return f(s[1], s[2], s[3]);
    u64 key = ((u64)node << 18) | pack(s[1], s[2], s[3]);
    auto it = memo.find(key);
    if (it != memo.end()) return it->second;
    int c = trieLetter[node], up = trieParent[node];
    u64 res = 0;
    if (c == 2 || c == 4 || c == 6) {  // OB12 = X3 + 1/X3, OB23 = X1 + 1/X1, OB13 = X2 + 1/X2
      int k = (c == 2) ? 3 : (c == 4) ? 1 : 2;
      u64 m = addm(X[k][s[k] + MAXLEN], Xi[k][s[k] + MAXLEN]);
      res = mulm(m, val(up, s));
    } else {  // OA1 (k=1, i,j = 2,3), OA2 (k=2, 1,3), OA3 (k=3, 1,2)
      int k = (c + 1) / 2, i, j;
      if (k == 1) { i = 2; j = 3; } else if (k == 2) { i = 1; j = 3; } else { i = 1; j = 2; }
      u64 xk = X[k][s[k] + MAXLEN], xki = Xi[k][s[k] + MAXLEN];
      u64 dd = mulm(tinv, mulm(dinv[i][s[i] + MAXLEN], dinv[j][s[j] + MAXLEN]));
      for (int a = -1; a <= 1; a += 2) for (int b = -1; b <= 1; b += 2) {
        u64 Y = mulm(a > 0 ? X[i][s[i] + MAXLEN] : Xi[i][s[i] + MAXLEN], b > 0 ? X[j][s[j] + MAXLEN] : Xi[j][s[j] + MAXLEN]);
        u64 Yi = mulm(a > 0 ? Xi[i][s[i] + MAXLEN] : X[i][s[i] + MAXLEN], b > 0 ? Xi[j][s[j] + MAXLEN] : X[j][s[j] + MAXLEN]);
        u64 num = mulm(subm(1, mulm(t, mulm(xk, Y))), subm(1, mulm(t, mulm(xki, Y))));
        u64 C = mulm(num, mulm(dd, Yi));
        if (a * b < 0) C = (C == 0) ? 0 : P - C;
        int s2[4] = {0, s[1], s[2], s[3]};
        s2[i] += a; s2[j] += b;
        res = addm(res, mulm(C, val(up, s2)));
      }
    }
    memo[key] = res;
    return res;
  }

  u64 apply(const Rel &r) {
    u64 tot = 0; int s0[4] = {0, 0, 0, 0};
    for (auto &tm : r.terms) tot = addm(tot, mulm(tm.first, val(tm.second, s0)));
    return tot;
  }
};

static u64 thetaOf(u64 Q, u64 t) { u64 q12 = mulm(Q, Q); return addm(mulm(q12, invm(t)), mulm(t, invm(q12))); }

static void usage() {
  fprintf(stderr,
    "usage:\n"
    "  opcheck theta <p> <q^(1/4)> <t>                      prints theta = q^(1/2)/t + t/q^(1/2) mod p\n"
    "  opcheck check <p> <q^(1/4)> <theta> FILE FILE_AT_THETA_PLUS_1 [FILE FILE_AT_THETA_PLUS_1 ...] [--points N] [--seed S] [--quiet]\n");
  exit(2);
}

int main(int argc, char **argv) {
  // the command line, first, so that every log records how it was made
  printf("command:"); for (int a = 0; a < argc; a++) printf(" %s", argv[a]); printf("\n"); fflush(stdout);
  if (argc < 2) usage();
  std::string mode = argv[1];
  if (mode == "theta") {
    if (argc != 5) usage();
    P = strtoull(argv[2], 0, 10);
    if (!isPrime(P) || P >= (1ULL << 62)) { fprintf(stderr, "error: p must be a prime below 2^62\n"); return 2; }
    u64 Q = redm(atoll(argv[3])), t = redm(atoll(argv[4]));
    if (Q == 0 || t == 0) { fprintf(stderr, "error: q^(1/4) and t must be non-zero mod p\n"); return 2; }
    printf("theta = %llu\n", (unsigned long long)thetaOf(Q, t));
    return 0;
  }
  if (mode != "check" || argc < 6) usage();
  P = strtoull(argv[2], 0, 10);
  if (!isPrime(P) || P >= (1ULL << 62)) { fprintf(stderr, "error: p must be a prime below 2^62\n"); return 2; }
  u64 Q = redm(atoll(argv[3])), th = redm(atoll(argv[4]));
  int npts = 3; u64 seed = 1; bool quiet = false;
  std::vector<std::string> files;
  for (int a = 5; a < argc; a++) {
    std::string s = argv[a];
    if (s == "--points" && a + 1 < argc) npts = atoi(argv[++a]);
    else if (s == "--seed" && a + 1 < argc) seed = strtoull(argv[++a], 0, 10);
    else if (s == "--quiet") quiet = true;
    else files.push_back(s);
  }
  if (files.empty() || files.size() % 2 != 0) {
    fprintf(stderr, "error: give the files in pairs: each export, then the same export at theta + 1\n"); usage();
  }
  if (npts < 1) usage();
  auto T0 = std::chrono::steady_clock::now();

  // the point: q^{1/2} = Q^2 must have order > 2*MAXLEN so that the shifted points are distinct
  if (Q == 0) { fprintf(stderr, "error: q^(1/4) = 0\n"); return 2; }
  u64 q12 = mulm(Q, Q);
  { u64 x = 1; for (int m = 1; m <= 2 * MAXLEN; m++) { x = mulm(x, q12); if (x == 1) { fprintf(stderr, "error: q^(1/2) has order %d mod p, choose another q^(1/4)\n", m); return 2; } } }
  // t from theta: t^2 - theta q^{1/2} t + q = 0
  u64 q = mulm(q12, q12), bq = mulm(th, q12);
  u64 disc = subm(mulm(bq, bq), mulm(4, q)), sq;
  if (!sqrtm(disc, sq)) {
    fprintf(stderr, "error: no t mod p gives this theta (theta^2 - 4 is not a square mod p).\n"
                    "Choose t and compute theta with: opcheck theta <p> <q^(1/4)> <t>\n");
    return 2;
  }
  u64 inv2 = invm(2);
  u64 t1 = mulm(addm(bq, sq), inv2), t2 = mulm(subm(bq, sq), inv2);
  if (t1 == 0 || t2 == 0) { fprintf(stderr, "error: t = 0\n"); return 2; }
  if (thetaOf(Q, t1) != th || thetaOf(Q, t2) != th) { fprintf(stderr, "internal error: theta(t) != theta\n"); return 3; }
  u64 tw = addm(t1, 1);
  while (thetaOf(Q, tw) == th || tw == 0) tw = addm(tw, 1);

  std::vector<Rel> rels;
  trieParent.assign(1, -1); trieLetter.assign(1, 0);  // node 0: the empty suffix
  for (size_t f = 0; f < files.size(); f += 2) readPair(files[f], files[f + 1], Q, th, rels);
  printf("opcheck: p = %llu, q^(1/4) = %llu, theta = %llu\n", (unsigned long long)P, (unsigned long long)Q, (unsigned long long)th);
  printf("t = %llu and q/t = %llu (both give theta), wrong t = %llu (theta %llu)\n", (unsigned long long)t1, (unsigned long long)t2,
         (unsigned long long)tw, (unsigned long long)thetaOf(Q, tw));
  printf("%zu relations from %zu file(s) (each with its export at theta + 1), %zu suffixes in the trie, %d random points X^0 per value of t, seed %llu\n",
         rels.size(), files.size() / 2, trieParent.size(), npts, (unsigned long long)seed);

  // nonzero counts: [rel][0..2] for t1, t2, tw
  std::vector<std::vector<int>> nz(rels.size(), std::vector<int>(3, 0));
  u64 tv[3] = {t1, t2, tw};
  const char *tname[3] = {"t", "q/t", "wrong t"};
  size_t maxmemo = 0;
  for (int ti = 0; ti < 3; ti++) {
    auto Ts = std::chrono::steady_clock::now();
    for (int pt = 0; pt < npts; pt++) {
      Evaluator *ev = new Evaluator();
      u64 X0[4]; u64 tries = 0;
      do {
        for (int l = 1; l <= 3; l++) X0[l] = 2 + splitmix(seed * 1000003ULL + 7919ULL * pt + 104729ULL * l + 15485863ULL * tries) % (P - 3);
        tries++;
      } while (!ev->setup(Q, tv[ti], X0, splitmix(seed ^ (0xABCDEFULL * (pt + 1)) ^ (tries << 40))));
      for (size_t r = 0; r < rels.size(); r++) if (ev->apply(rels[r]) != 0) nz[r][ti]++;
      maxmemo = std::max(maxmemo, ev->memo.size());
      delete ev;
    }
    double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - Ts).count();
    printf("evaluated at %s: %.2f s\n", tname[ti], sec);
  }
  printf("largest memo table: %zu entries\n", maxmemo);

  // verdicts
  struct Cnt { int rel = 0, relok = 0, ctl = 0, ctlok = 0, thd = 0, thdok = 0, thf = 0, thfok = 0, dup = 0; };
  std::map<std::string, Cnt> per;
  int bad = 0;
  printf("\n%-40s %6s %4s  %-9s %-9s %-9s  %-34s %s\n", "label", "terms", "deg", "nz@t", "nz@q/t", "nz@wrong", "expected", "verdict");
  for (size_t r = 0; r < rels.size(); r++) {
    const Rel &R = rels[r];
    Cnt full, &c0 = per[R.file];
    Cnt &c = R.dupOf.empty() ? c0 : full;  // a duplicate is checked but not counted
    if (!R.dupOf.empty()) c0.dup++;
    bool ok; std::string exp;
    if (R.control) {
      exp = "non-zero at t and q/t";
      ok = nz[r][0] > 0 && nz[r][1] > 0;
      c.ctl++; if (ok) c.ctlok++;
    } else {
      bool v = nz[r][0] == 0 && nz[r][1] == 0;
      c.rel++; if (v) c.relok++;
      bool w;
      if (R.thetaFree) { exp = "0 at t, q/t and wrong t"; w = nz[r][2] == 0; c.thf++; if (w) c.thfok++; }
      else { exp = "0 at t, q/t, non-zero at wrong t"; w = nz[r][2] > 0; c.thd++; if (w) c.thdok++; }
      ok = v && w;
    }
    if (!ok) bad++;
    if (!quiet || !ok) {
      char b0[16], b1[16], b2[16];
      snprintf(b0, 16, "%d/%d", nz[r][0], npts); snprintf(b1, 16, "%d/%d", nz[r][1], npts); snprintf(b2, 16, "%d/%d", nz[r][2], npts);
      printf("%-40s %6zu %4d  %-9s %-9s %-9s  %-34s %s%s\n", R.label.c_str(), R.terms.size(), R.maxdeg, b0, b1, b2, exp.c_str(), ok ? "OK" : "MISMATCH",
             R.dupOf.empty() ? "" : ("  (duplicate of " + R.dupOf + ", not counted)").c_str());
    }
  }
  printf("\n");
  // a file pair without relations or without controls proves nothing: it counts as a failure
  for (size_t f = 0; f < files.size(); f += 2) {
    const Cnt &c = per[files[f]];
    if (c.rel == 0 || c.ctl == 0) { printf("FAIL: %s has %d relations and %d controls, at least one of each is needed\n", files[f].c_str(), c.rel, c.ctl); bad++; }
  }
  for (auto &kv : per) {
    const Cnt &c = kv.second;
    printf("%s:\n  relations vanishing at t and q/t: %d/%d\n  controls non-zero at t and q/t: %d/%d\n"
           "  wrong t: theta-dependent relations non-zero %d/%d, theta-free relations still zero %d/%d\n"
           "  duplicates (scalar multiples of an earlier relation, not counted): %d\n",
           kv.first.c_str(), c.relok, c.rel, c.ctlok, c.ctl, c.thdok, c.thd, c.thfok, c.thf, c.dup);
  }
  double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - T0).count();
  printf("total time %.2f s\n", sec);
  printf("RESULT: %s\n", bad == 0 ? "PASS" : "FAIL");
  return bad == 0 ? 0 : 1;
}
