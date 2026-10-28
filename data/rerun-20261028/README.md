# A rerun from a fresh copy of this repository, 28.10.2026

On 28.10.2026 the scripts that run in seconds or minutes were run again from a fresh copy of this repository, on Linux, in
the session in which the repository was assembled: Singular 4.3.2, Python 3.13.17 with NumPy 2.5.3, g++ 13.3.0. Each
command was limited to 1 GB of memory and 10 minutes. The Wolfram scripts were not rerun, as no Wolfram Language was
installed there. Each log is the output of one command, run from the repository folder unless the table says otherwise,
with the path of the copy replaced by `<repo>`.

| log | command | result |
|---|---|---|
| `verify.log` | `Singular -q code/presentation/verify.sing` | four lines ending in `1` |
| `r6.log` | `Singular -q code/presentation/r6.sing` | the saved `data/presentation/r6/r6_exact.log` up to the times, last line `1`, 21 s |
| `r6_compare.log` | `Singular -q code/presentation/r6_compare.sing` | the saved `data/presentation/r6/r6_compare.log` without its last line, last line `1` |
| `stepf.log` | in `code/presentation`: `Singular -q stepf.sing` | the saved `data/presentation/stepf/stepf_exact.log` up to the times, `PROOF COMPLETE`, 36 s |
| `arth_rels_py.log` | `python3 -B code/presentation/arth_rels.py 5 6` | the saved `data/presentation/arth/out_py.txt` up to the time and the line endings |
| `cas_py.log` | `python3 -B code/presentation/cas.py` | the saved `data/presentation/arth/cas_out.txt` up to the times and the line endings |
| `stepf_compare.log` | `python3 -B code/presentation/stepf_compare.py 11` | the saved `data/presentation/stepf/compare_s11.txt` up to the times |
| `certs.log` | in `code/presentation`: `python3 -B certs.py 5` | `data/presentation/arth/cert_supports_s5.json` written again, identical byte for byte to the saved file, then the `AttributeError` of the Windows memory function in its last line |
| `conj_DB9.log` | `DB=9 Singular -q code/conjecture/conjecture_modp.sing` | the saved `data/conjecture/conjecture_modp_ABT_DB9_p2147483629.log` up to the times: every membership `0` at degree bound 9, last line `0`, as expected |
| `closure_export.log` | `OUT=scratch/closure_rels.txt Singular -q code/conjecture/closure_export.sing` | `1 1 1` and 1055 lines written |
| `closure_hand1.log` | `scratch/closure code/conjecture/closure_hand_cases.txt 13 2 hA_f1,hA_f2 =hA_xmy,=hA_x2mx,hA_x2m1_plus1`, after `g++ -O2 -std=c++17 -o scratch/closure code/conjecture/closure.cpp` | `tags as expected: 4 of 4` |
| `closure_12356_iv_DB9.log` | `scratch/closure scratch/closure_rels.txt 12356 9 R4,iv R6a_2,ivp` | neither reduces at degree bound 9, as expected |
| `closure_12456_iii_DB10.log` | `scratch/closure scratch/closure_rels.txt 12456 10 R4,iii =R6b_1,=R6b_3,=iiip` | `tags as expected: 4 of 4`, 64 s, 0.19 GB |
| `hikami_modp.log` | `P=268435399 Singular -q code/relations/hikami_list.sing` (the default parts H and N) | parts H and N of the saved `data/relations/hikami_list_p268435399.log` up to the times, last line `1`, 128 s, 132 MB |
| `opcheck_check.log` | the steps in the header of `code/conjecture/opcheck.cpp` at $p=2147483629$, $q^{1/4}=123457$, $t=4242$ | `RESULT: PASS`, the counts of the saved `data/conjecture/opcheck_test_A.log` |
