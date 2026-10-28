# An independent rerun of the Wolfram scripts of the proof and of verify.sing

On 26.10.2026 the Wolfram scripts of the proof, `arth_rels.m sym` and both parts of `certificates.wl`, and the installation
check `verify.sing` were run again on a Windows machine, apart from the sessions in which they were written, and their
outputs were compared with the saved ones. `stepf.sing` and `r6.sing` were written after it, on 27.10.2026, and are not
part of it. Each command was limited to 4096 MiB of memory, two CPU cores and 300 seconds, or 600 seconds for the second
attempt of the certificate of R8. The versions were Wolfram Language 14.0.0, Python 3.12.14 with NumPy 2.3.5 for the jobs (the
runner itself on Python 3.13.2), and Singular 4.4.1p5 built under Cygwin. Each folder holds the standard output and the standard error of each command,
except the first attempt at `certificates.wl R8`, and a file `run.json`, which records the limits, the times, the memory and
the SHA-256 hashes of the scripts and of their inputs.

| folder | command | result |
|---|---|---|
| `baseline/` | the versions of the Wolfram Language and of Python and NumPy, then `certificates.wl small` | the 84 certificates are exact. The 209 results `True` and the two controls `False` agree with `data/presentation/certificates_small_out.txt`. The new coefficient file has the SHA-256 hash `518d8f09...` of `data/presentation/certificates_small.m`. The file `run.json` also records a first attempt at `certificates.wl R8`, stopped by the limit of 300 seconds, and therefore reads `failed` |
| `baseline-R8/` | `certificates.wl R8`, with the limit of 600 seconds | the certificate of 221 terms is exact, in 214 s. The four results `True` agree with `data/presentation/certificates_R8_out.txt`. The new coefficient file has the hash `2a6226c0...` of `data/presentation/certificates_R8.m` |
| `baseline-sym-ranks/` | `arth_rels.m sym` | 109 results `True` and seven controls `False`, as in `data/presentation/arth/out_sym.txt` |
| `exact-native/` | the version of Singular, then `verify.sing` | four lines ending in `1` |

The outputs agree with the saved ones up to the times, the memory, the line endings and one printed path. The comparison of
the certificate logs was made on the text with the times removed.

**What is kept here.** The files `run.json` are kept as written. They also list runs of scripts that are not in this
repository, whose outputs are omitted: `audit8b.py` in `baseline-sym-ranks/`, an independent count of ranks for step (f)
from before `stepf.sing` existed, and `relabel.py`, `structure.sing` and `ghost.sing` in `exact-native/`, checks of an
earlier proof of the working note that the paper does not use. A local path in the version log of Singular was replaced by
`<local>` when the rerun was saved, and the search path of the environment was omitted from that log.

**Paths and hashes.** The files `run.json` give the paths of the time:

| path in `run.json` | path now |
|---|---|
| `code/r6-rank-one/verify.sing` | `code/presentation/verify.sing` |
| `code/certificates.wl` | `code/presentation/certificates.wl` |
| `data/certificates_*` | `data/presentation/certificates_*` |
| `data/theorem-4-8-20261027/` | `data/presentation/audit-20261027/` |

"Theorem 4.8" in `run.json` is the presentation theorem of the working note, Theorem 5.1 of the paper. The recorded hashes are
those of the files at the time. Since then `certificates.wl` was changed in its path lines and in the run commands of its
header comment, `arth_rels.m` in one run command of its header comment, and `code/GenusTwoOperators.wl` in its header
comment, so their present hashes differ. `verify.sing` and `data/presentation/arth/cert_supports_s5.json` are unchanged, but
their recorded hashes are those of copies with Windows line endings: converted to them, the present files have the recorded
hashes `c2ae8c1f...` and `c254a7d6...`. `code/presentation/arth_rels.json` has its recorded hash. In this repository the two
saved logs `certificates_small_out.txt` and `certificates_R8_out.txt` have a local folder replaced by `<repo>` in one printed
path, so their hashes differ from the recorded reference hashes as well.
