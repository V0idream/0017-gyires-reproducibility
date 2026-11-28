# Reproducibility material for Gyires's permanent ratio

Companion to *A seventh-root neighbourhood and six-permutation mixtures for
Gyires's permanent ratio* by Jiayuan Wang and Qirui Zhu. This repository
contains the exact orbit and coefficient inputs, arithmetic replays and
analytic coefficient checks used in the manuscript.

Use Python 3.12 or later and a C++17 compiler with signed 128-bit integers.
Run from the repository root on a POSIX host:

~~~sh
set -eu
work=$(mktemp -d)
python3 final_audit/verify_analytic.py
python3 round2/verification/independent_verifier.py
python3 round6/verification/verify_round6.py
python3 final_audit/prepare_replays.py "$work"
python3 round10/verification/verify_k6_all_256751_master.py
c++ -O3 -std=c++17 final_audit/orbit_audit.cpp -o "$work/orbits"
"$work/orbits" round3/certificates/k5_perms_n5_cert.txt "$work/k6-files.txt"
for n in 3 5 6 7 8 9 10; do
  c++ -O3 -std=c++17 -pthread "$work/checked-r$n.cpp" -o "$work/r$n"
done
(cd round3 && "$work/r3")
for n in 5 6 7 8 9; do
  "$work/r$n"
done
for region in e19 e20 e21_25; do
  "$work/r10" "$region"
done
~~~

On Windows, LLVM-MinGW Clang 22.1.8 was used with
`-std=c++17 -O3 -static -Wl,--stack,16777216`. The orbit checker should
report 256,751 six-permutation orbits and 3,652,745,460 represented
six-element subsets. The coefficient replays cover 5,723,784 leaves.
The 336 disconnected orbits use the block reduction in the paper,
including the external
[order-four result of Ozols](https://github.com/cozuya/gyires-permanent-4x4/tree/c8b83784f2e1f9c55aa33d0a491e56fbb01fd109).
The general conjecture and the unrestricted order-five problem remain open.

`CERTIFICATES.sha256` pins the audited LF bytes of key historical inputs.
The public copy of `prepare_replays.py` reads this manifest directly.
It prepares the same guarded C++ replays and verifies coefficient-tree
hashes before use. See [LICENSE](LICENSE) for attribution and reuse terms.
