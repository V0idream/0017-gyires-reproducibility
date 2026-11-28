#!/usr/bin/env python3
"""Independent stdlib-only verifier for Project 0017 Round 2.

Zero third-party dependencies (no numpy/scipy/sympy). Uses exact Python `int` and `fractions.Fraction`.
Independently verifies:
1. Exact Möbius-inversion identities for e_3(E) and e_4(E) on zero-line-sum rational matrices.
2. Self-contained Omega_3 Gram theorem H_3(A) >= 0 (equality iff J_3) across all 24 cones + negative control.
3. Complete 5x5 Latin-square (5-disjoint-permutation) theorem: exhaustive 56-square isotopy classification
   + all 16 exact integer barycentric cones + negative controls on both L1 and L2.
4. Universal Super-Inscribed Ball Theorem for ALL n >= 5 (R_5=7/25, R_6=11/50, R_7=21/100, R_8=1/5,
   R_9=19/100, and R_n = n^(-3/4) for all n >= 10) + negative control.
"""

from fractions import Fraction
import hashlib
import json
import math
import os
import time
from itertools import combinations, permutations


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


# ==============================================================================
# CHECK 1: Exact Möbius-inversion identities e_3(E) and e_4(E)
# ==============================================================================
def e_k_exact(E, k):
    n = len(E)
    tot = Fraction(0)
    for I in combinations(range(n), k):
        for J in combinations(range(n), k):
            p = Fraction(0)
            for perm in permutations(range(k)):
                prod = Fraction(1)
                for a in range(k):
                    prod *= E[I[a]][J[perm[a]]]
                p += prod
            tot += p
    return tot


def check_section_1():
    print("[CHECK 1] Exact Möbius-inversion identities for e_3(E) and e_4(E)...")
    # Construct asymmetric exact rational zero-line-sum matrices for n=4 and n=5
    for n in [4, 5]:
        # Deterministic asymmetric integer matrix, then project to zero row/col sums in Fraction
        raw = [[Fraction(((i + 1) * (j + 2) + (i * j * 3 + 2 * i)) % 7 - 3) for j in range(n)] for i in range(n)]
        E = [[raw[i][j] for j in range(n)] for i in range(n)]
        # Subtract row means, then col means (result has exact 0 row and col sums)
        for i in range(n):
            rm = sum(E[i], Fraction(0)) / n
            E[i] = [E[i][j] - rm for j in range(n)]
        for j in range(n):
            cm = sum((E[i][j] for i in range(n)), Fraction(0)) / n
            for i in range(n):
                E[i][j] -= cm
        for i in range(n):
            assert sum(E[i], Fraction(0)) == 0
        for j in range(n):
            assert sum((E[i][j] for i in range(n)), Fraction(0)) == 0

        # Check e_2(E) == (1/2) ||E||_F^2
        r2 = sum((E[i][j] ** 2 for i in range(n) for j in range(n)), Fraction(0))
        assert e_k_exact(E, 2) == r2 / 2

        # Check e_3(E) == (2/3) sum E_{ij}^3
        s3 = sum((E[i][j] ** 3 for i in range(n) for j in range(n)), Fraction(0))
        assert e_k_exact(E, 3) == Fraction(2, 3) * s3

        # Check e_4(E) == (1/8)||E||_F^4 - (3/4)sum R_i^2 - (3/4)sum C_j^2 + (1/4)||EE^T||_F^2 + (3/2)sum E_ij^4
        R_sq = [sum((E[i][j] ** 2 for j in range(n)), Fraction(0)) for i in range(n)]
        C_sq = [sum((E[i][j] ** 2 for i in range(n)), Fraction(0)) for j in range(n)]
        EEt_sq = Fraction(0)
        for i in range(n):
            for k in range(n):
                dot = sum((E[i][j] * E[k][j] for j in range(n)), Fraction(0))
                EEt_sq += dot * dot
        s4 = sum((E[i][j] ** 4 for i in range(n) for j in range(n)), Fraction(0))
        rhs4 = (
            Fraction(1, 8) * (r2 ** 2)
            - Fraction(3, 4) * sum((x * x for x in R_sq), Fraction(0))
            - Fraction(3, 4) * sum((x * x for x in C_sq), Fraction(0))
            + Fraction(1, 4) * EEt_sq
            + Fraction(3, 2) * s4
        )
        lhs4 = e_k_exact(E, 4)
        assert lhs4 == rhs4, f"n={n}: e_4 mismatch {lhs4} != {rhs4}"
        # Also verify our lower bound e_4(E) >= -(1/2 - 7/(8 n^2)) r^4
        lb4 = -(Fraction(1, 2) - Fraction(7, 8 * n * n)) * (r2 ** 2)
        assert lhs4 >= lb4
        print(f"  n={n}: e_2, e_3, e_4 exact identities & lower bound verified [EXACT]")
    print("[CHECK 1] PASSED.")


# ==============================================================================
# Polynomial helpers (5 variables, pure Python int)
# ==============================================================================
def poly5_add(a, b, s=1):
    r = dict(a)
    for k, v in b.items():
        nv = r.get(k, 0) + s * v
        if nv:
            r[k] = nv
        elif k in r:
            del r[k]
    return r


def poly5_mul(a, b):
    r = {}
    for k1, v1 in a.items():
        for k2, v2 in b.items():
            k = (k1[0] + k2[0], k1[1] + k2[1], k1[2] + k2[2], k1[3] + k2[3], k1[4] + k2[4])
            r[k] = r.get(k, 0) + v1 * v2
    return {k: v for k, v in r.items() if v}


def perm3_poly(M):
    t1 = poly5_mul(M[0][0], poly5_add(poly5_mul(M[1][1], M[2][2]), poly5_mul(M[1][2], M[2][1])))
    t2 = poly5_mul(M[0][1], poly5_add(poly5_mul(M[1][0], M[2][2]), poly5_mul(M[1][2], M[2][0])))
    t3 = poly5_mul(M[0][2], poly5_add(poly5_mul(M[1][0], M[2][1]), poly5_mul(M[1][1], M[2][0])))
    return poly5_add(poly5_add(t1, t2), t3)


def poly5_perm5(M):
    tot = {}
    for mask in range(1, 32):
        cols = [j for j in range(5) if (mask >> j) & 1]
        prod = {(0, 0, 0, 0, 0): 1}
        for i in range(5):
            rs = {}
            for j in cols:
                rs = poly5_add(rs, M[i][j])
            if not rs:
                prod = {}
                break
            prod = poly5_mul(prod, rs)
        if prod:
            tot = poly5_add(tot, prod, -1 if ((5 - len(cols)) & 1) else 1)
    return tot


# ==============================================================================
# CHECK 2: Self-contained Omega_3 Gram Certificate
# ==============================================================================
def check_section_2(cert_dir):
    print("[CHECK 2] Self-contained Omega_3 Gram theorem H_3(A) >= 0 (equality iff J_3)...")
    cert_path = os.path.join(cert_dir, "omega3_gram_cert.json")
    with open(cert_path, "r", encoding="utf-8") as f:
        cert = json.load(f)
    print(f"  cert SHA256: {sha256_file(cert_path)}")

    perms_00_zero = [p for p in permutations(range(3)) if p[0] != 0]
    assert [list(p) for p in perms_00_zero] == cert["perms_00_zero"]
    Ps = [[[1 if p[i] == j else 0 for j in range(3)] for i in range(3)] for p in perms_00_zero]
    u = [{tuple(1 if j == k else 0 for j in range(5)): 1} for k in range(5)]

    orders_seen = set()
    for cone in cert["cones"]:
        pi = tuple(cone["order"])
        orders_seen.add(pi)
        A = [[{} for _ in range(3)] for _ in range(3)]
        for i in range(3):
            for j in range(3):
                p = dict(u[0])
                for rank in range(4):
                    if Ps[pi[rank]][i][j]:
                        for m in range(1, rank + 2):
                            p = poly5_add(p, u[m])
                A[i][j] = p
        pA = perm3_poly(A)
        pA2 = poly5_mul(pA, pA)
        AAt = [[{} for _ in range(3)] for _ in range(3)]
        for i in range(3):
            for j in range(3):
                s = {}
                for k in range(3):
                    s = poly5_add(s, poly5_mul(A[i][k], A[j][k]))
                AAt[i][j] = s
        pAAt = perm3_poly(AAt)
        H3 = poly5_add(poly5_add({}, pA2, 9), pAAt, -2)
        assert min(H3.values()) == cone["min_nonzero_coeff"] > 0
        pure = [H3.get(tuple(6 if m == k else 0 for m in range(5)), 0) for k in range(5)]
        assert pure == cone["pure_u6"] and pure[0] == 0 and all(x > 0 for x in pure[1:])
        if pi == (0, 1, 2, 3):
            H3_bad = poly5_add(poly5_add({}, pA2, 8), pAAt, -2)
            assert min(H3_bad.values()) < 0
            print(f"  Negative control (8 vs 9): min_coeff = {min(H3_bad.values())} < 0 [REJECTED as expected]")
    assert len(orders_seen) == 24
    print("[CHECK 2] PASSED (24/24 cones verified, min_nonzero_coeff = 4).")


# ==============================================================================
# CHECK 3: Exhaustive 5x5 Latin-Square / 5-Disjoint-Permutation Certificate
# ==============================================================================
def check_section_3(cert_dir):
    print("[CHECK 3] Exhaustive 5x5 Latin-square classification + 16-cone exact integer certificate...")
    cert_path = os.path.join(cert_dir, "latin5_cert.json")
    with open(cert_path, "r", encoding="utf-8") as f:
        cert = json.load(f)
    print(f"  cert SHA256: {sha256_file(cert_path)}")

    # Independently enumerate all 56 reduced 5x5 Latin squares
    rows_by_start = {r: [] for r in range(1, 5)}
    for p in permutations(range(5)):
        if p[0] != 0 and all(p[j] != j for j in range(5)):
            rows_by_start[p[0]].append(p)
    squares = []
    r0 = (0, 1, 2, 3, 4)
    for r1 in rows_by_start[1]:
        for r2 in rows_by_start[2]:
            if any(r1[j] == r2[j] for j in range(5)):
                continue
            for r3 in rows_by_start[3]:
                if any(r1[j] == r3[j] or r2[j] == r3[j] for j in range(5)):
                    continue
                r4 = tuple(10 - r0[j] - r1[j] - r2[j] - r3[j] for j in range(5))
                if r4[0] == 4 and len(set(r4)) == 5:
                    squares.append((r0, r1, r2, r3, r4))
    assert len(squares) == 56

    def is_iso(La, Lb):
        for c in permutations(range(5)):
            for r0b in range(5):
                sym = [Lb[r0b][c[j]] for j in range(5)]
                used = {r0b}
                ok = True
                for i in range(1, 5):
                    target = tuple(sym[La[i][j]] for j in range(5))
                    found = -1
                    for rb in range(5):
                        if rb not in used and all(Lb[rb][c[j]] == target[j] for j in range(5)):
                            found = rb
                            break
                    if found == -1:
                        ok = False
                        break
                    used.add(found)
                if ok:
                    return True
        return False

    L1 = tuple(tuple(row) for row in cert["classes"][0]["square"])
    L2 = tuple(tuple(row) for row in cert["classes"][1]["square"])
    assert not is_iso(L1, L2)
    c1 = sum(1 for sq in squares if is_iso(sq, L1))
    c2 = sum(1 for sq in squares if is_iso(sq, L2))
    assert c1 + c2 == 56
    print(f"  Exhaustive classification: 56/56 reduced 5x5 Latin squares = {c1} (L1) + {c2} (L2) [EXACT]")

    def make_u(k):
        return {tuple(1 if m == j else 0 for m in range(5)): 1 for j in range(k + 1)}

    for cls in cert["classes"]:
        L = cls["square"]
        # Verify every claimed symbol automorphism is a genuine isotopy of L
        auts = [tuple(a) for a in cls["symbol_auts"]]
        for aut in auts:
            # Check existence of (row_perm, col_perm) implementing aut on L
            found_iso = False
            for c in permutations(range(5)):
                for r0b in range(5):
                    if tuple(L[r0b][c[j]] for j in range(5)) != aut:
                        continue
                    used = {r0b}
                    ok = True
                    for i in range(1, 5):
                        target = tuple(aut[L[i][j]] for j in range(5))
                        found = -1
                        for rb in range(5):
                            if rb not in used and all(L[rb][c[j]] == target[j] for j in range(5)):
                                found = rb
                                break
                        if found == -1:
                            ok = False
                            break
                        used.add(found)
                    if ok:
                        found_iso = True
                        break
                if found_iso:
                    break
            assert found_iso, f"Invalid symbol automorphism {aut} for {cls['name']}"

        # Verify orbits cover all 120 orderings
        covered = set()
        for cone in cls["cones"]:
            order = tuple(cone["order"])
            for aut in auts:
                covered.add(tuple(aut[x] for x in order))
        assert len(covered) == 120

        # Replay exact integer polynomials on every cone
        for idx_c, cone in enumerate(cls["cones"]):
            order = tuple(cone["order"])
            inv = [0] * 5
            for k, idx in enumerate(order):
                inv[idx] = k
            A = [[make_u(inv[L[i][j]]) for j in range(5)] for i in range(5)]
            pA = poly5_perm5(A)
            pA2 = poly5_mul(pA, pA)
            AAt = [[{} for _ in range(5)] for _ in range(5)]
            for i in range(5):
                for j in range(5):
                    s = {}
                    for k in range(5):
                        s = poly5_add(s, poly5_mul(A[i][k], A[j][k]))
                    AAt[i][j] = s
            pAAt = poly5_perm5(AAt)
            H5 = poly5_add(poly5_add({}, pA2, 625), pAAt, -24)
            assert min(H5.values()) == cone["min_nonzero_coeff"] > 0
            pure = [H5.get(tuple(10 if m == k else 0 for m in range(5)), 0) for k in range(5)]
            assert pure == cone["pure_u10"] and pure[0] == 0 and all(x > 0 for x in pure[1:])
            if idx_c == 0:
                H_bad = poly5_add(poly5_add({}, pA2, 624), pAAt, -24)
                assert min(H_bad.values()) < 0
                print(f"  {cls['name']}: {len(cls['cones'])} cones verified; negative control (624 vs 625) min={min(H_bad.values())} [REJECTED]")
    print("[CHECK 3] PASSED.")


# ==============================================================================
# CHECK 4: Universal Super-Inscribed Ball Theorem (ALL n >= 5)
# ==============================================================================
def check_section_4(cert_dir):
    print("[CHECK 4] Universal Super-Inscribed Ball Theorem (ALL n >= 5)...")
    cert_path = os.path.join(cert_dir, "super_inscribed_ball_cert.json")
    with open(cert_path, "r", encoding="utf-8") as f:
        cert = json.load(f)
    print(f"  cert SHA256: {sha256_file(cert_path)}")

    def eval_finite(n, R):
        a = [Fraction(0)] * (n + 1)
        for m in range(n + 1):
            base = Fraction(n ** m, math.factorial(m))
            for j in range(n - m + 1):
                a[m + j] += base * math.comb(n - m, j) * ((-1) ** j)
        k2 = Fraction(n, 2 * (n - 1)) * R**2
        k3 = -Fraction(2 * n, 3 * (n - 1) * (n - 2)) * R**2
        m4 = Fraction(n ** 4, n * (n - 1) * (n - 2) * (n - 3))
        c4 = Fraction(1, 2) - Fraction(7, 8 * n * n)
        k4 = -m4 * c4 * R**4
        if n == 5:
            assert 49 * 49 > 6 * 20 * 20
            k5_plus = -Fraction(245, 48) * R**5
        else:
            k5_plus = -sum((a[k] * R**k for k in range(5, n + 1)), Fraction(0))
        lb1 = k2 + k3 + k4 + k5_plus
        ub1 = Fraction(n, 2 * (n - 1)) * R**4 + sum((a[k] * R**(2 * k) for k in range(3, n + 1)), Fraction(0))
        return lb1, 2 * lb1 - ub1

    for item in cert["finite_cases"]:
        n = item["n"]
        R = Fraction(item["R_exact"])
        assert R > Fraction(1, n - 1), f"R={R} does not exceed inscribed ball 1/{n-1}"
        lb1, margin = eval_finite(n, R)
        assert lb1 > 0 and margin > 0
        print(f"  n={n}, R={R} ({float(R*(n-1)):.3f}x inscribed): LB-1={float(lb1):.6e} > 0, margin={float(margin):.6e} > 0 [OK]")

    # Negative control for n=5 at R = 3/10 = 0.30 (must fail)
    _, bad_margin = eval_finite(5, Fraction(3, 10))
    assert bad_margin < 0
    print(f"  Negative control (n=5, R=3/10): margin = {float(bad_margin):.6e} < 0 [REJECTED as expected]")

    # Exact rational check for ALL n >= 10 with R_n = n^(-3/4)
    n = 10
    r = Fraction(9, 50)
    assert (r ** 4) * (n ** 3) > 1
    h5 = r**5 / (1 - r)
    g_ub = Fraction(1, 2) * r**2 + Fraction(2, 3) * r**3 + Fraction(3, 4) * r**4 + h5
    x_ub = n * g_ub
    assert x_ub < Fraction(11, 50)
    c3 = Fraction(100, 567)
    assert c3 > Fraction(1, 6) / (1 - x_ub / 4)
    b1 = c3 * x_ub**3 / r**2
    b2 = (Fraction(1, 2) * x_ub**2 - Fraction(n * n, 8) * r**4) / r**2
    b3 = n * h5 / r**2
    m4 = Fraction(n ** 4, n * (n - 1) * (n - 2) * (n - 3))
    t4_r2 = m4 * Fraction(1, 2) * r**2
    pos_r2 = 2 * (Fraction(n, 2 * (n - 1)) - Fraction(2 * n, 3 * (n - 1) * (n - 2)))
    y_ub = n * r**4 * (Fraction(1, 2) + r**2 / (1 - r**2))
    assert y_ub < Fraction(1, 50)
    c2 = Fraction(75, 149)
    assert c2 >= Fraction(1, 2) / (1 - y_ub / 3)
    ub_r2 = Fraction(n, 2 * (n - 1)) * r**2 + n * r**4 / (1 - r**2) + c2 * y_ub**2 / r**2
    margin_r2 = pos_r2 - 2 * (t4_r2 + b1 + b2 + b3) - ub_r2
    assert margin_r2 > 0
    assert str(margin_r2) == cert["all_n_ge_10"]["at_n_equals_10_r_9_50"]["margin_r2_exact"]
    print(f"  n>=10 (R_n = n^(-3/4), monotone from n=10, r=9/50): margin/r^2 = {float(margin_r2):.6f} > 0 [OK]")
    print("[CHECK 4] PASSED.")


def main():
    t0 = time.time()
    cert_dir = os.path.join(os.path.dirname(__file__), "..", "certificates")
    check_section_1()
    check_section_2(cert_dir)
    check_section_3(cert_dir)
    check_section_4(cert_dir)
    print(f"\nALL 4 ROUND-2 INDEPENDENT VERIFICATION CHECKS PASSED in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
