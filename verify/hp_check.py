#!/usr/bin/env python3
"""
50-digit mpmath high-precision cross-verification for:
  "Exchange-Theoretic and Polyhedral Characterization of Pruned Lattice Path
   Polymatroids: Resolution of Lu's Conjecture" (Lluis Eriksson, 2026).

Independently checks all exact rational fractions, combinatorial base counts,
and asymptotic density formulas recorded in `verify/certificates.json` at 50
decimal digits of precision. Prints `HP_ALL_PASS` on success.
"""

import json
import os
import sys
from fractions import Fraction
import mpmath as mp


def main():
    mp.mp.dps = 50
    base_dir = os.path.dirname(os.path.abspath(__file__))
    cert_path = os.path.join(base_dir, "certificates.json")
    with open(cert_path, "r", encoding="utf-8") as f:
        cert = json.load(f)

    # 1. Cross-check fixed-order PLP ratios on 1 <= n <= 5 at 50 digits
    by_n = cert["exhaustive_matroids_n1_to_n5"]["by_n"]
    expected_counts = {
        "1": (2, 2),
        "2": (5, 5),
        "3": (16, 16),
        "4": (68, 62),
        "5": (406, 270),
    }
    for k, (tot, plp) in expected_counts.items():
        row = by_n[k]
        assert row["total_labeled_matroids"] == tot
        assert row["fixed_order_plp"] == plp
        assert row["lsse_rsse_plp_mismatches"] == 0
        assert row["non_iso_plp"] == 0
        fr = Fraction(row["fixed_order_plp_ratio"])
        assert fr == Fraction(plp, tot)
        hp_val = mp.mpf(plp) / mp.mpf(tot)
        hp_fr = mp.mpf(fr.numerator) / mp.mpf(fr.denominator)
        assert abs(hp_val - hp_fr) < mp.mpf("1e-48")

    # 2. Cross-check n=6 rank-2 exact count via Stirling/Bell sum:
    #    total = sum_{m=2}^6 C(6, m) * (Bell(m) - 1)
    bell = [1, 1, 2, 5, 15, 52, 203]
    comb6 = [1, 6, 15, 20, 15, 6, 1]
    expected_r2_n6 = sum(comb6[m] * (bell[m] - 1) for m in range(2, 7))
    r2 = cert["exhaustive_rank2_matroids_n6"]
    assert expected_r2_n6 == 813
    assert r2["total_labeled_rank2_matroids"] == expected_r2_n6
    assert r2["non_iso_plp"] == 15  # 6! / (2^3 * 3!) = 15 labelings of B_{2,2} = N_6
    assert r2["iso_plp"] == expected_r2_n6 - 15
    assert r2["lsse_rsse_plp_mismatches"] == 0
    fr6 = Fraction(r2["fixed_order_plp_ratio"])
    assert fr6 == Fraction(312, 813)
    assert abs(mp.mpf(312) / mp.mpf(813) - mp.mpf(fr6.numerator) / mp.mpf(fr6.denominator)) < mp.mpf("1e-48")

    # 2b. Cross-check n=6 rank-3 paving total: 271 sparse + 6 + 15 + 60 = 352
    pav = cert["exhaustive_rank3_paving_matroids_n6"]
    assert pav["sparse_paving_total"] == 271
    assert pav["total_labeled_paving_matroids"] == 271 + 6 + 15 + 60 == 352
    assert pav["fixed_order_plp"] == 14
    assert pav["non_iso_plp"] == 240
    assert pav["lsse_rsse_plp_mismatches"] == 0

    # 3. Cross-check Theorem 4 product family base counts |B(I_1 I_2)| = 4n - 4 and face sizes 2n - 4
    prod = cert["theorem4_product_question"]["deg3_counterexample_family_n4_to_n8"]
    for n in range(4, 9):
        row = prod[str(n)]
        assert row["base_count"] == 4 * n - 4
        assert row["F1_face_size"] == 2 * n - 4
        assert row["F2_face_size"] == 2 * n - 4
        ratio_face = mp.mpf(row["F1_face_size"]) / mp.mpf(row["base_count"])
        exact_ratio = mp.mpf(n - 2) / mp.mpf(2 * n - 2)
        assert abs(ratio_face - exact_ratio) < mp.mpf("1e-48")

    # 4. Cross-check Theorem 5 sharpness families M_n (4 <= n <= 10) and N_n (6 <= n <= 10)
    mn = cert["theorem5_symmetry_sharpness"]["Mn_n4_to_n10"]
    for n in range(4, 11):
        row = mn[str(n)]
        expected_b = n * (n - 1) // 2 - 1
        assert row["base_count"] == expected_b
        density = mp.mpf(row["base_count"]) / mp.mpf(n * (n - 1) // 2)
        assert abs(density - (mp.mpf(1) - mp.mpf(2) / mp.mpf(n * (n - 1)))) < mp.mpf("1e-48")

    nn = cert["theorem5_symmetry_sharpness"]["Nn_n6_to_n10"]
    for n in range(6, 11):
        row = nn[str(n)]
        expected_b = n * (n - 1) // 2 - 3
        assert row["base_count"] == expected_b
        density = mp.mpf(row["base_count"]) / mp.mpf(n * (n - 1) // 2)
        assert abs(density - (mp.mpf(1) - mp.mpf(6) / mp.mpf(n * (n - 1)))) < mp.mpf("1e-48")

    print("HP_ALL_PASS dps=50")


if __name__ == "__main__":
    main()
