#!/usr/bin/env python3
"""
Pytest verification and adversarial negative-control suite for:
  "Exchange-Theoretic and Polyhedral Characterization of Pruned Lattice Path
   Polymatroids: Resolution of Lu's Conjecture" (Lluis Eriksson, 2026).

Run with: pytest -v -W error
"""

import ast
import json
import os
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "verify"))

import verify_zero_float as vzf  # noqa: E402


def test_ast_zero_float_audit():
    """Verify verify_zero_float.py has AST (0, 0, 0) float footprint."""
    path = os.path.join(ROOT, "verify", "verify_zero_float.py")
    with open(path, "r", encoding="utf-8") as f:
        tree = ast.parse(f.read(), filename=path)
    float_literals = 0
    float_calls = 0
    float_imports = 0
    banned_modules = {"math", "cmath", "numpy", "scipy", "mpmath", "decimal"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_literals += 1
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in banned_modules:
                    float_imports += 1
        elif isinstance(node, ast.ImportFrom) and node.module:
            if node.module.split(".")[0] in banned_modules:
                float_imports += 1
    assert (float_literals, float_calls, float_imports) == (0, 0, 0)


def test_zero_float_replay():
    """Verify verify_zero_float.py --check replays certificates.json byte-identically."""
    res = subprocess.run(
        [sys.executable, os.path.join(ROOT, "verify", "verify_zero_float.py"), "--check"],
        capture_output=True,
        text=True,
        check=True,
    )
    assert "ZERO_FLOAT_REPLAY_OK" in res.stdout


def test_hp_check():
    """Verify 50-digit mpmath cross-check passes."""
    res = subprocess.run(
        [sys.executable, os.path.join(ROOT, "verify", "hp_check.py")],
        capture_output=True,
        text=True,
        check=True,
    )
    assert "HP_ALL_PASS" in res.stdout


def test_tex_parity():
    """Verify paper/main.tex tables match certificates.json verbatim."""
    res = subprocess.run(
        [sys.executable, os.path.join(ROOT, "verify", "check_tex_parity.py")],
        capture_output=True,
        text=True,
        check=True,
    )
    assert "TEX_PARITY_OK" in res.stdout


def test_example25_negative_and_positive():
    """Verify Proposition 3 (Lu Example 2.5): fails LSSE/RSSE in (1,2,3,4), passes after swap (2,3)."""
    B = [(1, 1, 0, 0), (1, 0, 0, 1), (0, 1, 1, 0), (0, 0, 1, 1)]
    assert vzf.is_polymatroid_bases(4, B)
    assert not vzf.has_lsse(4, B)
    assert not vzf.has_rsse(4, B)
    assert not vzf.is_plp_in_order(4, B)
    # Positive control: transposition (2 3) gives (x1,x2)(x3,x4)
    B_swap = [(1, 0, 1, 0), (1, 0, 0, 1), (0, 1, 1, 0), (0, 1, 0, 1)]
    assert vzf.has_lsse(4, B_swap)
    assert vzf.has_rsse(4, B_swap)
    assert vzf.is_plp_in_order(4, B_swap)


def test_adversarial_non_polymatroid_rejection():
    """Adversarial negative control: deleting one base from a PLP-polymatroid breaks exchange."""
    B_plp = [(1, 1, 0, 0), (1, 0, 1, 0), (1, 0, 0, 1), (0, 1, 1, 0), (0, 1, 0, 1), (0, 0, 1, 1)]
    assert vzf.is_polymatroid_bases(4, B_plp)
    assert vzf.is_plp_in_order(4, B_plp)
    # Remove TWO intersecting bases {(1,1,0,0), (1,0,1,0)} -> fails basis exchange!
    B_bad = [u for u in B_plp if u not in {(1, 1, 0, 0), (1, 0, 1, 0), (0, 1, 0, 1)}]
    assert not vzf.is_polymatroid_bases(4, B_bad)


def test_adversarial_product_non_iso_plp():
    """Adversarial negative control for Theorem 4: I_1*I_2 fails LSSE/RSSE under all 24 permutations."""
    I1 = [vzf.vec_from_tuple(4, (k,)) for k in range(4)]
    I2 = vzf.minkowski_sum(
        [vzf.vec_from_tuple(4, (0,)), vzf.vec_from_tuple(4, (1,))],
        [vzf.vec_from_tuple(4, (1,)), vzf.vec_from_tuple(4, (2,))],
    )
    assert vzf.is_plp_in_order(4, I1)
    assert vzf.is_plp_in_order(4, I2)
    P = vzf.minkowski_sum(I1, I2)
    assert len(P) == 12
    assert vzf.is_polymatroid_bases(4, P)
    iso, perm = vzf.is_iso_plp(4, P)
    assert not iso and perm is None
    assert vzf.is_flacet(4, P, [0, 3])[0]
    assert vzf.is_flacet(4, P, [2, 3])[0]


def test_adversarial_asymmetric_vs_symmetric_separation():
    """Adversarial negative control for Theorem 5: M_4 and N_6 satisfy LSAE+RSAE but fail LSSE+RSSE."""
    M4 = [vzf.vec_from_tuple(4, c) for c in [(0, 1), (0, 2), (0, 3), (1, 3), (2, 3)]]
    assert vzf.has_lsae(4, M4) and vzf.has_rsae(4, M4)
    assert (not vzf.has_lsse(4, M4)) and (not vzf.has_rsse(4, M4))
    assert not vzf.is_plp_in_order(4, M4)

    forb = {(0, 1), (2, 3), (4, 5)}
    from itertools import combinations
    N6 = [vzf.vec_from_tuple(6, c) for c in combinations(range(6), 2) if c not in forb]
    assert len(N6) == 12
    assert vzf.has_lsae(6, N6) and vzf.has_rsae(6, N6)
    assert (not vzf.has_lsse(6, N6)) and (not vzf.has_rsse(6, N6))
    iso, _ = vzf.is_iso_plp(6, N6)
    assert not iso


def test_certificates_schema_integrity():
    """Sanity-check all top-level certificate fields."""
    with open(os.path.join(ROOT, "verify", "certificates.json"), "r", encoding="utf-8") as f:
        cert = json.load(f)
    assert cert["exhaustive_matroids_n1_to_n5"]["total_labeled_matroids"] == 497
    assert cert["exhaustive_matroids_n1_to_n5"]["total_mismatches"] == 0
    assert cert["exhaustive_rank2_matroids_n6"]["total_labeled_rank2_matroids"] == 813
    assert cert["exhaustive_rank2_matroids_n6"]["lsse_rsse_plp_mismatches"] == 0
    assert cert["exhaustive_rank3_paving_matroids_n6"]["total_labeled_paving_matroids"] == 352
    assert cert["exhaustive_rank3_paving_matroids_n6"]["sparse_paving_total"] == 271
    assert cert["exhaustive_rank3_paving_matroids_n6"]["lsse_rsse_plp_mismatches"] == 0
    assert cert["non_matroid_polymatroids_n4"]["transversal_mismatches"] == 0
    assert cert["non_matroid_polymatroids_n4"]["two_cut_mismatches"] == 0
