#!/usr/bin/env python3
"""
Parse real LaTeX table cells from `paper/main.tex` and verify exact parity
with `verify/certificates.json`.
"""

import json
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TEX_PATH = os.path.join(ROOT, "paper", "main.tex")
CERT_PATH = os.path.join(ROOT, "verify", "certificates.json")


def extract_table_rows(tex, label):
    """Extract data rows (list of stripped cell strings) from the table environment with `\\label{label}`."""
    pattern = re.compile(r"\\begin\{table\}.*?\\end\{table\}", re.S)
    for block in pattern.findall(tex):
        if f"\\label{{{label}}}" in block:
            m = re.search(r"\\begin\{tabular\}.*?\\midrule(.*?)\\bottomrule", block, re.S)
            if not m:
                raise AssertionError(f"Could not find midrule..bottomrule in {label}")
            body = m.group(1)
            rows = []
            for raw_line in body.splitlines():
                line = raw_line.strip()
                if not line or line.startswith("%") or line.startswith("\\midrule"):
                    continue
                line = re.sub(r"\\\\.*$", "", line).strip()
                if "&" not in line:
                    continue
                cells = [c.strip().replace("$", "") for c in line.split("&")]
                rows.append(cells)
            return rows
    raise AssertionError(f"Table with label {label} not found in paper/main.tex")


def main():
    with open(TEX_PATH, "r", encoding="utf-8") as f:
        tex = f.read()
    with open(CERT_PATH, "r", encoding="utf-8") as f:
        cert = json.load(f)

    # Check Table 1 (tab:exhaustive): exhaustive matroid and polymatroid verification
    t1 = extract_table_rows(tex, "tab:exhaustive")
    assert len(t1) == 9, f"Expected 9 rows in tab:exhaustive, got {len(t1)}"

    by_n = cert["exhaustive_matroids_n1_to_n5"]["by_n"]
    for idx, n_str in enumerate(["1", "2", "3", "4", "5"]):
        row = t1[idx]
        c = by_n[n_str]
        assert int(row[1]) == c["total_labeled_matroids"], f"n={n_str} total mismatch: {row}"
        assert int(row[2]) == c["fixed_order_plp"], f"n={n_str} plp mismatch: {row}"
        assert int(row[3]) == c["non_iso_plp"], f"n={n_str} non_iso mismatch: {row}"
        assert int(row[4]) == c["lsse_rsse_plp_mismatches"], f"n={n_str} mismatch count: {row}"

    # Row 5: n=6 rank-2 all labeled matroids
    r2 = cert["exhaustive_rank2_matroids_n6"]
    assert int(t1[5][1]) == r2["total_labeled_rank2_matroids"]
    assert int(t1[5][2]) == r2["fixed_order_plp"]
    assert int(t1[5][3]) == r2["non_iso_plp"]
    assert int(t1[5][4]) == r2["lsse_rsse_plp_mismatches"]

    # Row 6: n=6 rank-3 paving matroids
    pav = cert["exhaustive_rank3_paving_matroids_n6"]
    assert int(t1[6][1]) == pav["total_labeled_paving_matroids"]
    assert int(t1[6][2]) == pav["fixed_order_plp"]
    assert int(t1[6][3]) == pav["non_iso_plp"]
    assert int(t1[6][4]) == pav["lsse_rsse_plp_mismatches"]

    # Row 7 & 8: n=4 non-matroid discrete polymatroids (transversal deg 2-3 & two-cut rank 3)
    nm = cert["non_matroid_polymatroids_n4"]
    assert int(t1[7][1]) == nm["distinct_transversal_deg2_deg3"]
    assert int(t1[7][2]) == nm["transversal_fixed_order_plp"]
    assert int(t1[7][3]) == nm["transversal_non_iso_plp"]
    assert int(t1[7][4]) == nm["transversal_mismatches"]
    assert int(t1[8][1]) == nm["distinct_two_cut_rank3_bmax2"]
    assert int(t1[8][2]) == nm["two_cut_fixed_order_plp"]
    assert int(t1[8][3]) == nm["two_cut_non_iso_plp"]
    assert int(t1[8][4]) == nm["two_cut_mismatches"]

    # Check Table 2 (tab:families): infinite obstruction & sharpness families
    t2 = extract_table_rows(tex, "tab:families")
    assert len(t2) == 5, f"Expected 5 rows in tab:families, got {len(t2)}"
    prod = cert["theorem4_product_question"]["deg3_counterexample_family_n4_to_n8"]
    mn = cert["theorem5_symmetry_sharpness"]["Mn_n4_to_n10"]
    nn = cert["theorem5_symmetry_sharpness"]["Nn_n6_to_n10"]
    for idx, n in enumerate(range(4, 9)):
        row = t2[idx]
        assert int(row[0]) == n
        assert int(row[1]) == prod[str(n)]["base_count"]
        assert int(row[2]) == prod[str(n)]["F1_face_size"]
        assert int(row[3]) == mn[str(n)]["base_count"]
        if n >= 6:
            assert int(row[4]) == nn[str(n)]["base_count"]
        else:
            assert row[4] == "n/a"

    # Also check branding and zero-dash rules in paper/main.tex
    assert "Lluis Eriksson" in tex
    assert "Llu\\'is" not in tex and "Lluís" not in tex
    assert "\u2014" not in tex and "\u2013" not in tex

    print("TEX_PARITY_OK tables=2 rows=14")


if __name__ == "__main__":
    main()
