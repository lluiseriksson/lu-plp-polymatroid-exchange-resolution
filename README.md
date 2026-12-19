# Exchange-Theoretic and Polyhedral Characterization of Pruned Lattice Path Polymatroids: Resolution of Lu's Conjecture

**Author:** Lluis Eriksson (`editor@airr.science`)  
**Target Conjecture:** Dancheng Lu, *Discrete polymatroids satisfying a stronger symmetric exchange property*, Journal of Algebra 490 (2017), 21-54 (`arXiv:1412.4496v4`), Conjecture 1 (together with Example 2.5, Proposition 2.7, and the follow-up product question after Proposition 2.10).

## Summary of Results

1. **Theorem 1.1 (Fixed-Order Equivalence, All $n \ge 1$, All Ranks $d \ge 0$):** In the fixed linear order $1 < 2 < \dots < n$, a discrete polymatroid $\mathcal{P}$ on $[n]$ is a pruned lattice path (PLP) polymatroid if and only if it satisfies 2SSE, if and only if it satisfies LSSE, and if and only if it satisfies RSSE.
2. **Corollary 1.2 (Resolution of Lu's Conjecture 1 & Matroid Specialization):**
   - **(i)** Under the consistent existential-order interpretation, a discrete polymatroid is isomorphic to a PLP-polymatroid if and only if it satisfies 2SSE (equivalently LSSE, equivalently RSSE) in some linear order on $[n]$.
   - **(ii)** A loopless, coloopless matroid is a fixed-order bounding-path lattice path matroid if and only if it satisfies 2SSE (equivalently LSSE, equivalently RSSE) in that fixed order; every matroid (with arbitrary loops and coloops) is isomorphic to a lattice path matroid if and only if it satisfies 2SSE (equivalently LSSE, equivalently RSSE) in some linear order on $[n]$.
3. **Proposition 1.3 (Correction of Example 2.5 & Unconditional Proposition 2.7):** Exhibits the explicit witness $\mathbf{u} = (0,1,1,0)$, $\mathbf{v} = (1,0,0,1)$ showing $I = (x_1, x_3)(x_2, x_4)$ fails both LSSE ($i=2$) and RSSE ($i=3$) in $(1,2,3,4)$ (disproving the literal mixed-order reading of Lu's Conjecture 1 at $(n,d)=(4,2)$), and removes the auxiliary rank hypothesis in Lu's Proposition 2.7.
4. **Theorem 1.4 (Product Question: Fixed-Order Threshold $(4,2)$ and Isomorphism Threshold $(4,3)$):** Every product of two PLP-polymatroidal ideals with $n \le 3$ or total degree $d \le 2$ is isomorphic to a PLP-polymatroidal ideal (whereas fixed-order closure already fails at $(n,d)=(4,2)$ via $(x_1,x_3)(x_2,x_4)$). For every $n \ge 4$, the degree-$3$ product $(x_1, \dots, x_n)(x_1, x_2)(x_2, x_3)$ of two LP-polymatroidal ideals is not isomorphic to any PLP-polymatroidal ideal.
5. **Theorem 1.5 (Sharpness of Symmetry):** The rank-$2$ matroids $M_n$ ($n \ge 4$) and $N_n$ ($n \ge 6$, with $N_6 = B_{2,2}$) satisfy both LSAE and RSAE yet fail fixed-order PLP ($n \ge 4$) and isomorphism to a PLP-polymatroid ($n \ge 6$, sharp among matroids).

## Reproduction Commands

```bash
sha256sum --check SHA256SUMS
python3 verify/verify_zero_float.py --check
python3 verify/hp_check.py
python3 verify/check_tex_parity.py
pytest -v -W error
cd lean && lake build && lake env lean AuditAxioms.lean
```
