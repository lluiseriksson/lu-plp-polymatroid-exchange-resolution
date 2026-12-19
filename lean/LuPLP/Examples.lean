/-
  LuPLP/Examples.lean — Pure-Init Lean 4.36.0 all-dimension formalization of:
    1. Correction of Lu (2017, Example 2.5): I = (x1,x3)(x2,x4) fails LSSE & RSSE,
       while its (2,3)-transposition is a PLP-polymatroid.
    2. Product-Question Flacet Obstruction (Theorem 4, ALL n >= 4):
       No permutation of [n] maps both F1 = {0, 3..n-1} and F2 = {2, 3..n-1} into T_n.
    3. Sharpness of Symmetry (Theorem 5, ALL n >= 4 and ALL n >= 6):
       - M_n satisfies LSAE and RSAE yet fails LSSE and RSSE (all n >= 4).
       - N_n satisfies LSAE and RSAE yet no permutation maps its three 2-element
         flacets {0,1}, {2,3}, {4,5} into T_n (all n >= 6).

  Author: Lluis Eriksson
  Axiom budget: <= {propext, Quot.sound}.
-/

import LuPLP.Core

namespace LuPLP

/-! ## 1. The PLP admissible family T_n (prefixes, suffixes, singletons, co-singletons) -/

/-- A boolean subset `F : Fin n -> Bool` belongs to `T_n` if it is a prefix,
    suffix, singleton, or co-singleton. -/
def InTn {n : Nat} (F : Fin n -> Bool) : Prop :=
  (∀ i j : Fin n, F i = true -> F j = false -> i.val < j.val) ∨
  (∀ i j : Fin n, F i = true -> F j = false -> j.val < i.val) ∨
  (∃ p : Fin n, ∀ i : Fin n, F i = true -> i = p) ∨
  (∃ p : Fin n, ∀ i : Fin n, F i = false -> i = p)

/-! ## 2. Proposition 3: Correction of Lu (2017, Example 2.5) -/

/-- Base set of I = (x1, x3)(x2, x4) on Fin 4 (0-indexed: {0,2} x {1,3}). -/
def Ex25B (u : Fin 4 -> Nat) : Prop :=
  u ⟨0, by omega⟩ + u ⟨2, by omega⟩ = 1 ∧
  u ⟨1, by omega⟩ + u ⟨3, by omega⟩ = 1

/-- Explicit witness u = (0, 1, 1, 0) in Ex25B. -/
def ex25_u : Fin 4 -> Nat := fun k =>
  match k.val with
  | 0 => 0 | 1 => 1 | 2 => 1 | _ => 0

/-- Explicit witness v = (1, 0, 0, 1) in Ex25B. -/
def ex25_v : Fin 4 -> Nat := fun k =>
  match k.val with
  | 0 => 1 | 1 => 0 | 2 => 0 | _ => 1

theorem ex25_u_mem : Ex25B ex25_u := by
  unfold Ex25B ex25_u; simp

theorem ex25_v_mem : Ex25B ex25_v := by
  unfold Ex25B ex25_v; simp

/-- Lu's Example 2.5 ideal I = (x1, x3)(x2, x4) FAILS LSSE in order (1,2,3,4). -/
theorem example25_fails_lsse : ¬ HasLSSE 4 Ex25B := by
  intro hL
  have hi : ex25_u ⟨1, by omega⟩ > ex25_v ⟨1, by omega⟩ := by
    simp [ex25_u, ex25_v]
  have hpref : prefixSum ex25_u 1 < prefixSum ex25_v 1 := by
    simp [prefixSum, sumUpTo, ex25_u, ex25_v]
  obtain ⟨j, hjlt, _, hsw, _⟩ := hL ex25_u ex25_v ex25_u_mem ex25_v_mem ⟨1, by omega⟩ hi hpref
  have hj0 : j = ⟨0, by omega⟩ := by
    apply Fin.ext; simp at hjlt ⊢; omega
  rw [hj0] at hsw
  unfold Ex25B swapVec ex25_u at hsw
  simp at hsw

/-- Lu's Example 2.5 ideal I = (x1, x3)(x2, x4) ALSO FAILS RSSE in order (1,2,3,4). -/
theorem example25_fails_rsse : ¬ HasRSSE 4 Ex25B := by
  intro hR
  have hi : ex25_u ⟨2, by omega⟩ > ex25_v ⟨2, by omega⟩ := by
    simp [ex25_u, ex25_v]
  have hsuf : suffixSum ex25_u ⟨2, by omega⟩ < suffixSum ex25_v ⟨2, by omega⟩ := by
    simp [suffixSum, totalSum, closedPrefix, sumUpTo, ex25_u, ex25_v]
  obtain ⟨j, hjgt, _, hsw, _⟩ := hR ex25_u ex25_v ex25_u_mem ex25_v_mem ⟨2, by omega⟩ hi hsuf
  have hj3 : j = ⟨3, by omega⟩ := by
    apply Fin.ext; have := j.isLt; simp at hjgt ⊢; omega
  rw [hj3] at hsw
  unfold Ex25B swapVec ex25_u at hsw
  simp at hsw

/-- Transposing coordinates 1 and 2 (1-indexed: 2 and 3) yields the LP-polymatroid (x1,x2)(x3,x4). -/
def Ex25Swapped (u : Fin 4 -> Nat) : Prop :=
  u 0 + u 1 = 1 ∧ u 2 + u 3 = 1

theorem example25_swap23_is_plp :
    IsPLP 4 2
      (fun _ => 0)
      (fun _ => 1)
      (fun k => match k.val with | 0 => 0 | 1 => 1 | 2 => 1 | _ => 2)
      (fun k => match k.val with | 0 => 1 | 1 => 1 | 2 => 2 | _ => 2)
      Ex25Swapped := by
  intro u
  unfold Ex25Swapped totalSum closedPrefix
  constructor
  · rintro ⟨h01, h23⟩
    refine ⟨?_, ?_, ?_⟩
    · simp [sumUpTo]; omega
    · intro i
      match i with
      | ⟨0, _⟩ => change 0 ≤ u 0 ∧ u 0 ≤ 1; exact ⟨by omega, by omega⟩
      | ⟨1, _⟩ => change 0 ≤ u 1 ∧ u 1 ≤ 1; exact ⟨by omega, by omega⟩
      | ⟨2, _⟩ => change 0 ≤ u 2 ∧ u 2 ≤ 1; exact ⟨by omega, by omega⟩
      | ⟨3, _⟩ => change 0 ≤ u 3 ∧ u 3 ≤ 1; exact ⟨by omega, by omega⟩
    · intro i
      match i with
      | ⟨0, _⟩ => simp [sumUpTo]; omega
      | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => simp [sumUpTo]; exact ⟨by omega, by omega⟩
  · rintro ⟨htot, _, hpref⟩
    have h1 := hpref 1
    simp [sumUpTo] at htot h1
    exact ⟨by omega, by omega⟩

/-! ## 3. Theorem 4 (All n >= 4): Product-Question Flacet Obstruction -/

/--
  For ALL n >= 4, the two (n-2)-element flacets
    F1 = {0, 3, 4, ..., n-1}  and  F2 = {2, 3, 4, ..., n-1}
  of I_1 * I_2 = P_[1,n] * P_[1,2] * P_[2,3] cannot both be mapped into T_n
  by any bijection `pi : Fin n -> Fin n` (with inverse `piInv`).
-/
theorem product_flacet_obstruction_all_n (n : Nat) (hn : 4 <= n)
    (pi piInv : Fin n -> Fin n)
    (hL : ∀ k, piInv (pi k) = k) :
    let F1 : Fin n -> Bool := fun k => decide (k.val = 0 ∨ 3 <= k.val)
    let F2 : Fin n -> Bool := fun k => decide (2 <= k.val)
    ¬ (InTn (fun j => F1 (piInv j)) ∧ InTn (fun j => F2 (piInv j))) := by
  intro F1 F2 ⟨h1, h2⟩
  let e0 : Fin n := ⟨0, by omega⟩
  let e1 : Fin n := ⟨1, by omega⟩
  let e2 : Fin n := ⟨2, by omega⟩
  let e3 : Fin n := ⟨3, by omega⟩
  have hpi_inj : ∀ a b : Fin n, pi a = pi b -> a = b := by
    intro a b hab
    have := congrArg piInv hab
    rw [hL, hL] at this; exact this
  have h1_not_sing : ¬ (∃ p : Fin n, ∀ i : Fin n, F1 (piInv i) = true -> i = p) := by
    rintro ⟨p, hp⟩
    have h0 : pi e0 = p := hp (pi e0) (by simp [F1, hL, e0])
    have h3 : pi e3 = p := hp (pi e3) (by simp [F1, hL, e3])
    have heq := hpi_inj e0 e3 (h0.trans h3.symm)
    have : e0.val = e3.val := congrArg Fin.val heq
    simp [e0, e3] at this
  have h1_not_cosing : ¬ (∃ p : Fin n, ∀ i : Fin n, F1 (piInv i) = false -> i = p) := by
    rintro ⟨p, hp⟩
    have h1' : pi e1 = p := hp (pi e1) (by simp [F1, hL, e1])
    have h2' : pi e2 = p := hp (pi e2) (by simp [F1, hL, e2])
    have heq := hpi_inj e1 e2 (h1'.trans h2'.symm)
    have : e1.val = e2.val := congrArg Fin.val heq
    simp [e1, e2] at this
  have h2_not_sing : ¬ (∃ p : Fin n, ∀ i : Fin n, F2 (piInv i) = true -> i = p) := by
    rintro ⟨p, hp⟩
    have h2' : pi e2 = p := hp (pi e2) (by simp [F2, hL, e2])
    have h3' : pi e3 = p := hp (pi e3) (by simp [F2, hL, e3])
    have heq := hpi_inj e2 e3 (h2'.trans h3'.symm)
    have : e2.val = e3.val := congrArg Fin.val heq
    simp [e2, e3] at this
  have h2_not_cosing : ¬ (∃ p : Fin n, ∀ i : Fin n, F2 (piInv i) = false -> i = p) := by
    rintro ⟨p, hp⟩
    have h0' : pi e0 = p := hp (pi e0) (by simp [F2, hL, e0])
    have h1' : pi e1 = p := hp (pi e1) (by simp [F2, hL, e1])
    have heq := hpi_inj e0 e1 (h0'.trans h1'.symm)
    have : e0.val = e1.val := congrArg Fin.val heq
    simp [e0, e1] at this
  have h1ps : (∀ i j : Fin n, F1 (piInv i) = true -> F1 (piInv j) = false -> i.val < j.val) ∨
              (∀ i j : Fin n, F1 (piInv i) = true -> F1 (piInv j) = false -> j.val < i.val) := by
    rcases h1 with a | b | c | d
    · exact Or.inl a
    · exact Or.inr b
    · exact absurd c h1_not_sing
    · exact absurd d h1_not_cosing
  have h2ps : (∀ i j : Fin n, F2 (piInv i) = true -> F2 (piInv j) = false -> i.val < j.val) ∨
              (∀ i j : Fin n, F2 (piInv i) = true -> F2 (piInv j) = false -> j.val < i.val) := by
    rcases h2 with a | b | c | d
    · exact Or.inl a
    · exact Or.inr b
    · exact absurd c h2_not_sing
    · exact absurd d h2_not_cosing
  have hF1_e0 : F1 (piInv (pi e0)) = true := by simp [F1, hL, e0]
  have hF1_e1 : F1 (piInv (pi e1)) = false := by simp [F1, hL, e1]
  have hF1_e2 : F1 (piInv (pi e2)) = false := by simp [F1, hL, e2]
  have hF1_e3 : F1 (piInv (pi e3)) = true := by simp [F1, hL, e3]
  have hF2_e0 : F2 (piInv (pi e0)) = false := by simp [F2, hL, e0]
  have hF2_e1 : F2 (piInv (pi e1)) = false := by simp [F2, hL, e1]
  have hF2_e2 : F2 (piInv (pi e2)) = true := by simp [F2, hL, e2]
  have hF2_e3 : F2 (piInv (pi e3)) = true := by simp [F2, hL, e3]
  rcases h1ps with h1p | h1s <;> rcases h2ps with h2p | h2s
  · have ha := h1p (pi e0) (pi e2) hF1_e0 hF1_e2
    have hb := h2p (pi e2) (pi e0) hF2_e2 hF2_e0
    omega
  · have ha := h1p (pi e3) (pi e1) hF1_e3 hF1_e1
    have hb := h2s (pi e3) (pi e1) hF2_e3 hF2_e1
    omega
  · have ha := h1s (pi e3) (pi e1) hF1_e3 hF1_e1
    have hb := h2p (pi e3) (pi e1) hF2_e3 hF2_e1
    omega
  · have ha := h1s (pi e0) (pi e2) hF1_e0 hF1_e2
    have hb := h2s (pi e2) (pi e0) hF2_e2 hF2_e0
    omega

/-! ## 4. Theorem 5 (All n >= 4 & All n >= 6): Sharpness of Symmetry (LSAE/RSAE vs LSSE/RSSE) -/

/-- Characteristic vector of a 2-element subset `{a, b}` (`a < b`). -/
def pairVec {n : Nat} (a b : Fin n) : Fin n -> Nat :=
  fun k => (if k = a then 1 else 0) + (if k = b then 1 else 0)

theorem revVec_pairVec {n : Nat} (a b : Fin n) :
    revVec (pairVec a b) = pairVec (revIdx b) (revIdx a) := by
  funext k
  simp only [revVec, pairVec]
  have h1 : (revIdx k = a) ↔ (k = revIdx a) := by
    constructor <;> intro h
    · rw [← h, revIdx_revIdx]
    · rw [h, revIdx_revIdx]
  have h2 : (revIdx k = b) ↔ (k = revIdx b) := by
    constructor <;> intro h
    · rw [← h, revIdx_revIdx]
    · rw [h, revIdx_revIdx]
  have e1 : (if revIdx k = a then 1 else 0) = (if k = revIdx a then 1 else 0) := by
    by_cases h : k = revIdx a
    · simp [h, revIdx_revIdx]
    · have hr : revIdx k ≠ a := fun hx => h (h1.mp hx); simp [h, hr]
  have e2 : (if revIdx k = b then 1 else 0) = (if k = revIdx b then 1 else 0) := by
    by_cases h : k = revIdx b
    · simp [h, revIdx_revIdx]
    · have hr : revIdx k ≠ b := fun hx => h (h2.mp hx); simp [h, hr]
  rw [e1, e2, Nat.add_comm]

theorem sumUpTo_pairVec {n : Nat} (a b : Fin n) (hab : a.val < b.val) (k : Nat) :
    sumUpTo (pairVec a b) k =
    (if a.val < k then 1 else 0) + (if b.val < k then 1 else 0) := by
  induction k with
  | zero => simp [sumUpTo]
  | succ k ih =>
    simp only [sumUpTo]
    rw [ih]
    by_cases hk : k < n
    · simp only [hk, dite_true, pairVec]
      have ha_step : (if a.val < k then 1 else 0) + (if (⟨k, hk⟩ : Fin n) = a then 1 else 0) =
          (if a.val < k + 1 then 1 else 0) := by
        by_cases h1 : a.val < k
        · have hne : (⟨k, hk⟩ : Fin n) ≠ a := by intro h; have := congrArg Fin.val h; simp at this; omega
          have h2 : a.val < k + 1 := Nat.lt_succ_of_lt h1
          simp [h1, hne, h2]
        · by_cases h2 : a.val = k
          · have heq : (⟨k, hk⟩ : Fin n) = a := Fin.ext h2.symm
            have h3 : a.val < k + 1 := by omega
            simp [h1, heq, h3]
          · have hne : (⟨k, hk⟩ : Fin n) ≠ a := by intro h; have := congrArg Fin.val h; simp at this; omega
            have h3 : ¬ (a.val < k + 1) := by omega
            simp [h1, hne, h3]
      have hb_step : (if b.val < k then 1 else 0) + (if (⟨k, hk⟩ : Fin n) = b then 1 else 0) =
          (if b.val < k + 1 then 1 else 0) := by
        by_cases h1 : b.val < k
        · have hne : (⟨k, hk⟩ : Fin n) ≠ b := by intro h; have := congrArg Fin.val h; simp at this; omega
          have h2 : b.val < k + 1 := Nat.lt_succ_of_lt h1
          simp [h1, hne, h2]
        · by_cases h2 : b.val = k
          · have heq : (⟨k, hk⟩ : Fin n) = b := Fin.ext h2.symm
            have h3 : b.val < k + 1 := by omega
            simp [h1, heq, h3]
          · have hne : (⟨k, hk⟩ : Fin n) ≠ b := by intro h; have := congrArg Fin.val h; simp at this; omega
            have h3 : ¬ (b.val < k + 1) := by omega
            simp [h1, hne, h3]
      omega
    · have ha1 : a.val < k := by have := a.isLt; omega
      have hb1 : b.val < k := by have := b.isLt; omega
      have ha2 : a.val < k + 1 := Nat.lt_succ_of_lt ha1
      have hb2 : b.val < k + 1 := Nat.lt_succ_of_lt hb1
      simp [hk, ha1, hb1, ha2, hb2]

/-- Rank-2 matroid with forbidden pairs specified by a decidable symmetric irreflexive relation `bad`. -/
def AdjPairMatroid (n : Nat) (bad : Fin n -> Fin n -> Bool) (u : Fin n -> Nat) : Prop :=
  ∃ a b : Fin n, a.val < b.val ∧ bad a b = false ∧ u = pairVec a b

/-- Every rank-2 matroid whose parallel classes are disjoint adjacent pairs satisfies LSAE. -/
theorem adjPairMatroid_lsae (n : Nat) (bad : Fin n -> Fin n -> Bool)
    (hBadSym : ∀ x y, bad x y = bad y x)
    (hBadAdj : ∀ x y, bad x y = true -> x.val + 1 = y.val ∨ y.val + 1 = x.val)
    (hBadDisj : ∀ x y z, bad x y = true -> bad x z = true -> y = z) :
    HasLSAE n (AdjPairMatroid n bad) := by
  intro u v hu hv i hugv hpref
  rcases hu with ⟨a, b, hab, hnab, rfl⟩
  rcases hv with ⟨c, d, hcd, hncd, rfl⟩
  have hi_ab : i = a ∨ i = b := by
    by_cases h1 : i = a
    · exact Or.inl h1
    · by_cases h2 : i = b
      · exact Or.inr h2
      · exfalso; simp [pairVec, h1, h2] at hugv
  have hpu := sumUpTo_pairVec a b hab i.val
  have hpv := sumUpTo_pairVec c d hcd i.val
  unfold prefixSum at hpref
  rw [hpu, hpv] at hpref
  have hswap_a : ∀ j : Fin n, j ≠ b -> j.val < a.val -> bad j b = false ->
      AdjPairMatroid n bad (swapVec (pairVec a b) a j) := by
    intro j hjb hja hnb
    refine ⟨j, b, by omega, hnb, ?_⟩
    funext k
    simp only [swapVec, pairVec]
    have hab_ne : a ≠ b := by intro h; subst h; omega
    have hja_ne : j ≠ a := by intro h; subst h; omega
    by_cases hka : k = a
    · subst hka; simp [hab_ne, hja_ne.symm]
    · by_cases hkj : k = j
      · subst hkj; simp [hka, hjb]
      · simp [hka, hkj]
  have hswap_b : ∀ j : Fin n, j ≠ a -> j ≠ b -> bad a j = false ->
      AdjPairMatroid n bad (swapVec (pairVec a b) b j) := by
    intro j hja hjb hnb1
    have hnb2 : bad j a = false := by rw [hBadSym]; exact hnb1
    by_cases haj : a.val < j.val
    · refine ⟨a, j, haj, hnb1, ?_⟩
      funext k
      simp only [swapVec, pairVec]
      have hab_ne : a ≠ b := by intro h; subst h; omega
      by_cases hkb : k = b
      · subst hkb; simp [hab_ne.symm, hjb.symm]
      · by_cases hkj : k = j
        · subst hkj; simp [hkb]
        · simp [hkb, hkj]
    · have hja_lt : j.val < a.val := by
        have hne_v : j.val ≠ a.val := fun h => hja (Fin.ext h)
        omega
      refine ⟨j, a, hja_lt, hnb2, ?_⟩
      funext k
      simp only [swapVec, pairVec]
      have hab_ne : a ≠ b := by intro h; subst h; omega
      by_cases hkb : k = b
      · subst hkb; simp [hab_ne.symm, hjb.symm]
      · by_cases hkj : k = j
        · subst hkj; simp [hkb, hja]
        · simp [hkb, hkj]
  rcases hi_ab with hia | hib
  · -- i = a: prefixSum u i = 0, so prefixSum v i >= 1, hence c < i < b -> b - c >= 2
    subst hia
    have hci : c.val < i.val := by
      have hii : ¬ (i.val < i.val) := Nat.lt_irrefl _
      have hbi : ¬ (b.val < i.val) := by omega
      simp only [hii, hbi, ↓reduceIte] at hpref
      by_cases hc : c.val < i.val
      · exact hc
      · have hd : ¬ (d.val < i.val) := by omega
        simp only [hc, hd, ↓reduceIte] at hpref; omega
    have hcb_ne : c ≠ b := by intro h; subst h; omega
    have hcb_not_bad : bad c b = false := by
      cases hcb : bad c b
      · rfl
      · exfalso; have hadj := hBadAdj c b hcb; omega
    refine ⟨c, hci, ?_, hswap_a c hcb_ne hci hcb_not_bad⟩
    have hcd_ne : c ≠ d := by intro h; subst h; omega
    have hci_ne : c ≠ i := by intro h; subst h; omega
    simp [pairVec, hci_ne, hcb_ne, hcd_ne]
  · -- i = b: prefixSum u i = 1, so prefixSum v i = 2, hence c < d < i
    subst hib
    have hdi : d.val < i.val := by
      have hii : ¬ (i.val < i.val) := Nat.lt_irrefl _
      simp only [hab, hii, ↓reduceIte] at hpref
      by_cases hd : d.val < i.val
      · exact hd
      · simp only [hd, ↓reduceIte] at hpref
        by_cases hc : c.val < i.val
        · simp only [hc, ↓reduceIte] at hpref; omega
        · simp only [hc, ↓reduceIte] at hpref; omega
    have hci : c.val < i.val := by omega
    have hcd_ne : c ≠ d := by intro h; subst h; omega
    have hci_ne : c ≠ i := by intro h; subst h; omega
    have hdi_ne : d ≠ i := by intro h; subst h; omega
    by_cases hac : a = c
    · subst hac
      have hda_ne : d ≠ a := hcd_ne.symm
      refine ⟨d, hdi, ?_, hswap_b d hda_ne hdi_ne hncd⟩
      simp [pairVec, hda_ne, hdi_ne]
    · by_cases had : a = d
      · subst had
        have hca_ne : c ≠ a := hcd_ne
        have hnad : bad a c = false := by rw [hBadSym]; exact hncd
        refine ⟨c, hci, ?_, hswap_b c hca_ne hci_ne hnad⟩
        simp [pairVec, hca_ne, hci_ne]
      · have hca_ne : c ≠ a := fun h => hac h.symm
        have hda_ne : d ≠ a := fun h => had h.symm
        cases hbac : bad a c
        · refine ⟨c, hci, ?_, hswap_b c hca_ne hci_ne hbac⟩
          simp [pairVec, hca_ne, hci_ne, hcd_ne]
        · have hbad_d : bad a d = false := by
            cases hbad : bad a d
            · rfl
            · exfalso; exact hcd_ne (hBadDisj a c d hbac hbad)
          refine ⟨d, hdi, ?_, hswap_b d hda_ne hdi_ne hbad_d⟩
          simp [pairVec, hda_ne, hdi_ne, hcd_ne.symm]

/-- Reversal preserves the adjacent-disjoint-pairs hypothesis, giving RSAE for ALL such matroids. -/
theorem adjPairMatroid_rsae (n : Nat) (bad : Fin n -> Fin n -> Bool)
    (hBadSym : ∀ x y, bad x y = bad y x)
    (hBadAdj : ∀ x y, bad x y = true -> x.val + 1 = y.val ∨ y.val + 1 = x.val)
    (hBadDisj : ∀ x y z, bad x y = true -> bad x z = true -> y = z) :
    HasRSAE n (AdjPairMatroid n bad) := by
  rw [rsae_iff_lsae_rev]
  let badRev : Fin n -> Fin n -> Bool := fun x y => bad (revIdx x) (revIdx y)
  have heq : (fun u => AdjPairMatroid n bad (revVec u)) = AdjPairMatroid n badRev := by
    funext u
    apply propext
    constructor
    · rintro ⟨a, b, hab, hnab, hu⟩
      refine ⟨revIdx b, revIdx a, ?_, ?_, ?_⟩
      · simp [revIdx]; omega
      · simp only [badRev, revIdx_revIdx]; rw [hBadSym]; exact hnab
      · have h1 := congrArg revVec hu
        rw [revVec_revVec, revVec_pairVec] at h1
        exact h1
    · rintro ⟨a, b, hab, hnab, hu⟩
      refine ⟨revIdx b, revIdx a, ?_, ?_, ?_⟩
      · simp [revIdx]; omega
      · simp only [badRev] at hnab; rw [hBadSym]; exact hnab
      · subst hu; rw [revVec_pairVec]
  rw [heq]
  apply adjPairMatroid_lsae n badRev
  · intro x y; exact hBadSym (revIdx x) (revIdx y)
  · intro x y h
    have hadj := hBadAdj (revIdx x) (revIdx y) h
    simp [revIdx] at hadj
    omega
  · intro x y z hy hz
    have h1 := hBadDisj (revIdx x) (revIdx y) (revIdx z) hy hz
    have h2 := congrArg revIdx h1
    simpa [revIdx_revIdx] using h2

/-! ### 4a. Concrete Family M_n (ALL n >= 4): forbids {1, 2} (1-indexed: {2, 3}) -/

def badM (n : Nat) (x y : Fin n) : Bool :=
  decide ((x.val = 1 ∧ y.val = 2) ∨ (x.val = 2 ∧ y.val = 1))

def MnBase (n : Nat) : (Fin n -> Nat) -> Prop :=
  AdjPairMatroid n (badM n)

theorem mn_satisfies_lsae_and_rsae_all_n (n : Nat) :
    HasLSAE n (MnBase n) ∧ HasRSAE n (MnBase n) := by
  have hSym : ∀ x y : Fin n, badM n x y = badM n y x := by
    intro x y; unfold badM
    by_cases h1 : x.val = 1 ∧ y.val = 2 <;> by_cases h2 : x.val = 2 ∧ y.val = 1
    · simp [h1]
    · simp [h1]
    · simp [h2]
    · have h3 : ¬ (y.val = 1 ∧ x.val = 2) := fun h => h2 ⟨h.2, h.1⟩
      have h4 : ¬ (y.val = 2 ∧ x.val = 1) := fun h => h1 ⟨h.2, h.1⟩
      simp [h1, h2, h3, h4]
  have hAdj : ∀ x y : Fin n, badM n x y = true -> x.val + 1 = y.val ∨ y.val + 1 = x.val := by
    intro x y h; unfold badM at h; simp at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hDisj : ∀ x y z : Fin n, badM n x y = true -> badM n x z = true -> y = z := by
    intro x y z hy hz; unfold badM at hy hz; simp at hy hz; apply Fin.ext; omega
  exact ⟨adjPairMatroid_lsae n (badM n) hSym hAdj hDisj,
         adjPairMatroid_rsae n (badM n) hSym hAdj hDisj⟩

theorem mn_fails_lsse_and_rsse_all_n (n : Nat) (hn : 4 <= n) :
    ¬ HasLSSE n (MnBase n) ∧ ¬ HasRSSE n (MnBase n) := by
  let e0 : Fin n := ⟨0, by omega⟩
  let e1 : Fin n := ⟨1, by omega⟩
  let e2 : Fin n := ⟨2, by omega⟩
  let e3 : Fin n := ⟨3, by omega⟩
  have hu : MnBase n (pairVec e1 e3) := ⟨e1, e3, by simp [e1, e3], by simp [badM, e1, e3], rfl⟩
  have hv : MnBase n (pairVec e0 e2) := ⟨e0, e2, by simp [e0, e2], by simp [badM, e0, e2], rfl⟩
  constructor
  · intro hL
    have hi : pairVec e1 e3 e1 > pairVec e0 e2 e1 := by simp [pairVec, e0, e1, e2, e3]
    have hpref : prefixSum (pairVec e1 e3) e1.val < prefixSum (pairVec e0 e2) e1.val := by
      unfold prefixSum
      rw [sumUpTo_pairVec e1 e3 (by simp [e1, e3]), sumUpTo_pairVec e0 e2 (by simp [e0, e2])]
      simp [e0, e1, e2, e3]
    obtain ⟨j, hjlt, _, _, hsw2⟩ := hL (pairVec e1 e3) (pairVec e0 e2) hu hv e1 hi hpref
    have hj0 : j = e0 := by apply Fin.ext; simp [e0, e1] at hjlt ⊢; omega
    subst hj0
    -- swapVec (pairVec e0 e2) e0 e1 = pairVec e1 e2, which is NOT in MnBase n!
    rcases hsw2 with ⟨a, b, hab, hnab, heq⟩
    have h1 := congrFun heq e1
    have h2 := congrFun heq e2
    simp only [swapVec, pairVec, e0, e1, e2] at h1 h2
    -- Force a = e1 and b = e2
    have ha1 : a = e1 ∨ b = e1 := by
      by_cases h1a : e1 = a
      · exact Or.inl h1a.symm
      · by_cases h1b : e1 = b
        · exact Or.inr h1b.symm
        · exfalso; simp [h1a, h1b, e1] at h1
    have ha2 : a = e2 ∨ b = e2 := by
      by_cases h2a : e2 = a
      · exact Or.inl h2a.symm
      · by_cases h2b : e2 = b
        · exact Or.inr h2b.symm
        · exfalso; simp [h2a, h2b, e2] at h2
    rcases ha1 with rfl | rfl <;> rcases ha2 with h_eq | h_eq2
    · have hv := congrArg Fin.val h_eq; simp [e1, e2] at hv
    · subst h_eq2; simp [badM, e1, e2] at hnab
    · subst h_eq; simp [e1, e2] at hab
    · have hv := congrArg Fin.val h_eq2; simp [e1, e2] at hv
  · intro hR
    have hi : pairVec e0 e2 e2 > pairVec e1 e3 e2 := by simp [pairVec, e0, e1, e2, e3]
    have hsuf : suffixSum (pairVec e0 e2) e2 < suffixSum (pairVec e1 e3) e2 := by
      unfold suffixSum totalSum closedPrefix
      rw [sumUpTo_pairVec e0 e2 (by simp [e0, e2]), sumUpTo_pairVec e0 e2 (by simp [e0, e2]),
          sumUpTo_pairVec e1 e3 (by simp [e1, e3]), sumUpTo_pairVec e1 e3 (by simp [e1, e3])]
      have h0n : 0 < n := by omega
      have h1n : 1 < n := by omega
      have h2n : 2 < n := by omega
      have h3n : 3 < n := by omega
      simp [e0, e1, e2, e3, h0n, h1n, h2n, h3n]
    obtain ⟨j, hjgt, hjlt_uv, _, hsw2⟩ := hR (pairVec e0 e2) (pairVec e1 e3) hv hu e2 hi hsuf
    have hj3 : j = e3 := by
      by_cases h : j = e3
      · exact h
      · exfalso
        have h1 : j ≠ e1 := by intro heq; subst heq; simp [e1, e2] at hjgt
        simp [pairVec, h, h1] at hjlt_uv
    subst hj3
    rcases hsw2 with ⟨a, b, hab, hnab, heq⟩
    have h1 := congrFun heq e1
    have h2 := congrFun heq e2
    simp only [swapVec, pairVec, e1, e2, e3] at h1 h2
    have ha1 : a = e1 ∨ b = e1 := by
      by_cases h1a : e1 = a
      · exact Or.inl h1a.symm
      · by_cases h1b : e1 = b
        · exact Or.inr h1b.symm
        · exfalso; simp [h1a, h1b, e1] at h1
    have ha2 : a = e2 ∨ b = e2 := by
      by_cases h2a : e2 = a
      · exact Or.inl h2a.symm
      · by_cases h2b : e2 = b
        · exact Or.inr h2b.symm
        · exfalso; simp [h2a, h2b, e2] at h2
    rcases ha1 with rfl | rfl <;> rcases ha2 with h_eq | h_eq2
    · have hv := congrArg Fin.val h_eq; simp [e1, e2] at hv
    · subst h_eq2; simp [badM, e1, e2] at hnab
    · subst h_eq; simp [e1, e2] at hab
    · have hv := congrArg Fin.val h_eq2; simp [e1, e2] at hv

/-! ### 4b. Concrete Family N_n (ALL n >= 6): forbids {0,1}, {2,3}, {4,5} -/

def badN (n : Nat) (x y : Fin n) : Bool :=
  decide ((x.val = 0 ∧ y.val = 1) ∨ (x.val = 1 ∧ y.val = 0) ∨
          (x.val = 2 ∧ y.val = 3) ∨ (x.val = 3 ∧ y.val = 2) ∨
          (x.val = 4 ∧ y.val = 5) ∨ (x.val = 5 ∧ y.val = 4))

def NnBase (n : Nat) : (Fin n -> Nat) -> Prop :=
  AdjPairMatroid n (badN n)

theorem nn_satisfies_lsae_and_rsae_all_n (n : Nat) :
    HasLSAE n (NnBase n) ∧ HasRSAE n (NnBase n) := by
  have hSym : ∀ x y : Fin n, badN n x y = badN n y x := by
    intro x y; unfold badN
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inr (Or.inl ⟨h2, h1⟩)
      · exact Or.inl ⟨h2, h1⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩)))
      · exact Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, h1⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))))
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inr (Or.inl ⟨h2, h1⟩)
      · exact Or.inl ⟨h2, h1⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩)))
      · exact Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, h1⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))))
  have hAdj : ∀ x y : Fin n, badN n x y = true -> x.val + 1 = y.val ∨ y.val + 1 = x.val := by
    intro x y h; unfold badN at h; simp at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hDisj : ∀ x y z : Fin n, badN n x y = true -> badN n x z = true -> y = z := by
    intro x y z hy hz; unfold badN at hy hz; simp at hy hz; apply Fin.ext; omega
  exact ⟨adjPairMatroid_lsae n (badN n) hSym hAdj hDisj,
         adjPairMatroid_rsae n (badN n) hSym hAdj hDisj⟩

/--
  For ALL n >= 6, no bijection `pi : Fin n -> Fin n` (with inverse `piInv`) can map
  all three disjoint 2-element flacets P0 = {0,1}, P1 = {2,3}, P2 = {4,5} into T_n!
-/
theorem nn_three_flacets_obstruction_all_n (n : Nat) (hn : 6 <= n)
    (pi piInv : Fin n -> Fin n)
    (hL : ∀ k, piInv (pi k) = k) :
    let P0 : Fin n -> Bool := fun k => decide (k.val = 0 ∨ k.val = 1)
    let P1 : Fin n -> Bool := fun k => decide (k.val = 2 ∨ k.val = 3)
    let P2 : Fin n -> Bool := fun k => decide (k.val = 4 ∨ k.val = 5)
    ¬ (InTn (fun j => P0 (piInv j)) ∧
       InTn (fun j => P1 (piInv j)) ∧
       InTn (fun j => P2 (piInv j))) := by
  intro P0 P1 P2 ⟨h0, h1, h2⟩
  let e0 : Fin n := ⟨0, by omega⟩
  let e1 : Fin n := ⟨1, by omega⟩
  let e2 : Fin n := ⟨2, by omega⟩
  let e3 : Fin n := ⟨3, by omega⟩
  let e4 : Fin n := ⟨4, by omega⟩
  let e5 : Fin n := ⟨5, by omega⟩
  have hpi_inj : ∀ a b : Fin n, pi a = pi b -> a = b := by
    intro a b hab
    have := congrArg piInv hab; rw [hL, hL] at this; exact this
  -- Helper: any 2-element subset {a,b} missing {c,d} in T_n must be a prefix or suffix!
  have toPS : ∀ (P : Fin n -> Bool) (a b c d : Fin n),
      a ≠ b -> c ≠ d -> P a = true -> P b = true -> P c = false -> P d = false ->
      InTn (fun j => P (piInv j)) ->
      (∀ i j : Fin n, P (piInv i) = true -> P (piInv j) = false -> i.val < j.val) ∨
      (∀ i j : Fin n, P (piInv i) = true -> P (piInv j) = false -> j.val < i.val) := by
    intro P a b c d hab hcd hPa hPb hPc hPd hIn
    rcases hIn with hp | hs | ⟨p, hsing⟩ | ⟨p, hcos⟩
    · exact Or.inl hp
    · exact Or.inr hs
    · exfalso
      have h1' := hsing (pi a) (by dsimp only; rw [hL]; exact hPa)
      have h2' := hsing (pi b) (by dsimp only; rw [hL]; exact hPb)
      exact hab (hpi_inj a b (h1'.trans h2'.symm))
    · exfalso
      have h1' := hcos (pi c) (by dsimp only; rw [hL]; exact hPc)
      have h2' := hcos (pi d) (by dsimp only; rw [hL]; exact hPd)
      exact hcd (hpi_inj c d (h1'.trans h2'.symm))
  have ps0 := toPS P0 e0 e1 e2 e3 (by intro h; have := congrArg Fin.val h; simp [e0,e1] at this)
                (by intro h; have := congrArg Fin.val h; simp [e2,e3] at this)
                (by simp [P0, e0]) (by simp [P0, e1]) (by simp [P0, e2]) (by simp [P0, e3]) h0
  have ps1 := toPS P1 e2 e3 e0 e1 (by intro h; have := congrArg Fin.val h; simp [e2,e3] at this)
                (by intro h; have := congrArg Fin.val h; simp [e0,e1] at this)
                (by simp [P1, e2]) (by simp [P1, e3]) (by simp [P1, e0]) (by simp [P1, e1]) h1
  have ps2 := toPS P2 e4 e5 e0 e1 (by intro h; have := congrArg Fin.val h; simp [e4,e5] at this)
                (by intro h; have := congrArg Fin.val h; simp [e0,e1] at this)
                (by simp [P2, e4]) (by simp [P2, e5]) (by simp [P2, e0]) (by simp [P2, e1]) h2
  -- Pigeonhole among 3 pairwise disjoint sets into 2 buckets {prefix, suffix}:
  -- Two of P0, P1, P2 are both prefixes OR both suffixes, immediately contradicting!
  rcases ps0 with p0 | s0 <;> rcases ps1 with p1 | s1 <;> rcases ps2 with p2 | s2
  · have a := p0 (pi e0) (pi e2) (by simp [P0, hL, e0]) (by simp [P0, hL, e2])
    have b := p1 (pi e2) (pi e0) (by simp [P1, hL, e2]) (by simp [P1, hL, e0])
    omega
  · have a := p0 (pi e0) (pi e2) (by simp [P0, hL, e0]) (by simp [P0, hL, e2])
    have b := p1 (pi e2) (pi e0) (by simp [P1, hL, e2]) (by simp [P1, hL, e0])
    omega
  · have a := p0 (pi e0) (pi e4) (by simp [P0, hL, e0]) (by simp [P0, hL, e4])
    have b := p2 (pi e4) (pi e0) (by simp [P2, hL, e4]) (by simp [P2, hL, e0])
    omega
  · have a := s1 (pi e2) (pi e4) (by simp [P1, hL, e2]) (by simp [P1, hL, e4])
    have b := s2 (pi e4) (pi e2) (by simp [P2, hL, e4]) (by simp [P2, hL, e2])
    omega
  · have a := p1 (pi e2) (pi e4) (by simp [P1, hL, e2]) (by simp [P1, hL, e4])
    have b := p2 (pi e4) (pi e2) (by simp [P2, hL, e4]) (by simp [P2, hL, e2])
    omega
  · have a := s0 (pi e0) (pi e4) (by simp [P0, hL, e0]) (by simp [P0, hL, e4])
    have b := s2 (pi e4) (pi e0) (by simp [P2, hL, e4]) (by simp [P2, hL, e0])
    omega
  · have a := s0 (pi e0) (pi e2) (by simp [P0, hL, e0]) (by simp [P0, hL, e2])
    have b := s1 (pi e2) (pi e0) (by simp [P1, hL, e2]) (by simp [P1, hL, e0])
    omega
  · have a := s0 (pi e0) (pi e2) (by simp [P0, hL, e0]) (by simp [P0, hL, e2])
    have b := s1 (pi e2) (pi e0) (by simp [P1, hL, e2]) (by simp [P1, hL, e0])
    omega

end LuPLP
