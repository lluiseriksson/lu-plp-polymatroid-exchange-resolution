/-
  LuPLP/Core.lean — Pure-Init Lean 4.36.0 all-dimension formalization of the
  combinatorial and exchange-theoretic core resolving Dancheng Lu's Conjecture 1
  (Journal of Algebra 490 (2017), 21-54; arXiv:1412.4496v4).

  Author: Lluis Eriksson
  Axiom budget: <= {propext, Quot.sound} (zero Classical.choice, zero sorry,
  zero native_decide / ofReduceBool).
-/

namespace LuPLP

/-! ## 1. Vector sums, coordinate swaps, and reversal -/

/-- Sum of `f 0 + ... + f (k - 1)` (terms with index `>= n` contribute `0`). -/
def sumUpTo {n : Nat} (f : Fin n -> Nat) : Nat -> Nat
  | 0 => 0
  | k + 1 => sumUpTo f k + (if h : k < n then f ⟨k, h⟩ else 0)

/-- Prefix sum `u 0 + ... + u (k - 1)` (strictly before `k`). -/
def prefixSum {n : Nat} (u : Fin n -> Nat) (k : Nat) : Nat :=
  sumUpTo u k

/-- Closed prefix sum `u 0 + ... + u i`. -/
def closedPrefix {n : Nat} (u : Fin n -> Nat) (i : Fin n) : Nat :=
  sumUpTo u (i.val + 1)

/-- Total sum `u 0 + ... + u (n - 1)`. -/
def totalSum {n : Nat} (u : Fin n -> Nat) : Nat :=
  sumUpTo u n

/-- Sum of `u` over a boolean indicator set `F : Fin n -> Bool`. -/
def setSum {n : Nat} (u : Fin n -> Nat) (F : Fin n -> Bool) : Nat :=
  sumUpTo (fun j => if F j then u j else 0) n

/-- Suffix sum strictly after `i`: `u (i+1) + ... + u (n-1)`. -/
def suffixSum {n : Nat} (u : Fin n -> Nat) (i : Fin n) : Nat :=
  totalSum u - closedPrefix u i

/-- Reversal of an index in `Fin n`. -/
def revIdx {n : Nat} (k : Fin n) : Fin n :=
  ⟨n - 1 - k.val, by omega⟩

theorem revIdx_revIdx {n : Nat} (k : Fin n) : revIdx (revIdx k) = k := by
  apply Fin.ext
  simp [revIdx]
  omega

/-- Coordinate reversal of a vector `u : Fin n -> Nat`. -/
def revVec {n : Nat} (u : Fin n -> Nat) : Fin n -> Nat :=
  fun k => u (revIdx k)

theorem revVec_revVec {n : Nat} (u : Fin n -> Nat) : revVec (revVec u) = u := by
  funext k
  simp [revVec, revIdx_revIdx]

/-- Elementary exchange `u - e_i + e_j` (for `i != j` and `u i >= 1`). -/
def swapVec {n : Nat} (u : Fin n -> Nat) (i j : Fin n) : Fin n -> Nat :=
  fun k =>
    if k = i then u i - 1
    else if k = j then u j + 1
    else u k

/-! ## 2. Basic sum lemmas -/

theorem sumUpTo_zero_fn {n : Nat} (k : Nat) : sumUpTo (fun _ : Fin n => 0) k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [sumUpTo, ih]

theorem sumUpTo_congr {n : Nat} {f g : Fin n -> Nat} (k : Nat)
    (h : ∀ j : Fin n, j.val < k -> f j = g j) :
    sumUpTo f k = sumUpTo g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumUpTo]
    rw [ih (fun j hj => h j (Nat.lt_succ_of_lt hj))]
    by_cases hk : k < n
    · simp only [hk, dite_true]
      rw [h ⟨k, hk⟩ (Nat.lt_succ_self k)]
    · simp [hk]

theorem sumUpTo_le_sumUpTo {n : Nat} (f g : Fin n -> Nat) (k : Nat)
    (h : ∀ j : Fin n, j.val < k -> f j <= g j) :
    sumUpTo f k <= sumUpTo g k := by
  induction k with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [sumUpTo]
    have h1 := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    by_cases hk : k < n
    · simp only [hk, dite_true]
      exact Nat.add_le_add h1 (h ⟨k, hk⟩ (Nat.lt_succ_self k))
    · simp only [hk, dite_false, Nat.add_zero]
      exact h1

theorem sumUpTo_mono {n : Nat} (f : Fin n -> Nat) {a b : Nat} (hab : a <= b) :
    sumUpTo f a <= sumUpTo f b := by
  induction b with
  | zero =>
    have ha : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha; exact Nat.le_refl 0
  | succ b ih =>
    by_cases h : a <= b
    · exact Nat.le_trans (ih h) (Nat.le_add_right _ _)
    · have ha : a = b + 1 := by omega
      subst ha; exact Nat.le_refl _

/-- Tail sum over `[a, b)`. -/
def sumRange {n : Nat} (f : Fin n -> Nat) (a b : Nat) : Nat :=
  sumUpTo (fun j => if a <= j.val then f j else 0) b

theorem sumUpTo_split {n : Nat} (f : Fin n -> Nat) (a b : Nat) (hab : a <= b) :
    sumUpTo f b = sumUpTo f a + sumRange f a b := by
  induction b with
  | zero =>
    have ha : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha; rfl
  | succ b ih =>
    by_cases h : a <= b
    · simp only [sumUpTo, sumRange]
      have h1 := ih h
      simp only [sumRange] at h1
      rw [h1]
      by_cases hb : b < n
      · simp [hb, h, Nat.add_assoc]
      · simp [hb]
    · have ha : a = b + 1 := by omega
      subst ha
      have hz : sumRange f (b + 1) (b + 1) = 0 := by
        unfold sumRange
        rw [sumUpTo_congr (b + 1) (g := fun _ => 0)]
        · exact sumUpTo_zero_fn (b + 1)
        · intro j hj; have hnot : ¬ (b + 1 <= j.val) := by omega
          simp [hnot]
      rw [hz, Nat.add_zero]
      rfl

theorem sumUpTo_update_add {n : Nat} (f : Fin n -> Nat) (p : Fin n) (c : Nat) (k : Nat) :
    sumUpTo (fun j => if j = p then f p + c else f j) k =
    sumUpTo f k + (if p.val < k then c else 0) := by
  induction k with
  | zero => simp [sumUpTo]
  | succ k ih =>
    simp only [sumUpTo]
    rw [ih]
    by_cases hk : k < n
    · simp only [hk, dite_true]
      by_cases hp : p.val < k
      · have hne : (⟨k, hk⟩ : Fin n) ≠ p := by intro h; have hv := congrArg Fin.val h; simp at hv; omega
        have hp2 : p.val < k + 1 := Nat.lt_succ_of_lt hp
        simp [hne, hp, hp2]; omega
      · by_cases heq : p.val = k
        · have hpfin : (⟨k, hk⟩ : Fin n) = p := Fin.ext heq.symm
          have hp2 : p.val < k + 1 := by omega
          simp [hpfin, hp, hp2]; omega
        · have hne : (⟨k, hk⟩ : Fin n) ≠ p := by intro h; have hv := congrArg Fin.val h; simp at hv; omega
          have hp2 : ¬ (p.val < k + 1) := by omega
          simp [hne, hp, hp2]
    · have hp1 : p.val < k := by have := p.isLt; omega
      have hp2 : p.val < k + 1 := Nat.lt_succ_of_lt hp1
      simp [hk, hp1, hp2]

theorem sumUpTo_update_sub {n : Nat} (f : Fin n -> Nat) (p : Fin n) (hp1 : 1 <= f p) (k : Nat) :
    sumUpTo (fun j => if j = p then f p - 1 else f j) k + (if p.val < k then 1 else 0) =
    sumUpTo f k := by
  induction k with
  | zero => simp [sumUpTo]
  | succ k ih =>
    simp only [sumUpTo]
    by_cases hk : k < n
    · simp only [hk, dite_true]
      by_cases hp : p.val < k
      · have hne : (⟨k, hk⟩ : Fin n) ≠ p := by intro h; have hv := congrArg Fin.val h; simp at hv; omega
        have hp2 : p.val < k + 1 := Nat.lt_succ_of_lt hp
        simp only [hne, ite_false, hp, ite_true, hp2] at ih ⊢
        omega
      · by_cases heq : p.val = k
        · have hpfin : (⟨k, hk⟩ : Fin n) = p := Fin.ext heq.symm
          have hp2 : p.val < k + 1 := by omega
          simp only [hpfin, ite_true, hp, ite_false, hp2, Nat.add_zero] at ih ⊢
          omega
        · have hne : (⟨k, hk⟩ : Fin n) ≠ p := by intro h; have hv := congrArg Fin.val h; simp at hv; omega
          have hp2 : ¬ (p.val < k + 1) := by omega
          simp only [hne, ite_false, hp, hp2, Nat.add_zero] at ih ⊢
          omega
    · have hp1' : p.val < k := by have := p.isLt; omega
      have hp2 : p.val < k + 1 := Nat.lt_succ_of_lt hp1'
      simp only [hk, dite_false, Nat.add_zero, hp1', hp2, ite_true] at ih ⊢
      exact ih

/-- Effect of `swapVec u i j` (`u - e_i + e_j`) on prefix sum `sumUpTo _ k`. -/
theorem sumUpTo_swapVec {n : Nat} (u : Fin n -> Nat) (i j : Fin n)
    (hne : i ≠ j) (hi : 1 <= u i) (k : Nat) :
    sumUpTo (swapVec u i j) k + (if i.val < k then 1 else 0) =
    sumUpTo u k + (if j.val < k then 1 else 0) := by
  let g : Fin n -> Nat := fun t => if t = i then u i - 1 else u t
  have hsw : swapVec u i j = fun t => if t = j then g j + 1 else g t := by
    funext t
    simp only [swapVec, g]
    by_cases hti : t = i
    · simp [hti, hne]
    · by_cases htj : t = j
      · simp [htj, hne.symm]
      · simp [hti, htj]
  rw [hsw, sumUpTo_update_add g j 1 k]
  have hsub := sumUpTo_update_sub u i hi k
  change sumUpTo g k + (if i.val < k then 1 else 0) = sumUpTo u k at hsub
  omega

/-- Reversal of `sumUpTo`: `sumUpTo (revVec u) k + sumUpTo u (n - k) = totalSum u` for `k <= n`. -/
theorem sumUpTo_revVec_add {n : Nat} (u : Fin n -> Nat) (k : Nat) (hk : k <= n) :
    sumUpTo (revVec u) k + sumUpTo u (n - k) = totalSum u := by
  induction k with
  | zero =>
    simp [sumUpTo, totalSum]
  | succ k ih =>
    have hk' : k <= n := Nat.le_of_succ_le hk
    have hprev := ih hk'
    have hnk : n - k = (n - (k + 1)) + 1 := by omega
    have hstep : sumUpTo u (n - k) = sumUpTo u (n - (k + 1)) + u ⟨n - 1 - k, by omega⟩ := by
      rw [hnk]
      simp only [sumUpTo]
      have hlt : n - (k + 1) < n := by omega
      simp only [hlt, dite_true]
      congr 1
      apply congrArg u
      apply Fin.ext
      simp only
      omega
    have hklt : k < n := by omega
    simp only [sumUpTo, hklt, dite_true, revVec, revIdx]
    omega

theorem totalSum_revVec {n : Nat} (u : Fin n -> Nat) :
    totalSum (revVec u) = totalSum u := by
  have h := sumUpTo_revVec_add u n (Nat.le_refl n)
  simp [totalSum, sumUpTo] at h
  exact h

theorem setSum_swapVec {n : Nat} (u : Fin n -> Nat) (F : Fin n -> Bool)
    (i j : Fin n) (hne : i ≠ j)
    (hFi : F i = false) (hFj : F j = true) :
    setSum (swapVec u i j) F = setSum u F + 1 := by
  unfold setSum
  have heq : (fun t => if F t then swapVec u i j t else 0) =
      (fun t => if t = j then (if F j then u j else 0) + 1 else (if F t then u t else 0)) := by
    funext t
    by_cases hti : t = i
    · have htj : t ≠ j := by intro h; exact hne (hti.symm.trans h)
      rw [hti]
      simp [hFi, hne]
    · by_cases htj : t = j
      · rw [htj]
        simp [swapVec, hne.symm, hFj]
      · simp [swapVec, hti, htj]
  rw [heq, sumUpTo_update_add (fun t => if F t then u t else 0) j 1 n]
  simp [j.isLt]

/-! ## 3. Core definitions: LSSE, RSSE, 2SSE, LSAE, RSAE, PLP -/

/-- Left-sided strong symmetric exchange property (Lu 2017, Definition 1.1). -/
def HasLSSE (n : Nat) (B : (Fin n -> Nat) -> Prop) : Prop :=
  ∀ u v : Fin n -> Nat, B u -> B v ->
  ∀ i : Fin n, u i > v i ->
    prefixSum u i.val < prefixSum v i.val ->
    ∃ j : Fin n, j.val < i.val ∧ u j < v j ∧ B (swapVec u i j) ∧ B (swapVec v j i)

/-- Right-sided strong symmetric exchange property (Lu 2017, Definition 1.1). -/
def HasRSSE (n : Nat) (B : (Fin n -> Nat) -> Prop) : Prop :=
  ∀ u v : Fin n -> Nat, B u -> B v ->
  ∀ i : Fin n, u i > v i ->
    suffixSum u i < suffixSum v i ->
    ∃ j : Fin n, i.val < j.val ∧ u j < v j ∧ B (swapVec u i j) ∧ B (swapVec v j i)

/-- Two-sided strong symmetric exchange property. -/
def Has2SSE (n : Nat) (B : (Fin n -> Nat) -> Prop) : Prop :=
  HasLSSE n B ∧ HasRSSE n B

/-- Left-sided strong asymmetric exchange property (only `u - e_i + e_j ∈ B`). -/
def HasLSAE (n : Nat) (B : (Fin n -> Nat) -> Prop) : Prop :=
  ∀ u v : Fin n -> Nat, B u -> B v ->
  ∀ i : Fin n, u i > v i ->
    prefixSum u i.val < prefixSum v i.val ->
    ∃ j : Fin n, j.val < i.val ∧ u j < v j ∧ B (swapVec u i j)

/-- Right-sided strong asymmetric exchange property (only `u - e_i + e_j ∈ B`). -/
def HasRSAE (n : Nat) (B : (Fin n -> Nat) -> Prop) : Prop :=
  ∀ u v : Fin n -> Nat, B u -> B v ->
  ∀ i : Fin n, u i > v i ->
    suffixSum u i < suffixSum v i ->
    ∃ j : Fin n, i.val < j.val ∧ u j < v j ∧ B (swapVec u i j)

/-- Pruned lattice path (PLP) polymatroid base set in the fixed order `0 < ... < n-1`
    (Lu 2017, Definition 2.3). -/
def IsPLP (n d : Nat) (a b alpha beta : Fin n -> Nat) (B : (Fin n -> Nat) -> Prop) : Prop :=
  ∀ u : Fin n -> Nat, B u ↔
    (totalSum u = d ∧
     (∀ i : Fin n, a i <= u i ∧ u i <= b i) ∧
     (∀ i : Fin n, alpha i <= closedPrefix u i ∧ closedPrefix u i <= beta i))

/-! ## 4. Theorem 1 (All n): Reversal Duality -/

theorem revVec_swapVec {n : Nat} (u : Fin n -> Nat) (i j : Fin n) :
    revVec (swapVec u i j) = swapVec (revVec u) (revIdx i) (revIdx j) := by
  funext k
  simp only [revVec, swapVec]
  have h1 : (revIdx k = i) ↔ (k = revIdx i) := by
    constructor <;> intro h
    · rw [← h, revIdx_revIdx]
    · rw [h, revIdx_revIdx]
  have h2 : (revIdx k = j) ↔ (k = revIdx j) := by
    constructor <;> intro h
    · rw [← h, revIdx_revIdx]
    · rw [h, revIdx_revIdx]
  by_cases hki : k = revIdx i
  · simp [hki, revIdx_revIdx]
  · have hri : revIdx k ≠ i := fun h => hki (h1.mp h)
    by_cases hkj : k = revIdx j
    · have hrj : revIdx k = j := h2.mpr hkj
      split
      · contradiction
      · simp [revIdx_revIdx]
    · have hrj : revIdx k ≠ j := fun h => hkj (h2.mp h)
      split
      · contradiction
      · rfl

theorem suffixSum_eq_prefixSum_rev {n : Nat} (u : Fin n -> Nat) (i : Fin n) :
    suffixSum u i = prefixSum (revVec u) (revIdx i).val := by
  unfold suffixSum prefixSum closedPrefix
  have h := sumUpTo_revVec_add u (revIdx i).val (Nat.le_of_lt (revIdx i).isLt)
  have hidx : n - (revIdx i).val = i.val + 1 := by simp [revIdx]; omega
  rw [hidx] at h
  omega

/-- Reversal duality for ALL n: RSSE of `B` is equivalent to LSSE of `B ∘ rev`. -/
theorem rsse_iff_lsse_rev (n : Nat) (B : (Fin n -> Nat) -> Prop) :
    HasRSSE n B ↔ HasLSSE n (fun u => B (revVec u)) := by
  constructor
  · intro hR u v hu hv i hugv hpref
    let i' : Fin n := revIdx i
    have hu' : (revVec u) i' > (revVec v) i' := by
      simpa [revVec, i', revIdx_revIdx] using hugv
    have hsuf : suffixSum (revVec u) i' < suffixSum (revVec v) i' := by
      rw [suffixSum_eq_prefixSum_rev, suffixSum_eq_prefixSum_rev]
      simpa [revVec_revVec, i', revIdx_revIdx] using hpref
    obtain ⟨j', hj'gt, hj'lt, hB1, hB2⟩ := hR (revVec u) (revVec v) hu hv i' hu' hsuf
    refine ⟨revIdx j', ?_, ?_, ?_, ?_⟩
    · simp [revIdx, i'] at hj'gt ⊢; omega
    · simpa [revVec, revIdx_revIdx] using hj'lt
    · dsimp only
      rw [revVec_swapVec]
      simpa [i', revIdx_revIdx] using hB1
    · dsimp only
      rw [revVec_swapVec]
      simpa [i', revIdx_revIdx] using hB2
  · intro hL u v hu hv i hugv hsuf
    have hu_r : B (revVec (revVec u)) := by simpa [revVec_revVec] using hu
    have hv_r : B (revVec (revVec v)) := by simpa [revVec_revVec] using hv
    let i' : Fin n := revIdx i
    have hugv' : (revVec u) i' > (revVec v) i' := by
      simpa [revVec, i', revIdx_revIdx] using hugv
    have hpref' : prefixSum (revVec u) i'.val < prefixSum (revVec v) i'.val := by
      rw [← suffixSum_eq_prefixSum_rev, ← suffixSum_eq_prefixSum_rev]
      exact hsuf
    obtain ⟨j', hj'lt_i, hj'lt, hB1, hB2⟩ := hL (revVec u) (revVec v) hu_r hv_r i' hugv' hpref'
    refine ⟨revIdx j', ?_, ?_, ?_, ?_⟩
    · simp [revIdx, i'] at hj'lt_i ⊢; omega
    · simpa [revVec, revIdx_revIdx] using hj'lt
    · have h1 := hB1
      rw [revVec_swapVec, revVec_revVec] at h1
      simpa [i', revIdx_revIdx] using h1
    · have h2 := hB2
      rw [revVec_swapVec, revVec_revVec] at h2
      simpa [i', revIdx_revIdx] using h2

/-- Reversal duality for ALL n: RSAE of `B` is equivalent to LSAE of `B ∘ rev`. -/
theorem rsae_iff_lsae_rev (n : Nat) (B : (Fin n -> Nat) -> Prop) :
    HasRSAE n B ↔ HasLSAE n (fun u => B (revVec u)) := by
  constructor
  · intro hR u v hu hv i hugv hpref
    let i' : Fin n := revIdx i
    have hu' : (revVec u) i' > (revVec v) i' := by
      simpa [revVec, i', revIdx_revIdx] using hugv
    have hsuf : suffixSum (revVec u) i' < suffixSum (revVec v) i' := by
      rw [suffixSum_eq_prefixSum_rev, suffixSum_eq_prefixSum_rev]
      simpa [revVec_revVec, i', revIdx_revIdx] using hpref
    obtain ⟨j', hj'gt, hj'lt, hB1⟩ := hR (revVec u) (revVec v) hu hv i' hu' hsuf
    refine ⟨revIdx j', ?_, ?_, ?_⟩
    · simp [revIdx, i'] at hj'gt ⊢; omega
    · simpa [revVec, revIdx_revIdx] using hj'lt
    · dsimp only
      rw [revVec_swapVec]
      simpa [i', revIdx_revIdx] using hB1
  · intro hL u v hu hv i hugv hsuf
    have hu_r : B (revVec (revVec u)) := by simpa [revVec_revVec] using hu
    have hv_r : B (revVec (revVec v)) := by simpa [revVec_revVec] using hv
    let i' : Fin n := revIdx i
    have hugv' : (revVec u) i' > (revVec v) i' := by
      simpa [revVec, i', revIdx_revIdx] using hugv
    have hpref' : prefixSum (revVec u) i'.val < prefixSum (revVec v) i'.val := by
      rw [← suffixSum_eq_prefixSum_rev, ← suffixSum_eq_prefixSum_rev]
      exact hsuf
    obtain ⟨j', hj'lt_i, hj'lt, hB1⟩ := hL (revVec u) (revVec v) hu_r hv_r i' hugv' hpref'
    refine ⟨revIdx j', ?_, ?_, ?_⟩
    · simp [revIdx, i'] at hj'lt_i ⊢; omega
    · simpa [revVec, revIdx_revIdx] using hj'lt
    · have h1 := hB1
      rw [revVec_swapVec, revVec_revVec] at h1
      simpa [i', revIdx_revIdx] using h1

/-! ## 5. Theorem 2 (All n): Every PLP-Polymatroid Satisfies LSSE, RSSE, and 2SSE -/

/-- Constructive search for the largest index `j < k` with `u j < v j`. -/
def findLargestLt {n : Nat} (u v : Fin n -> Nat) :
    (k : Nat) -> k <= n -> Option (Fin n)
  | 0, _ => none
  | k + 1, hk =>
    if u ⟨k, hk⟩ < v ⟨k, hk⟩ then some ⟨k, hk⟩
    else findLargestLt u v k (Nat.le_of_succ_le hk)

theorem findLargestLt_some {n : Nat} (u v : Fin n -> Nat) (k : Nat) (hk : k <= n)
    (j : Fin n) (h : findLargestLt u v k hk = some j) :
    j.val < k ∧ u j < v j ∧ (∀ t : Fin n, j.val < t.val -> t.val < k -> v t <= u t) := by
  induction k with
  | zero => simp [findLargestLt] at h
  | succ k ih =>
    simp only [findLargestLt] at h
    split at h
    · rename_i hlt
      injection h with hj
      subst hj
      refine ⟨Nat.lt_succ_self k, hlt, fun t ht1 ht2 => by simp at ht1; omega⟩
    · rename_i hge
      obtain ⟨hj1, hj2, hj3⟩ := ih (Nat.le_of_succ_le hk) h
      refine ⟨Nat.lt_succ_of_lt hj1, hj2, ?_⟩
      intro t ht1 ht2
      by_cases htk : t.val < k
      · exact hj3 t ht1 htk
      · have hteq : t = ⟨k, hk⟩ := Fin.ext (by simp; omega)
        subst hteq; omega

theorem findLargestLt_none_implies_ge {n : Nat} (u v : Fin n -> Nat) (k : Nat) (hk : k <= n)
    (h : findLargestLt u v k hk = none) :
    ∀ t : Fin n, t.val < k -> v t <= u t := by
  induction k with
  | zero => intro t ht; omega
  | succ k ih =>
    simp only [findLargestLt] at h
    split at h
    · contradiction
    · rename_i hge
      intro t ht
      by_cases htk : t.val < k
      · exact ih (Nat.le_of_succ_le hk) h t htk
      · have hteq : t = ⟨k, hk⟩ := Fin.ext (by simp; omega)
        subst hteq; omega

/-- Every PLP-polymatroid satisfies LSSE (ALL n, ALL d, ALL parameters). -/
theorem plp_implies_lsse (n d : Nat) (a b alpha beta : Fin n -> Nat)
    (B : (Fin n -> Nat) -> Prop) (hPLP : IsPLP n d a b alpha beta B) :
    HasLSSE n B := by
  intro u v hu hv i hugv hpref
  have hfind : findLargestLt u v i.val (Nat.le_of_lt i.isLt) ≠ none := by
    intro hnone
    have hge := findLargestLt_none_implies_ge u v i.val (Nat.le_of_lt i.isLt) hnone
    have hsum : prefixSum v i.val <= prefixSum u i.val :=
      sumUpTo_le_sumUpTo v u i.val hge
    omega
  cases hopt : findLargestLt u v i.val (Nat.le_of_lt i.isLt) with
  | none => exact absurd hopt hfind
  | some j =>
    obtain ⟨hjlt, hujlt, hmax⟩ := findLargestLt_some u v i.val (Nat.le_of_lt i.isLt) j hopt
    have hne : i ≠ j := by intro h; subst h; omega
    have hui1 : 1 <= u i := by omega
    have hvj1 : 1 <= v j := by omega
    obtain ⟨hutot, hubox, hupref⟩ := (hPLP u).mp hu
    obtain ⟨hvtot, hvbox, hvpref⟩ := (hPLP v).mp hv
    have hmid : ∀ t : Fin n, j.val <= t.val -> t.val < i.val ->
        closedPrefix u t < closedPrefix v t := by
      intro t hjt hti
      have hspu := sumUpTo_split u (t.val + 1) i.val hti
      have hspv := sumUpTo_split v (t.val + 1) i.val hti
      have htail : sumRange v (t.val + 1) i.val <= sumRange u (t.val + 1) i.val := by
        unfold sumRange
        apply sumUpTo_le_sumUpTo
        intro r hr
        by_cases hrt : t.val + 1 <= r.val
        · simp only [hrt, ite_true]
          exact hmax r (by omega) hr
        · simp [hrt]
      unfold closedPrefix prefixSum at *
      omega
    refine ⟨j, hjlt, hujlt, ?_, ?_⟩
    · apply (hPLP (swapVec u i j)).mpr
      refine ⟨?_, ?_, ?_⟩
      · have ht := sumUpTo_swapVec u i j hne hui1 n
        simp [i.isLt, j.isLt] at ht
        unfold totalSum at *; omega
      · intro k
        have hku := hubox k; have hkv := hvbox k
        unfold swapVec
        by_cases hki : k = i
        · subst hki; simp; exact ⟨by omega, by omega⟩
        · by_cases hkj : k = j
          · subst hkj; simp [hki]; exact ⟨by omega, by omega⟩
          · simp [hki, hkj]; exact hku
      · intro k
        have hsw := sumUpTo_swapVec u i j hne hui1 (k.val + 1)
        have hku := hupref k; have hkv := hvpref k
        unfold closedPrefix at *
        by_cases hkj : k.val < j.val
        · have h1 : ¬ (i.val < k.val + 1) := by omega
          have h2 : ¬ (j.val < k.val + 1) := by omega
          simp [h1, h2] at hsw; exact ⟨by omega, by omega⟩
        · by_cases hki : k.val < i.val
          · have h1 : ¬ (i.val < k.val + 1) := by omega
            have h2 : j.val < k.val + 1 := by omega
            have hm := hmid k (by omega) hki
            unfold closedPrefix at hm
            simp [h1, h2] at hsw; exact ⟨by omega, by omega⟩
          · have h1 : i.val < k.val + 1 := by omega
            have h2 : j.val < k.val + 1 := by omega
            simp [h1, h2] at hsw; exact ⟨by omega, by omega⟩
    · apply (hPLP (swapVec v j i)).mpr
      refine ⟨?_, ?_, ?_⟩
      · have ht := sumUpTo_swapVec v j i hne.symm hvj1 n
        simp [i.isLt, j.isLt] at ht
        unfold totalSum at *; omega
      · intro k
        have hku := hubox k; have hkv := hvbox k
        unfold swapVec
        by_cases hkj : k = j
        · subst hkj; simp; exact ⟨by omega, by omega⟩
        · by_cases hki : k = i
          · subst hki; simp [hkj]; exact ⟨by omega, by omega⟩
          · simp [hkj, hki]; exact hkv
      · intro k
        have hsw := sumUpTo_swapVec v j i hne.symm hvj1 (k.val + 1)
        have hku := hupref k; have hkv := hvpref k
        unfold closedPrefix at *
        by_cases hkj : k.val < j.val
        · have h1 : ¬ (j.val < k.val + 1) := by omega
          have h2 : ¬ (i.val < k.val + 1) := by omega
          simp [h1, h2] at hsw; exact ⟨by omega, by omega⟩
        · by_cases hki : k.val < i.val
          · have h1 : j.val < k.val + 1 := by omega
            have h2 : ¬ (i.val < k.val + 1) := by omega
            have hm := hmid k (by omega) hki
            unfold closedPrefix at hm
            simp [h1, h2] at hsw; exact ⟨by omega, by omega⟩
          · have h1 : j.val < k.val + 1 := by omega
            have h2 : i.val < k.val + 1 := by omega
            simp [h1, h2] at hsw; exact ⟨by omega, by omega⟩

/-- Every PLP-polymatroid satisfies RSSE (ALL n, ALL d, ALL parameters). -/
theorem plp_implies_rsse (n d : Nat) (a b alpha beta : Fin n -> Nat)
    (B : (Fin n -> Nat) -> Prop) (hPLP : IsPLP n d a b alpha beta B) :
    HasRSSE n B := by
  rw [rsse_iff_lsse_rev]
  intro u v hu hv i hugv hpref
  have hAlphaLeD : ∀ r : Fin n, alpha r <= d := by
    intro r
    obtain ⟨htot, _, hpr⟩ := (hPLP (revVec u)).mp hu
    have hle : closedPrefix (revVec u) r <= totalSum (revVec u) :=
      sumUpTo_mono (revVec u) r.isLt
    have h1 := (hpr r).1
    omega
  have hBetaLast : ∀ r : Fin n, r.val + 1 = n -> alpha r <= d ∧ d <= beta r := by
    intro r hr
    obtain ⟨htot, _, hpr⟩ := (hPLP (revVec u)).mp hu
    have hcp : closedPrefix (revVec u) r = totalSum (revVec u) := by
      unfold closedPrefix totalSum; rw [hr]
    have h1 := hpr r
    exact ⟨by omega, by omega⟩
  let a' : Fin n -> Nat := fun k => a (revIdx k)
  let b' : Fin n -> Nat := fun k => b (revIdx k)
  let alpha' : Fin n -> Nat := fun k =>
    if h : k.val + 1 < n then d - beta ⟨n - 2 - k.val, by omega⟩ else d
  let beta' : Fin n -> Nat := fun k =>
    if h : k.val + 1 < n then d - alpha ⟨n - 2 - k.val, by omega⟩ else d
  have hRevPLP : IsPLP n d a' b' alpha' beta' (fun w => B (revVec w)) := by
    intro w
    dsimp only
    rw [hPLP (revVec w)]
    constructor
    · rintro ⟨htot, hbox, hpr⟩
      have htot' : totalSum w = d := by rw [← totalSum_revVec]; exact htot
      refine ⟨htot', ?_, ?_⟩
      · intro k; simpa [a', b', revVec, revIdx_revIdx] using hbox (revIdx k)
      · intro k
        by_cases hk : k.val + 1 < n
        · let r : Fin n := ⟨n - 2 - k.val, by omega⟩
          have hr := hpr r
          have hadd := sumUpTo_revVec_add w (r.val + 1) r.isLt
          have hsub : n - (r.val + 1) = k.val + 1 := by simp [r]; omega
          rw [hsub, htot'] at hadd
          simp only [alpha', beta', hk, dite_true]
          change d - beta r ≤ closedPrefix w k ∧ closedPrefix w k ≤ d - alpha r
          unfold closedPrefix at hr ⊢; exact ⟨by omega, by omega⟩
        · have hkn : k.val + 1 = n := by omega
          have hcp : closedPrefix w k = totalSum w := by
            unfold closedPrefix totalSum; rw [hkn]
          simp only [alpha', beta', hk, dite_false]; exact ⟨by omega, by omega⟩
    · rintro ⟨htot', hbox', hpr'⟩
      have htot : totalSum (revVec w) = d := by rw [totalSum_revVec]; exact htot'
      refine ⟨htot, ?_, ?_⟩
      · intro k; simpa [a', b', revVec, revIdx_revIdx] using hbox' (revIdx k)
      · intro r
        by_cases hr : r.val + 1 < n
        · let k : Fin n := ⟨n - 2 - r.val, by omega⟩
          have hklt : k.val + 1 < n := by simp [k]; omega
          have hk := hpr' k
          simp only [alpha', beta', hklt, dite_true] at hk
          have hreq : (⟨n - 2 - k.val, by omega⟩ : Fin n) = r := by
            apply Fin.ext; simp [k]; omega
          rw [hreq] at hk
          have hadd := sumUpTo_revVec_add w (r.val + 1) r.isLt
          have hsub : n - (r.val + 1) = k.val + 1 := by simp [k]; omega
          rw [hsub, htot'] at hadd
          have hal := hAlphaLeD r
          unfold closedPrefix at hk ⊢; exact ⟨by omega, by omega⟩
        · have hrn : r.val + 1 = n := by omega
          have hcp : closedPrefix (revVec w) r = totalSum (revVec w) := by
            unfold closedPrefix totalSum; rw [hrn]
          have hbl := hBetaLast r hrn
          exact ⟨by omega, by omega⟩
  exact plp_implies_lsse n d a' b' alpha' beta' (fun w => B (revVec w)) hRevPLP u v hu hv i hugv hpref

/-- Every PLP-polymatroid satisfies 2SSE (ALL n, ALL d, ALL parameters). -/
theorem plp_implies_2sse (n d : Nat) (a b alpha beta : Fin n -> Nat)
    (B : (Fin n -> Nat) -> Prop) (hPLP : IsPLP n d a b alpha beta B) :
    Has2SSE n B :=
  ⟨plp_implies_lsse n d a b alpha beta B hPLP, plp_implies_rsse n d a b alpha beta B hPLP⟩

/-! ## 6. Theorem 3 (All n): The 4-Point LSSE Separation Lemma -/

/--
  If `B` satisfies LSSE, every `t ∈ B` obeys `setSum t F <= rhoF`, and we have
  two bases `u1v2, v1u2 ∈ B` on the face `setSum = rhoF` corresponding to an exchange edge
  `x < y` in `F` and an exchange edge `z < w` in `F^c`, then the intervals `[x, y]`
  and `[z, w]` must be strictly separated (`y < z ∨ w < x`).
-/
theorem lsse_four_point_separation (n : Nat) (B : (Fin n -> Nat) -> Prop)
    (hLSSE : HasLSSE n B)
    (F : Fin n -> Bool) (rhoF : Nat)
    (hBound : ∀ t, B t -> setSum t F <= rhoF)
    (x y z w : Fin n)
    (hxy : x.val < y.val) (hzw : z.val < w.val)
    (hFx : F x = true) (hFy : F y = true)
    (hFz : F z = false) (hFw : F w = false)
    (u1v2 v1u2 : Fin n -> Nat)
    (hA : B u1v2) (hB : B v1u2)
    (hSumA : setSum u1v2 F = rhoF)
    (hx_rel : v1u2 x = u1v2 x + 1)
    (hy_rel : u1v2 y = v1u2 y + 1)
    (hz_rel : u1v2 z = v1u2 z + 1)
    (hw_rel : v1u2 w = u1v2 w + 1)
    (h_other : ∀ k : Fin n, k ≠ x -> k ≠ y -> k ≠ z -> k ≠ w -> u1v2 k = v1u2 k) :
    y.val < z.val ∨ w.val < x.val := by
  have hxz : x ≠ z := by intro h; subst h; rw [hFx] at hFz; cases hFz
  by_cases hsep : y.val < z.val ∨ w.val < x.val
  · exact hsep
  · exfalso
    have hyz_ge : z.val <= y.val := by omega
    have hwx_ge : x.val <= w.val := by omega
    have hxz_ne_val : x.val ≠ z.val := fun h => hxz (Fin.ext h)
    by_cases hxz_lt : x.val < z.val
    · -- Case A: x < z < min(y, w). Apply LSSE to (u1v2, v1u2) at i = z.
      have hz_gt : u1v2 z > v1u2 z := by omega
      have hpref_lt : prefixSum u1v2 z.val < prefixSum v1u2 z.val := by
        unfold prefixSum
        have hcongr : sumUpTo v1u2 z.val =
            sumUpTo (fun k => if k = x then u1v2 x + 1 else u1v2 k) z.val := by
          apply sumUpTo_congr
          intro k hk
          by_cases hkx : k = x
          · rw [hkx]; simp [hx_rel]
          · have hky : k ≠ y := by intro h; subst h; omega
            have hkz : k ≠ z := by intro h; subst h; omega
            have hkw : k ≠ w := by intro h; subst h; omega
            simp [hkx, h_other k hkx hky hkz hkw]
        rw [hcongr, sumUpTo_update_add u1v2 x 1 z.val]
        simp [hxz_lt]
      obtain ⟨j, hjlt, hj_u_lt_v, hB_sw, _⟩ := hLSSE u1v2 v1u2 hA hB z hz_gt hpref_lt
      have hjx : j = x := by
        by_cases h1 : j = x
        · exact h1
        · exfalso
          have h2 : j ≠ y := by intro h; subst h; omega
          have h3 : j ≠ z := by intro h; subst h; omega
          have h4 : j ≠ w := by intro h; subst h; omega
          have heq := h_other j h1 h2 h3 h4
          omega
      rw [hjx] at hB_sw
      have hsum_inc := setSum_swapVec u1v2 F z x hxz.symm hFz hFx
      have hle := hBound (swapVec u1v2 z x) hB_sw
      omega
    · -- Case B: z < x < min(y, w). Apply LSSE to (v1u2, u1v2) at i = x!
      have hzx_lt : z.val < x.val := by omega
      have hx_gt : v1u2 x > u1v2 x := by omega
      have hpref_lt : prefixSum v1u2 x.val < prefixSum u1v2 x.val := by
        unfold prefixSum
        have hcongr : sumUpTo u1v2 x.val =
            sumUpTo (fun k => if k = z then v1u2 z + 1 else v1u2 k) x.val := by
          apply sumUpTo_congr
          intro k hk
          by_cases hkz : k = z
          · rw [hkz]; simp [hz_rel]
          · have hkx : k ≠ x := by intro h; subst h; omega
            have hky : k ≠ y := by intro h; subst h; omega
            have hkw : k ≠ w := by intro h; subst h; omega
            simp [hkz, h_other k hkx hky hkz hkw]
        rw [hcongr, sumUpTo_update_add v1u2 z 1 x.val]
        simp [hzx_lt]
      obtain ⟨j, hjlt, hj_v_lt_u, _, hB_sw2⟩ := hLSSE v1u2 u1v2 hB hA x hx_gt hpref_lt
      have hjz : j = z := by
        by_cases h3 : j = z
        · exact h3
        · exfalso
          have h1 : j ≠ x := by intro h; subst h; omega
          have h2 : j ≠ y := by intro h; subst h; omega
          have h4 : j ≠ w := by intro h; subst h; omega
          have heq := h_other j h1 h2 h3 h4
          omega
      rw [hjz] at hB_sw2
      have hsum_inc := setSum_swapVec u1v2 F z x hxz.symm hFz hFx
      have hle := hBound (swapVec u1v2 z x) hB_sw2
      omega

/-! ## 7. Theorem 4 (All n): The Discrete Interval-Connectivity Dichotomy -/

/-- Reachability in an undirected graph `G`. -/
inductive Reach {n : Nat} (G : Fin n -> Fin n -> Prop) : Fin n -> Fin n -> Prop where
  | refl (a : Fin n) : Reach G a a
  | step {a b c : Fin n} : G a b -> Reach G b c -> Reach G a c

/-- Straddling lemma: along any path in `G` from `a < z` to `b > z` avoiding `z`,
    some edge `{u, v}` of `G` strictly straddles `z` (`u < z < v`). -/
theorem path_straddles {n : Nat} (G : Fin n -> Fin n -> Prop)
    (z : Fin n)
    (hAvoid : ∀ u v, G u v -> u ≠ z ∧ v ≠ z)
    {a b : Fin n} (hR : Reach G a b) (ha : a.val < z.val) (hb : z.val < b.val) :
    ∃ u v : Fin n, G u v ∧ u.val < z.val ∧ z.val < v.val := by
  induction hR with
  | refl _ => exact False.elim (by omega)
  | @step p q r hpq hqr ih =>
    have hqz : q ≠ z := (hAvoid p q hpq).2
    by_cases hql : q.val < z.val
    · exact ih hql hb
    · have hqg : z.val < q.val := by
        have hne : q.val ≠ z.val := fun h => hqz (Fin.ext h)
        omega
      exact ⟨p, q, hpq, ha, hqg⟩

/--
  Interval-Connectivity Dichotomy (ALL n):
  If `G1` is connected on `F` (`|F| >= 2`, every vertex has a distinct neighbor),
  `G2` is connected on `F^c` (`|F^c| >= 2`, every vertex has a distinct neighbor),
  and every edge of `G1` is strictly separated from every edge of `G2`, then `F` is
  either a prefix or a suffix of `Fin n`.
-/
theorem interval_connectivity_dichotomy (n : Nat) (F : Fin n -> Bool)
    (G1 G2 : Fin n -> Fin n -> Prop)
    (hSym1 : ∀ u v, G1 u v -> G1 v u)
    (hSym2 : ∀ u v, G2 u v -> G2 v u)
    (hIn1 : ∀ u v, G1 u v -> F u = true ∧ F v = true)
    (hIn2 : ∀ u v, G2 u v -> F u = false ∧ F v = false)
    (hConn1 : ∀ a b, F a = true -> F b = true -> Reach G1 a b)
    (hConn2 : ∀ a b, F a = false -> F b = false -> Reach G2 a b)
    (hDeg1 : ∀ a, F a = true -> ∃ b, b ≠ a ∧ G1 a b)
    (hDeg2 : ∀ a, F a = false -> ∃ b, b ≠ a ∧ G2 a b)
    (hSep : ∀ x y z w : Fin n,
      G1 x y -> x.val < y.val -> G2 z w -> z.val < w.val ->
      y.val < z.val ∨ w.val < x.val) :
    (∀ i j : Fin n, F i = true -> F j = false -> i.val < j.val) ∨
    (∀ i j : Fin n, F i = true -> F j = false -> j.val < i.val) := by
  have hNoMidF : ∀ a b z : Fin n,
      F a = true -> F b = true -> F z = false -> a.val < z.val -> z.val < b.val -> False := by
    intro a b z hFa hFb hFz haz hzb
    have hAvoid1 : ∀ u v, G1 u v -> u ≠ z ∧ v ≠ z := by
      intro u v huv
      have ⟨hu, hv⟩ := hIn1 u v huv
      constructor
      · intro h; rw [h] at hu; rw [hu] at hFz; cases hFz
      · intro h; rw [h] at hv; rw [hv] at hFz; cases hFz
    obtain ⟨u, v, huv, huz, hzv⟩ := path_straddles G1 z hAvoid1 (hConn1 a b hFa hFb) haz hzb
    obtain ⟨w, hwne, hzw⟩ := hDeg2 z hFz
    by_cases hzw_lt : z.val < w.val
    · have h := hSep u v z w huv (by omega) hzw hzw_lt
      omega
    · have hwz_lt : w.val < z.val := by
        have hne_val : w.val ≠ z.val := fun h => hwne (Fin.ext h)
        omega
      have h := hSep u v w z huv (by omega) (hSym2 z w hzw) hwz_lt
      omega
  have hNoMidFc : ∀ a b y : Fin n,
      F a = false -> F b = false -> F y = true -> a.val < y.val -> y.val < b.val -> False := by
    intro a b y hFa hFb hFy hay hyb
    have hAvoid2 : ∀ u v, G2 u v -> u ≠ y ∧ v ≠ y := by
      intro u v huv
      have ⟨hu, hv⟩ := hIn2 u v huv
      constructor
      · intro h; rw [h] at hu; rw [hu] at hFy; cases hFy
      · intro h; rw [h] at hv; rw [hv] at hFy; cases hFy
    obtain ⟨u, v, huv, huy, hyv⟩ := path_straddles G2 y hAvoid2 (hConn2 a b hFa hFb) hay hyb
    obtain ⟨w, hwne, hyw⟩ := hDeg1 y hFy
    by_cases hyw_lt : y.val < w.val
    · have h := hSep y w u v hyw hyw_lt huv (by omega)
      omega
    · have hwy_lt : w.val < y.val := by
        have hne_val : w.val ≠ y.val := fun h => hwne (Fin.ext h)
        omega
      have h := hSep w y u v (hSym1 y w hyw) hwy_lt huv (by omega)
      omega
  -- Constructive finite decidable check for prefix property (avoids Classical.choice)
  let isPrefBool : Bool :=
    Nat.all n (fun i hi =>
      Nat.all n (fun j hj =>
        if F ⟨i, hi⟩ && !F ⟨j, hj⟩ then decide (i < j) else true))
  cases hPB : isPrefBool
  · right
    have hExists : ∃ p q : Fin n, F p = false ∧ F q = true ∧ p.val < q.val := by
      have hgen : ∀ (k : Nat) (P : (t : Nat) -> t < k -> Bool),
          Nat.all k P = false -> ∃ t, ∃ ht : t < k, P t ht = false := by
        intro k P hall
        induction k with
        | zero => simp [Nat.all] at hall
        | succ k ih =>
          rw [Nat.all_succ] at hall
          cases hlast : P k (Nat.lt_succ_self k)
          · exact ⟨k, Nat.lt_succ_self k, hlast⟩
          · rw [hlast, Bool.and_true] at hall
            obtain ⟨t, ht, hPt⟩ := ih (fun t ht => P t (Nat.lt_succ_of_lt ht)) hall
            exact ⟨t, Nat.lt_succ_of_lt ht, hPt⟩
      obtain ⟨i, hi, hinner⟩ := hgen n _ hPB
      obtain ⟨j, hj, hfalse⟩ := hgen n _ hinner
      cases hFi : F ⟨i, hi⟩ <;> cases hFj : F ⟨j, hj⟩ <;> simp [hFi, hFj] at hfalse
      have hne : i ≠ j := by
        intro heq; subst heq; rw [hFi] at hFj; cases hFj
      exact ⟨⟨j, hj⟩, ⟨i, hi⟩, hFj, hFi, by dsimp; omega⟩
    obtain ⟨p, q, hFp, hFq, hpq⟩ := hExists
    intro r s hFr hFs
    have hrs_ne : r.val ≠ s.val := by
      intro h; have heq : r = s := Fin.ext h; rw [heq] at hFr; rw [hFr] at hFs; cases hFs
    by_cases hsr : s.val < r.val
    · exact hsr
    · exfalso
      have hrs : r.val < s.val := by omega
      have hpr_ne : p.val ≠ r.val := by
        intro h; have heq : p = r := Fin.ext h; rw [heq] at hFp; rw [hFp] at hFr; cases hFr
      by_cases hpr : p.val < r.val
      · exact hNoMidFc p s r hFp hFs hFr hpr hrs
      · exact hNoMidF r q p hFr hFq hFp (by omega) hpq
  · left
    intro i j hFi hFj
    have hAll : ∀ (k : Nat) (P : (t : Nat) -> t < k -> Bool),
        Nat.all k P = true -> ∀ t (ht : t < k), P t ht = true := by
      intro k P hall
      induction k with
      | zero => intro t ht; omega
      | succ k ih =>
        rw [Nat.all_succ, Bool.and_eq_true] at hall
        intro t ht
        by_cases htk : t < k
        · exact ih (fun t ht => P t (Nat.lt_succ_of_lt ht)) hall.1 t htk
        · have hteq : t = k := by omega
          subst hteq; exact hall.2
    have hi_true := hAll n _ hPB i.val i.isLt
    have hj_true := hAll n _ hi_true j.val j.isLt
    simp [hFi, hFj] at hj_true
    exact hj_true

end LuPLP
