import GaussianFdrFnr.Frontier
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-Sample FDP/FNP Ratios, Conditional Sorting, and Exact Threshold Risks

This module formalizes the finite-dimensional multiple-testing primitives and exact risk
identities from Sections 2, 4, 8, and 9 of *The exact FDR--FNR frontier and a separable gap
under one-factor Gaussian dependence* (Hexagon `2611.00659v1`):
- exact zero-denominator conventions `FDP = V / (R ∨ 1)` and `FNP = U / (S ∨ 1)` (eq. `eq:ratios`);
- **Lemma 4.1 (`lem:sorting`)**: conditional sorting simultaneously minimizes expected FDP and
  expected FNP at every fixed rejection count `K`;
- **Lemma 4.5 (`lem:exact-threshold-risk`)**: exact finite-sample threshold identities
  `FDR_n(t) = q_a(t) [1 - (1 - p_t)^n] ≤ q_a(t)` and `FNR_n(t) = r_a(t) [1 - p_t^n] ≤ r_a(t)`;
- **Proposition 8.1 (`prop:boundaries`) & Theorem 9.8(a)** finite-sample endpoint and shared-seed
  chord-mixture risk identities.
-/

namespace GaussianFdrFnr

/-! ### Finite-sample counts and zero-denominator FDP/FNP ratios (Section 2, eq. `eq:ratios`) -/

/-- Number of rejections `R = ∑ i, δᵢ`. -/
def rejCount {n : ℕ} (δ : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => δ i = true)).card

/-- Number of false discoveries `V = ∑ i, (1 - Θᵢ) δᵢ`. -/
def falseDisc {n : ℕ} (θ δ : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => θ i = false ∧ δ i = true)).card

/-- Number of non-rejections `S = n - R`. -/
def accCount {n : ℕ} (δ : Fin n → Bool) : ℕ :=
  n - rejCount δ

/-- Number of false non-discoveries `U = ∑ i, Θᵢ (1 - δᵢ)`. -/
def falseNonDisc {n : ℕ} (θ δ : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => θ i = true ∧ δ i = false)).card

/-- Number of true signals `∑ i, Θᵢ`. -/
def signalCount {n : ℕ} (θ : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => θ i = true)).card

/-- Number of true nulls `∑ i, (1 - Θᵢ)`. -/
def nullCount {n : ℕ} (θ : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => θ i = false)).card

/-- False discovery proportion `FDP = V / max(R, 1)` (eq. `eq:ratios`). -/
noncomputable def fdp {n : ℕ} (θ δ : Fin n → Bool) : ℝ :=
  (falseDisc θ δ : ℝ) / ((max (rejCount δ) 1 : ℕ) : ℝ)

/-- False non-discovery proportion `FNP = U / max(S, 1)` (eq. `eq:ratios`). -/
noncomputable def fnp {n : ℕ} (θ δ : Fin n → Bool) : ℝ :=
  (falseNonDisc θ δ : ℝ) / ((max (accCount δ) 1 : ℕ) : ℝ)

theorem rejCount_le {n : ℕ} (δ : Fin n → Bool) : rejCount δ ≤ n := by
  unfold rejCount
  calc (Finset.univ.filter (fun i : Fin n => δ i = true)).card
      ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := by simp

theorem accCount_eq_card {n : ℕ} (δ : Fin n → Bool) :
    accCount δ = (Finset.univ.filter (fun i : Fin n => δ i = false)).card := by
  have hsum : (Finset.univ.filter (fun i : Fin n => δ i = true)).card +
      (Finset.univ.filter (fun i : Fin n => δ i = false)).card = n := by
    have hnot : Finset.univ.filter (fun i : Fin n => δ i = false) =
        Finset.univ.filter (fun i : Fin n => ¬ (δ i = true)) := by
      ext i; cases δ i <;> simp
    rw [hnot, Finset.card_filter_add_card_filter_not]
    simp
  unfold accCount rejCount
  omega

theorem accCount_le {n : ℕ} (δ : Fin n → Bool) : accCount δ ≤ n := by
  unfold accCount; omega

theorem falseDisc_le_rejCount {n : ℕ} (θ δ : Fin n → Bool) :
    falseDisc θ δ ≤ rejCount δ := by
  unfold falseDisc rejCount
  refine Finset.card_le_card (fun i hi => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact hi.2

theorem falseNonDisc_le_accCount {n : ℕ} (θ δ : Fin n → Bool) :
    falseNonDisc θ δ ≤ accCount δ := by
  rw [accCount_eq_card]
  unfold falseNonDisc
  refine Finset.card_le_card (fun i hi => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact hi.2

theorem fdp_nonneg {n : ℕ} (θ δ : Fin n → Bool) : 0 ≤ fdp θ δ := by
  unfold fdp; positivity

theorem fdp_le_one {n : ℕ} (θ δ : Fin n → Bool) : fdp θ δ ≤ 1 := by
  unfold fdp
  have hden_pos : (0 : ℝ) < ((max (rejCount δ) 1 : ℕ) : ℝ) := by
    have : 1 ≤ max (rejCount δ) 1 := le_max_right _ _
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one this)
  rw [div_le_one hden_pos]
  have hle : falseDisc θ δ ≤ max (rejCount δ) 1 :=
    le_trans (falseDisc_le_rejCount θ δ) (le_max_left _ _)
  exact_mod_cast hle

theorem fnp_nonneg {n : ℕ} (θ δ : Fin n → Bool) : 0 ≤ fnp θ δ := by
  unfold fnp; positivity

theorem fnp_le_one {n : ℕ} (θ δ : Fin n → Bool) : fnp θ δ ≤ 1 := by
  unfold fnp
  have hden_pos : (0 : ℝ) < ((max (accCount δ) 1 : ℕ) : ℝ) := by
    have : 1 ≤ max (accCount δ) 1 := le_max_right _ _
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one this)
  rw [div_le_one hden_pos]
  have hle : falseNonDisc θ δ ≤ max (accCount δ) 1 :=
    le_trans (falseNonDisc_le_accCount θ δ) (le_max_left _ _)
  exact_mod_cast hle

theorem fdp_rejectNone {n : ℕ} (θ : Fin n → Bool) :
    fdp θ (fun _ => false) = 0 := by
  unfold fdp falseDisc
  simp

theorem fnp_rejectNone {n : ℕ} (hn : 1 ≤ n) (θ : Fin n → Bool) :
    fnp θ (fun _ => false) = (signalCount θ : ℝ) / (n : ℝ) := by
  unfold fnp falseNonDisc signalCount accCount rejCount
  have hrej : (Finset.univ.filter (fun _ : Fin n => (false : Bool) = true)).card = 0 := by simp
  rw [hrej, Nat.sub_zero, max_eq_left hn]
  simp

theorem fdp_rejectAll {n : ℕ} (hn : 1 ≤ n) (θ : Fin n → Bool) :
    fdp θ (fun _ => true) = (nullCount θ : ℝ) / (n : ℝ) := by
  unfold fdp falseDisc nullCount rejCount
  have hrej : (Finset.univ.filter (fun _ : Fin n => (true : Bool) = true)).card = n := by simp
  rw [hrej, max_eq_left hn]
  simp

theorem fnp_rejectAll {n : ℕ} (θ : Fin n → Bool) :
    fnp θ (fun _ => true) = 0 := by
  unfold fnp falseNonDisc
  simp

/-! ### Conditional sorting (Lemma 4.1, `lem:sorting`, eqs. `eq:An`--`eq:Cn`) -/

/-- Prefix index set `{i : Fin n | i.val < k}`. -/
def prefixFinset (n k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => i.val < k)

theorem card_prefixFinset {n k : ℕ} (hk : k ≤ n) : (prefixFinset n k).card = k := by
  unfold prefixFinset
  have hbij : (Finset.univ : Finset (Fin k)).card =
      (Finset.univ.filter (fun i : Fin n => i.val < k)).card := by
    refine Finset.card_bij (fun (j : Fin k) _ => (⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩ : Fin n))
      ?_ ?_ ?_
    · intro j _; simp [j.isLt]
    · intro j₁ _ j₂ _ heq
      exact Fin.ext (congrArg (fun x : Fin n => x.val) heq)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨⟨i.val, hi⟩, Finset.mem_univ _, Fin.ext rfl⟩
  rw [← hbij]
  simp

/-- Rearrangement core: for a monotone vector `w`, the first `k` coordinates minimize the sum
over all `k`-element subsets `D ⊆ Fin n`. -/
theorem sorted_prefix_sum_le {n k : ℕ} {w : Fin n → ℝ} (hw : Monotone w)
    {D : Finset (Fin n)} (hD : D.card = k) :
    ∑ i ∈ prefixFinset n k, w i ≤ ∑ i ∈ D, w i := by
  have hk : k ≤ n := by
    rw [← hD]
    calc D.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ D
      _ = n := by simp
  set A : Finset (Fin n) := prefixFinset n k
  have hA_card : A.card = k := card_prefixFinset hk
  have hdisjAD : Disjoint (A ∩ D) (A \ D) :=
    Finset.disjoint_left.mpr fun _ hx1 hx2 =>
      (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
  have hdisjDA : Disjoint (D ∩ A) (D \ A) :=
    Finset.disjoint_left.mpr fun _ hx1 hx2 =>
      (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
  have hunionAD : (A ∩ D) ∪ (A \ D) = A := by
    ext x; by_cases hx : x ∈ D <;> simp [hx]
  have hunionDA : (D ∩ A) ∪ (D \ A) = D := by
    ext x; by_cases hx : x ∈ A <;> simp [hx]
  have hsplitA : ∑ i ∈ A, w i = (∑ i ∈ A ∩ D, w i) + ∑ i ∈ A \ D, w i := by
    rw [← Finset.sum_union hdisjAD, hunionAD]
  have hsplitD : ∑ i ∈ D, w i = (∑ i ∈ A ∩ D, w i) + ∑ i ∈ D \ A, w i := by
    rw [Finset.inter_comm A D, ← Finset.sum_union hdisjDA, hunionDA]
  have hcard_eq : (A \ D).card = (D \ A).card := by
    have h1 : (A ∩ D).card + (A \ D).card = A.card := by
      rw [← Finset.card_union_of_disjoint hdisjAD, hunionAD]
    have h2 : (D ∩ A).card + (D \ A).card = D.card := by
      rw [← Finset.card_union_of_disjoint hdisjDA, hunionDA]
    rw [Finset.inter_comm] at h2
    omega
  rw [hsplitA, hsplitD]
  suffices hdiff : ∑ i ∈ A \ D, w i ≤ ∑ i ∈ D \ A, w i by linarith
  by_cases hempty : (D \ A).Nonempty
  · obtain ⟨j₀, hj₀⟩ := hempty
    have hj₀_notA : j₀ ∉ A := (Finset.mem_sdiff.mp hj₀).2
    have hk_le_j0 : k ≤ j₀.val := by
      simp only [A, prefixFinset, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj₀_notA
      exact hj₀_notA
    let m : Fin n := ⟨k, Nat.lt_of_le_of_lt hk_le_j0 j₀.isLt⟩
    have hleft : ∑ i ∈ A \ D, w i ≤ ((A \ D).card : ℝ) * w m := by
      calc ∑ i ∈ A \ D, w i
          ≤ ∑ _i ∈ A \ D, w m := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hiA : i ∈ A := (Finset.mem_sdiff.mp hi).1
            simp only [A, prefixFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hiA
            exact hw (Fin.le_iff_val_le_val.mpr hiA.le)
        _ = ((A \ D).card : ℝ) * w m := by simp
    have hright : ((D \ A).card : ℝ) * w m ≤ ∑ j ∈ D \ A, w j := by
      calc ((D \ A).card : ℝ) * w m
          = ∑ _j ∈ D \ A, w m := by simp
        _ ≤ ∑ j ∈ D \ A, w j := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hjnotA : j ∉ A := (Finset.mem_sdiff.mp hj).2
            simp only [A, prefixFinset, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
              at hjnotA
            exact hw (Fin.le_iff_val_le_val.mpr hjnotA)
    rw [hcard_eq] at hleft
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hAD_empty : A \ D = ∅ := Finset.card_eq_zero.mp (by rw [hcard_eq, hempty]; simp)
    rw [hempty, hAD_empty]

/-- Conditional expected FDP of rejecting subset `D` given local FDR vector `w`
(eq. `eq:conditional-fdp`). -/
noncomputable def condFdp {n : ℕ} (w : Fin n → ℝ) (D : Finset (Fin n)) : ℝ :=
  if D.card = 0 then 0 else (∑ i ∈ D, w i) / (D.card : ℝ)

/-- Conditional expected FNP of rejecting subset `D` given local FDR vector `w`
(eq. `eq:conditional-fnp`). -/
noncomputable def condFnp {n : ℕ} (w : Fin n → ℝ) (D : Finset (Fin n)) : ℝ :=
  if D.card = n then 0 else (∑ i ∈ Dᶜ, (1 - w i)) / ((n - D.card : ℕ) : ℝ)

/-- Sorted-rule conditional FDP `A_n(k)` (eq. `eq:An`). -/
noncomputable def sortedFdp {n : ℕ} (wSorted : Fin n → ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else (∑ i ∈ prefixFinset n k, wSorted i) / (k : ℝ)

/-- Sorted-rule conditional FNP `C_n(k)` (eq. `eq:Cn`). -/
noncomputable def sortedFnp {n : ℕ} (wSorted : Fin n → ℝ) (k : ℕ) : ℝ :=
  if k = n then 0 else (∑ i ∈ (prefixFinset n k)ᶜ, (1 - wSorted i)) / ((n - k : ℕ) : ℝ)

/-- **Lemma 4.1 (`lem:sorting`)**: For any local FDR vector `w`, any sorting permutation `σ` with
`Monotone (w ∘ σ)`, and any rejection set `D`, rejecting the `|D|` smallest values of `w`
simultaneously minimizes conditional expected FDP and conditional expected FNP. -/
theorem conditional_sorting {n : ℕ} (w : Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    (hσ : Monotone (w ∘ σ)) (D : Finset (Fin n)) :
    sortedFdp (w ∘ σ) D.card ≤ condFdp w D ∧
      sortedFnp (w ∘ σ) D.card ≤ condFnp w D := by
  let D' : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => σ j ∈ D)
  have hD'_card : D'.card = D.card := by
    refine Finset.card_bij (fun j _ => σ j) ?_ ?_ ?_
    · intro j hj; exact (Finset.mem_filter.mp hj).2
    · intro j₁ _ j₂ _ h; exact σ.injective h
    · intro i hi
      refine ⟨σ.symm i, ?_, by simp⟩
      simp [D', hi]
  have hsum_eq : ∑ j ∈ D', (w ∘ σ) j = ∑ i ∈ D, w i := by
    refine Finset.sum_bij (fun j _ => σ j) ?_ ?_ ?_ ?_
    · intro j hj; exact (Finset.mem_filter.mp hj).2
    · intro j₁ _ j₂ _ h; exact σ.injective h
    · intro i hi
      refine ⟨σ.symm i, ?_, by simp⟩
      simp [D', hi]
    · intro j _; rfl
  have hcore : ∑ i ∈ prefixFinset n D.card, (w ∘ σ) i ≤ ∑ i ∈ D, w i := by
    rw [← hsum_eq]
    exact sorted_prefix_sum_le hσ hD'_card
  constructor
  · unfold sortedFdp condFdp
    by_cases h0 : D.card = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      have hk_pos : (0 : ℝ) < (D.card : ℝ) := by
        exact_mod_cast (Nat.pos_of_ne_zero h0)
      exact div_le_div_of_nonneg_right hcore hk_pos.le
  · unfold sortedFnp condFnp
    by_cases hn : D.card = n
    · simp [hn]
    · simp only [hn, ↓reduceIte]
      have hD_le : D.card ≤ n := by
        calc D.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ D
          _ = n := by simp
      have hrem_pos : (0 : ℝ) < ((n - D.card : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < n - D.card by omega)
      have htot_eq : ∑ j : Fin n, (w ∘ σ) j = ∑ i : Fin n, w i := by
        refine Finset.sum_bij (fun j _ => σ j) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => σ.injective h)
          (fun i _ => ⟨σ.symm i, Finset.mem_univ _, by simp⟩) (fun _ _ => rfl)
      have hcomp1 : ∑ i ∈ (prefixFinset n D.card)ᶜ, (1 - (w ∘ σ) i) =
          ((n - D.card : ℕ) : ℝ) - ((∑ j : Fin n, (w ∘ σ) j) -
            ∑ i ∈ prefixFinset n D.card, (w ∘ σ) i) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_compl, Fintype.card_fin,
          card_prefixFinset hD_le, nsmul_eq_mul, mul_one]
        have hadd := Finset.sum_add_sum_compl (prefixFinset n D.card) (w ∘ σ)
        linarith
      have hcomp2 : ∑ i ∈ Dᶜ, (1 - w i) =
          ((n - D.card : ℕ) : ℝ) - ((∑ i : Fin n, w i) - ∑ i ∈ D, w i) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_compl, Fintype.card_fin,
          nsmul_eq_mul, mul_one]
        have hadd := Finset.sum_add_sum_compl D w
        linarith
      rw [hcomp1, hcomp2, htot_eq]
      exact div_le_div_of_nonneg_right (by linarith) hrem_pos.le

/-! ### Exact finite-sample threshold risks (Lemma 4.5, `lem:exact-threshold-risk`) -/

/-- Product-of-sums identity over Boolean vectors `Fin n → Bool`. -/
theorem sum_pi_bool_prod : ∀ (n : ℕ) (f : Fin n → Bool → ℝ),
    ∑ θ : Fin n → Bool, ∏ i : Fin n, f i (θ i) =
      ∏ i : Fin n, (f i false + f i true)
  | 0, f => by
    have huniq : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext θ
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      funext i
      exact i.elim0
    rw [huniq]
    simp
  | n + 1, f => by
    rw [Fin.prod_univ_succ]
    have hsplit : ∑ θ : Fin (n + 1) → Bool, ∏ i : Fin (n + 1), f i (θ i) =
        (∑ θ ∈ Finset.univ.filter (fun θ : Fin (n + 1) → Bool => θ 0 = false),
          ∏ i : Fin (n + 1), f i (θ i)) +
        (∑ θ ∈ Finset.univ.filter (fun θ : Fin (n + 1) → Bool => θ 0 = true),
          ∏ i : Fin (n + 1), f i (θ i)) := by
      have hnot : Finset.univ.filter (fun θ : Fin (n + 1) → Bool => θ 0 = true) =
          Finset.univ.filter (fun θ : Fin (n + 1) → Bool => ¬ (θ 0 = false)) := by
        ext θ; cases θ 0 <;> simp
      rw [hnot]
      exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hbranch : ∀ b : Bool,
        ∑ θ ∈ Finset.univ.filter (fun θ : Fin (n + 1) → Bool => θ 0 = b),
          ∏ i : Fin (n + 1), f i (θ i) =
        f 0 b * ∏ j : Fin n, (f j.succ false + f j.succ true) := by
      intro b
      have hbij : ∑ θ' : Fin n → Bool,
            ∏ i : Fin (n + 1), f i (Fin.cons (α := fun _ => Bool) b θ' i) =
          ∑ θ ∈ Finset.univ.filter (fun θ : Fin (n + 1) → Bool => θ 0 = b),
            ∏ i : Fin (n + 1), f i (θ i) := by
        refine Finset.sum_bij (fun θ' _ => Fin.cons (α := fun _ => Bool) b θ') ?_ ?_ ?_ ?_
        · intro θ' _; simp
        · intro θ₁ _ θ₂ _ hEq
          funext j
          have h := congrFun hEq j.succ
          simpa using h
        · intro θ hθ
          have h0 : θ 0 = b := (Finset.mem_filter.mp hθ).2
          refine ⟨fun j => θ j.succ, Finset.mem_univ _, ?_⟩
          funext i
          refine Fin.cases ?_ ?_ i
          · simp [h0]
          · intro j; simp
        · intro _ _; rfl
      rw [← hbij]
      have hstep : ∀ θ' : Fin n → Bool,
          ∏ i : Fin (n + 1), f i (Fin.cons (α := fun _ => Bool) b θ' i) =
            f 0 b * ∏ j : Fin n, f j.succ (θ' j) := by
        intro θ'
        rw [Fin.prod_univ_succ]
        simp
      simp_rw [hstep, ← Finset.mul_sum]
      rw [sum_pi_bool_prod n (fun j => f j.succ)]
    rw [hsplit, hbranch false, hbranch true]
    ring

/-- Cell probabilities of an i.i.d. four-category `(Θᵢ, δᵢ) ∈ Bool × Bool` classification. -/
def cellProb (p01 p11 p00 p10 : ℝ) : Bool × Bool → ℝ
  | (false, true) => p01
  | (true, true) => p11
  | (false, false) => p00
  | (true, false) => p10

/-- Joint product weight `∏ i, P(Θᵢ, δᵢ)` for `n` i.i.d. coordinates. -/
def jointCellWeight (n : ℕ) (p01 p11 p00 p10 : ℝ) (θ δ : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, cellProb p01 p11 p00 p10 (θ i, δ i)

/-- Exact finite-sample expected FDP of an i.i.d. coordinatewise threshold rule. -/
noncomputable def exactIidFdr (n : ℕ) (p01 p11 p00 p10 : ℝ) : ℝ :=
  ∑ δ : Fin n → Bool, ∑ θ : Fin n → Bool, jointCellWeight n p01 p11 p00 p10 θ δ * fdp θ δ

/-- Exact finite-sample expected FNR of an i.i.d. coordinatewise threshold rule. -/
noncomputable def exactIidFnr (n : ℕ) (p01 p11 p00 p10 : ℝ) : ℝ :=
  ∑ δ : Fin n → Bool, ∑ θ : Fin n → Bool, jointCellWeight n p01 p11 p00 p10 θ δ * fnp θ δ

/-- **Lemma 4.5 (`lem:exact-threshold-risk`, FDR part)**:
For i.i.d. cells with `p₀₁ + p₁₁ = p`, `p₀₀ + p₁₀ = 1 - p`, and `p > 0`,
`FDR_n = (p₀₁ / p) [1 - (1 - p)^n]`. -/
theorem exactIidFdr_eq (n : ℕ) {p01 p11 p00 p10 p : ℝ}
    (hp : p01 + p11 = p) (hs : p00 + p10 = 1 - p) (hp_pos : 0 < p) :
    exactIidFdr n p01 p11 p00 p10 = (p01 / p) * (1 - (1 - p) ^ n) := by
  let marg : (Fin n → Bool) → ℝ := fun δ => ∏ i : Fin n, (if δ i then p else 1 - p)
  have hmarg_sum : ∑ δ : Fin n → Bool, marg δ = 1 := by
    have h := sum_pi_bool_prod n (fun _ b => if b then p else 1 - p)
    have hsimp : (∏ _i : Fin n, ((if false then p else 1 - p) + (if true then p else 1 - p))) = 1 := by
      simp [sub_add_cancel]
    simpa [marg, hsimp] using h
  have hinner : ∀ δ : Fin n → Bool,
      ∑ θ : Fin n → Bool, jointCellWeight n p01 p11 p00 p10 θ δ * fdp θ δ =
        if δ = (fun _ => false) then 0 else (p01 / p) * marg δ := by
    intro δ
    by_cases hδ0 : δ = (fun _ => false)
    · subst hδ0
      simp [fdp_rejectNone]
    · simp only [hδ0, ↓reduceIte]
      have hR_pos : 0 < rejCount δ := by
        unfold rejCount
        rw [Finset.card_pos]
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        apply hδ0
        funext i
        have hi : i ∉ Finset.univ.filter (fun j : Fin n => δ j = true) := by simp [hempty]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Bool.eq_false_iff.mpr hi
      have hmax : max (rejCount δ) 1 = rejCount δ := max_eq_left hR_pos
      have hfdp_rew : ∀ θ : Fin n → Bool,
          fdp θ δ = ((rejCount δ : ℝ))⁻¹ *
            ∑ j ∈ Finset.univ.filter (fun i : Fin n => δ i = true),
              (if θ j = false then (1 : ℝ) else 0) := by
        intro θ
        unfold fdp falseDisc
        rw [hmax, div_eq_inv_mul]
        congr 1
        have hcard : (Finset.univ.filter (fun i : Fin n => θ i = false ∧ δ i = true)).card =
            ((Finset.univ.filter (fun i : Fin n => δ i = true)).filter
              (fun j : Fin n => θ j = false)).card := by
          congr 1
          ext i
          simp [and_comm]
        rw [hcard, Finset.card_filter]
        simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      simp_rw [hfdp_rew]
      have hswap : ∑ θ : Fin n → Bool,
          jointCellWeight n p01 p11 p00 p10 θ δ *
            ((rejCount δ : ℝ)⁻¹ *
              ∑ j ∈ Finset.univ.filter (fun i : Fin n => δ i = true),
                (if θ j = false then (1 : ℝ) else 0)) =
          (rejCount δ : ℝ)⁻¹ *
            ∑ j ∈ Finset.univ.filter (fun i : Fin n => δ i = true),
              ∑ θ : Fin n → Bool,
                jointCellWeight n p01 p11 p00 p10 θ δ *
                  (if θ j = false then (1 : ℝ) else 0) := by
        have h1 : ∀ θ : Fin n → Bool,
            jointCellWeight n p01 p11 p00 p10 θ δ *
              ((rejCount δ : ℝ)⁻¹ *
                ∑ j ∈ Finset.univ.filter (fun i : Fin n => δ i = true),
                  (if θ j = false then (1 : ℝ) else 0)) =
            (rejCount δ : ℝ)⁻¹ *
              ∑ j ∈ Finset.univ.filter (fun i : Fin n => δ i = true),
                jointCellWeight n p01 p11 p00 p10 θ δ *
                  (if θ j = false then (1 : ℝ) else 0) := by
          intro θ
          rw [← mul_assoc, mul_comm (jointCellWeight n p01 p11 p00 p10 θ δ), mul_assoc,
            Finset.mul_sum]
        simp_rw [h1]
        rw [← Finset.mul_sum, Finset.sum_comm]
      rw [hswap]
      have hterm_j : ∀ j ∈ Finset.univ.filter (fun i : Fin n => δ i = true),
          ∑ θ : Fin n → Bool,
            jointCellWeight n p01 p11 p00 p10 θ δ *
              (if θ j = false then (1 : ℝ) else 0) =
          (p01 / p) * marg δ := by
        intro j hj
        have hδj : δ j = true := (Finset.mem_filter.mp hj).2
        let g : Fin n → Bool → ℝ := fun i b =>
          if i = j then (if b = false then p01 else 0)
          else cellProb p01 p11 p00 p10 (b, δ i)
        have hprod_eq : ∀ θ : Fin n → Bool,
            jointCellWeight n p01 p11 p00 p10 θ δ * (if θ j = false then (1 : ℝ) else 0) =
              ∏ i : Fin n, g i (θ i) := by
          intro θ
          unfold jointCellWeight
          have hmem : j ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ j
          rw [← Finset.mul_prod_erase Finset.univ _ hmem,
            ← Finset.mul_prod_erase Finset.univ (fun i => g i (θ i)) hmem]
          have hrest : ∏ i ∈ Finset.univ.erase j, cellProb p01 p11 p00 p10 (θ i, δ i) =
              ∏ i ∈ Finset.univ.erase j, g i (θ i) := by
            refine Finset.prod_congr rfl fun i hi => ?_
            have hne : i ≠ j := (Finset.mem_erase.mp hi).1
            simp [g, hne]
          rw [hrest, mul_comm (cellProb p01 p11 p00 p10 (θ j, δ j)), mul_assoc,
            mul_comm (∏ i ∈ Finset.univ.erase j, g i (θ i))]
          congr 1
          cases hθj : θ j <;> simp [g, hδj, cellProb]
        simp_rw [hprod_eq]
        rw [sum_pi_bool_prod n g]
        have hmem : j ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ j
        rw [← Finset.mul_prod_erase Finset.univ _ hmem]
        have hmarg_split : marg δ =
            p * ∏ i ∈ Finset.univ.erase j, (if δ i then p else 1 - p) := by
          unfold marg
          rw [← Finset.mul_prod_erase Finset.univ _ hmem, hδj]
          simp
        rw [hmarg_split]
        have hg_j : g j false + g j true = p01 := by simp [g]
        have hg_rest : ∏ i ∈ Finset.univ.erase j, (g i false + g i true) =
            ∏ i ∈ Finset.univ.erase j, (if δ i then p else 1 - p) := by
          refine Finset.prod_congr rfl fun i hi => ?_
          have hne : i ≠ j := (Finset.mem_erase.mp hi).1
          cases hδi : δ i
          · simp [g, hne, hδi, cellProb, hs]
          · simp [g, hne, hδi, cellProb, hp]
        rw [hg_j, hg_rest]
        field_simp [hp_pos.ne']
      rw [Finset.sum_congr rfl hterm_j, Finset.sum_const, nsmul_eq_mul]
      have hR_ne : (rejCount δ : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hR_pos)
      unfold rejCount at hR_ne ⊢
      field_simp [hR_ne]
  unfold exactIidFdr
  simp_rw [hinner]
  let δ0 : Fin n → Bool := fun _ => false
  have hmem0 : δ0 ∈ (Finset.univ : Finset (Fin n → Bool)) := Finset.mem_univ δ0
  rw [← Finset.add_sum_erase _ _ hmem0]
  have h0_val : (if δ0 = (fun _ => false) then (0 : ℝ) else (p01 / p) * marg δ0) = 0 := by
    simp [δ0]
  rw [h0_val, zero_add]
  have herase : ∑ δ ∈ Finset.univ.erase δ0,
      (if δ = (fun _ => false) then (0 : ℝ) else (p01 / p) * marg δ) =
      (p01 / p) * ∑ δ ∈ Finset.univ.erase δ0, marg δ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun δ hδ => ?_
    have hne : δ ≠ δ0 := (Finset.mem_erase.mp hδ).1
    simp [δ0, hne]
  rw [herase]
  have hsum_erase : ∑ δ ∈ Finset.univ.erase δ0, marg δ = 1 - (1 - p) ^ n := by
    have hsplit := Finset.add_sum_erase Finset.univ marg hmem0
    have hm0 : marg δ0 = (1 - p) ^ n := by simp [marg, δ0]
    linarith
  rw [hsum_erase]

/-- **Lemma 4.5 (`lem:exact-threshold-risk`, FNR part)**:
For i.i.d. cells with `p₀₁ + p₁₁ = p`, `p₀₀ + p₁₀ = 1 - p`, and `p < 1`,
`FNR_n = (p₁₀ / (1 - p)) [1 - p^n]`. -/
theorem exactIidFnr_eq (n : ℕ) {p01 p11 p00 p10 p : ℝ}
    (hp : p01 + p11 = p) (hs : p00 + p10 = 1 - p) (hp_lt : p < 1) :
    exactIidFnr n p01 p11 p00 p10 = (p10 / (1 - p)) * (1 - p ^ n) := by
  have hs_pos : 0 < 1 - p := sub_pos.mpr hp_lt
  -- Dualize by flipping both `θ` and `δ`: `(θ, δ) ↦ (!θ, !δ)` swaps `(V, R)` with `(U, S)`
  have hflip : exactIidFnr n p01 p11 p00 p10 = exactIidFdr n p10 p00 p11 p01 := by
    unfold exactIidFnr exactIidFdr
    refine Finset.sum_bij (fun δ _ => fun i => !δ i) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro δ₁ _ δ₂ _ hEq
      funext i
      have h := congrFun hEq i
      cases h1 : δ₁ i <;> cases h2 : δ₂ i <;> simp_all
    · intro δ _
      refine ⟨fun i => !δ i, Finset.mem_univ _, ?_⟩
      funext i; dsimp only; cases δ i <;> rfl
    · intro δ _
      refine Finset.sum_bij (fun θ _ => fun i => !θ i) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro θ₁ _ θ₂ _ hEq
        funext i
        have h := congrFun hEq i
        cases h1 : θ₁ i <;> cases h2 : θ₂ i <;> simp_all
      · intro θ _
        refine ⟨fun i => !θ i, Finset.mem_univ _, ?_⟩
        funext i; dsimp only; cases θ i <;> rfl
      · intro θ _
        have hw : jointCellWeight n p01 p11 p00 p10 θ δ =
            jointCellWeight n p10 p00 p11 p01 (fun i => !θ i) (fun i => !δ i) := by
          unfold jointCellWeight
          refine Finset.prod_congr rfl fun i _ => ?_
          dsimp only; cases θ i <;> cases δ i <;> rfl
        have hfnp : fnp θ δ = fdp (fun i => !θ i) (fun i => !δ i) := by
          unfold fnp fdp falseNonDisc falseDisc
          rw [accCount_eq_card]
          unfold rejCount
          have h1 : (Finset.univ.filter (fun i : Fin n => θ i = true ∧ δ i = false)).card =
              (Finset.univ.filter (fun i : Fin n => (!θ i) = false ∧ (!δ i) = true)).card := by
            congr 1; ext i; cases θ i <;> cases δ i <;> simp
          have h2 : (Finset.univ.filter (fun i : Fin n => δ i = false)).card =
              (Finset.univ.filter (fun i : Fin n => (!δ i) = true)).card := by
            congr 1; ext i; cases δ i <;> simp
          rw [h1, h2]
        rw [hw, hfnp]
  rw [hflip, exactIidFdr_eq n (p := 1 - p) (by linarith) (by linarith) hs_pos]
  have hbase : 1 - (1 - p) = p := by ring
  rw [hbase]

/-- **Lemma 4.5 (`lem:exact-threshold-risk`, Gaussian specialization)** for any finite threshold
`t ∈ ℝ`: exact formulas and finite-sample upper bounds `FDR_n(t) ≤ q_a(t)`, `FNR_n(t) ≤ r_a(t)`. -/
theorem gaussian_exact_threshold_risks (n : ℕ) (c : CurveParams) (t : ℝ) :
    let p01 := c.pi0 * stdNormalTail t
    let p11 := c.pi1 * stdNormalTail (t - c.a)
    let p00 := c.pi0 * stdNormalCDF t
    let p10 := c.pi1 * stdNormalCDF (t - c.a)
    (exactIidFdr n p01 p11 p00 p10 = oracleFdr c t * (1 - (1 - rejProb c t) ^ n) ∧
      exactIidFdr n p01 p11 p00 p10 ≤ oracleFdr c t) ∧
    (exactIidFnr n p01 p11 p00 p10 = oracleFnr c t * (1 - (rejProb c t) ^ n) ∧
      exactIidFnr n p01 p11 p00 p10 ≤ oracleFnr c t) := by
  intro p01 p11 p00 p10
  have hp : p01 + p11 = rejProb c t := rfl
  have hs : p00 + p10 = 1 - rejProb c t := by
    have : p00 + p10 = accProb c t := rfl
    linarith [rejProb_add_accProb c t]
  have hp_pos := rejProb_pos c t
  have hp_lt := rejProb_lt_one c t
  have h1mp_nonneg : 0 ≤ 1 - rejProb c t := sub_nonneg.mpr hp_lt.le
  have hfdr := exactIidFdr_eq n hp hs hp_pos
  have hfnr := exactIidFnr_eq n hp hs hp_lt
  have hq_eq : p01 / rejProb c t = oracleFdr c t := rfl
  have hr_eq : p10 / (1 - rejProb c t) = oracleFnr c t := by
    rw [← accProb_eq_one_sub_rejProb c t]; rfl
  rw [hq_eq] at hfdr
  rw [hr_eq] at hfnr
  constructor
  · refine ⟨hfdr, ?_⟩
    rw [hfdr]
    have hpow : 0 ≤ (1 - rejProb c t) ^ n := pow_nonneg h1mp_nonneg n
    nlinarith [oracleFdr_pos c t]
  · refine ⟨hfnr, ?_⟩
    rw [hfnr]
    have hpow : 0 ≤ (rejProb c t) ^ n := pow_nonneg hp_pos.le n
    nlinarith [oracleFnr_pos c t]

/-- **Proposition 8.1 (`prop:boundaries`) & Theorem 9.8(a)**: Exact finite-sample risks of
reject-none (`0, π₁`), reject-all (`π₀, 0`), and the shared-seed endpoint mixture with
rejection probability `γ = min(1, α / π₀)`. -/
theorem endpoint_mixture_finite_risks (n : ℕ) (hn : 1 ≤ n) (c : CurveParams)
    {α : ℝ} (hα : 0 ≤ α) :
    let γ : ℝ := min 1 (α / c.pi0)
    (exactIidFdr n 0 0 c.pi0 c.pi1 = 0 ∧ exactIidFnr n 0 0 c.pi0 c.pi1 = c.pi1) ∧
    (exactIidFdr n c.pi0 c.pi1 0 0 = c.pi0 ∧ exactIidFnr n c.pi0 c.pi1 0 0 = 0) ∧
    (0 ≤ γ ∧ γ ≤ 1 ∧ γ * c.pi0 = min α c.pi0 ∧ γ * c.pi0 ≤ α ∧
      (1 - γ) * c.pi1 = endpointChord c α) := by
  intro γ
  have hnone_fdr : exactIidFdr n 0 0 c.pi0 c.pi1 = 0 := by
    unfold exactIidFdr
    refine Finset.sum_eq_zero fun δ _ => Finset.sum_eq_zero fun θ _ => ?_
    by_cases hδ0 : δ = (fun _ => false)
    · subst hδ0; simp [fdp_rejectNone]
    · have hex : ∃ i : Fin n, δ i = true := by
        by_contra hall
        push Not at hall
        apply hδ0
        funext i
        exact Bool.eq_false_iff.mpr (hall i)
      obtain ⟨i, hi⟩ := hex
      have hzero : jointCellWeight n 0 0 c.pi0 c.pi1 θ δ = 0 := by
        unfold jointCellWeight
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        cases θ i <;> simp [hi, cellProb]
      rw [hzero, zero_mul]
  have hnone_fnr : exactIidFnr n 0 0 c.pi0 c.pi1 = c.pi1 := by
    have h := exactIidFnr_eq n (p01 := 0) (p11 := 0) (p00 := c.pi0) (p10 := c.pi1) (p := 0)
      (by ring) (by linarith [c.pi0_add_pi1]) (by norm_num)
    have h0n : (0 : ℝ) ^ n = 0 := zero_pow (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hn))
    rw [h, h0n]
    ring
  have hall_fdr : exactIidFdr n c.pi0 c.pi1 0 0 = c.pi0 := by
    have h := exactIidFdr_eq n (p01 := c.pi0) (p11 := c.pi1) (p00 := 0) (p10 := 0) (p := 1)
      c.pi0_add_pi1 (by ring) (by norm_num)
    have h0n : (1 - (1 : ℝ)) ^ n = 0 := by
      rw [sub_self]
      exact zero_pow (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hn))
    rw [h, h0n]
    ring
  have hall_fnr : exactIidFnr n c.pi0 c.pi1 0 0 = 0 := by
    unfold exactIidFnr
    refine Finset.sum_eq_zero fun δ _ => Finset.sum_eq_zero fun θ _ => ?_
    by_cases hδ1 : δ = (fun _ => true)
    · subst hδ1; simp [fnp_rejectAll]
    · have hex : ∃ i : Fin n, δ i = false := by
        by_contra hall
        push Not at hall
        apply hδ1
        funext i
        cases h : δ i
        · exact absurd h (hall i)
        · rfl
      obtain ⟨i, hi⟩ := hex
      have hzero : jointCellWeight n c.pi0 c.pi1 0 0 θ δ = 0 := by
        unfold jointCellWeight
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        cases θ i <;> simp [hi, cellProb]
      rw [hzero, zero_mul]
  refine ⟨⟨hnone_fdr, hnone_fnr⟩, ⟨hall_fdr, hall_fnr⟩, ?_⟩
  have hγ0 : 0 ≤ γ := le_min (by norm_num) (div_nonneg hα c.pi0_pos.le)
  have hγ1 : γ ≤ 1 := min_le_left _ _
  refine ⟨hγ0, hγ1, ?_, ?_, ?_⟩
  · dsimp [γ]
    rcases le_or_gt α c.pi0 with hle | hgt
    · rw [min_eq_right ((div_le_one c.pi0_pos).mpr hle), min_eq_left hle]
      field_simp [c.pi0_pos.ne']
    · rw [min_eq_left ((one_le_div c.pi0_pos).mpr hgt.le), min_eq_right hgt.le, one_mul]
  · dsimp [γ]
    have hle : min 1 (α / c.pi0) ≤ α / c.pi0 := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_right hle c.pi0_pos.le
    have hcancel : α / c.pi0 * c.pi0 = α := div_mul_cancel₀ α c.pi0_pos.ne'
    linarith
  · dsimp [γ]
    rcases le_or_gt α c.pi0 with hle | hgt
    · rw [min_eq_right ((div_le_one c.pi0_pos).mpr hle), endpointChord_eq_of_le_pi0 c hle]
      ring
    · rw [min_eq_left ((one_le_div c.pi0_pos).mpr hgt.le), endpointChord_eq_zero_of_ge_pi0 c hgt.le]
      ring

end GaussianFdrFnr
