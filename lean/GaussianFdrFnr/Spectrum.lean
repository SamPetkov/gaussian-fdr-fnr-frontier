import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectrum of the Equicorrelation Matrix

This module formalizes Proposition 3.1 (`prop:spectrum`) of *The exact FDR--FNR frontier and a
separable gap under one-factor Gaussian dependence* (Hexagon `2611.00659v1`).

For `ρ ∈ (0, 1)` and `n ≥ 1`, the equicorrelation covariance matrix
`Σ_n = (1 - ρ) I_n + ρ 1_n 1_nᵀ` has:
- eigenvalue `1 + (n - 1) ρ` on the line spanned by `1_n`;
- eigenvalue `1 - ρ` on the `(n - 1)`-dimensional orthogonal complement `1_n⊥`
  (exhibited via an explicit linearly independent spanning family of `n - 1` eigenvectors);
- exact Euclidean operator norms `‖Σ_n‖_op = 1 + (n - 1) ρ` and `‖Σ_n - I_n‖_op = ρ (n - 1)`.
-/

namespace GaussianFdrFnr

/-- The `n × n` equicorrelation matrix `Σ_n = (1 - ρ) I_n + ρ 1_n 1_nᵀ`. -/
def equicorrMatrix (n : ℕ) (ρ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i = j then 1 else ρ

/-- The all-ones vector `1_n ∈ ℝⁿ`. -/
def allOnes (n : ℕ) : Fin n → ℝ :=
  fun _ => 1

/-- Squared Euclidean norm `‖v‖₂² = ∑ i, vᵢ²`. -/
def l2NormSq {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (v i) ^ 2

/-- Euclidean norm `‖v‖₂ = √(∑ i, vᵢ²)`. -/
noncomputable def l2Norm {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  Real.sqrt (l2NormSq v)

theorem l2NormSq_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ l2NormSq v :=
  Finset.sum_nonneg (fun i _ => sq_nonneg (v i))

theorem l2Norm_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ l2Norm v :=
  Real.sqrt_nonneg _

theorem l2NormSq_allOnes (n : ℕ) : l2NormSq (allOnes n) = (n : ℝ) := by
  simp [l2NormSq, allOnes]

theorem l2Norm_allOnes (n : ℕ) : l2Norm (allOnes n) = Real.sqrt (n : ℝ) := by
  rw [l2Norm, l2NormSq_allOnes]

/-- Entrywise decomposition `Σ_n = (1 - ρ) I_n + ρ 1_n 1_nᵀ`. -/
theorem equicorrMatrix_eq_decomp (n : ℕ) (ρ : ℝ) (i j : Fin n) :
    equicorrMatrix n ρ i j =
      (1 - ρ) * (1 : Matrix (Fin n) (Fin n) ℝ) i j + ρ * (allOnes n i * allOnes n j) := by
  by_cases h : i = j
  · simp [equicorrMatrix, allOnes, Matrix.one_apply, h]
  · simp [equicorrMatrix, allOnes, h]

/-- Action of `Σ_n` on any vector `v ∈ ℝⁿ`. -/
theorem equicorrMatrix_mulVec_apply (n : ℕ) (ρ : ℝ) (v : Fin n → ℝ) (i : Fin n) :
    (equicorrMatrix n ρ).mulVec v i = (1 - ρ) * v i + ρ * ∑ j : Fin n, v j := by
  simp only [Matrix.mulVec, dotProduct, equicorrMatrix]
  have hterm : ∀ j : Fin n,
      (if i = j then (1 : ℝ) else ρ) * v j =
        (if i = j then (1 - ρ) * v j else 0) + ρ * v j := by
    intro j
    by_cases h : i = j
    · simp [h]; ring
    · simp [h]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mul_sum]
  simp

/-- Action of `Σ_n - I_n` on any vector `v ∈ ℝⁿ`. -/
theorem equicorrMatrix_sub_one_mulVec_apply (n : ℕ) (ρ : ℝ) (v : Fin n → ℝ) (i : Fin n) :
    (equicorrMatrix n ρ - 1).mulVec v i = ρ * (∑ j : Fin n, v j) - ρ * v i := by
  simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, equicorrMatrix, Matrix.one_apply]
  have hterm : ∀ j : Fin n,
      ((if i = j then (1 : ℝ) else ρ) - (if i = j then (1 : ℝ) else 0)) * v j =
        ρ * v j - (if i = j then ρ * v j else 0) := by
    intro j
    by_cases h : i = j
    · simp [h]
    · simp [h]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mul_sum]
  simp

/-- Proposition 3.1: `1_n` is an eigenvector of `Σ_n` with eigenvalue `1 + (n - 1) ρ`. -/
theorem equicorrMatrix_mulVec_allOnes (n : ℕ) (ρ : ℝ) :
    (equicorrMatrix n ρ).mulVec (allOnes n) = (1 + ((n : ℝ) - 1) * ρ) • allOnes n := by
  funext i
  rw [equicorrMatrix_mulVec_apply]
  simp only [allOnes, Pi.smul_apply, smul_eq_mul, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Proposition 3.1: every vector orthogonal to `1_n` is an eigenvector of `Σ_n` with
eigenvalue `1 - ρ`. -/
theorem equicorrMatrix_mulVec_of_orth {n : ℕ} (ρ : ℝ) {v : Fin n → ℝ}
    (hv : ∑ j : Fin n, v j = 0) :
    (equicorrMatrix n ρ).mulVec v = (1 - ρ) • v := by
  funext i
  rw [equicorrMatrix_mulVec_apply, hv]
  simp [Pi.smul_apply, smul_eq_mul]

/-- `1_n` is an eigenvector of `Σ_n - I_n` with eigenvalue `(n - 1) ρ`. -/
theorem equicorrMatrix_sub_one_mulVec_allOnes (n : ℕ) (ρ : ℝ) :
    (equicorrMatrix n ρ - 1).mulVec (allOnes n) = (((n : ℝ) - 1) * ρ) • allOnes n := by
  funext i
  rw [equicorrMatrix_sub_one_mulVec_apply]
  simp only [allOnes, Pi.smul_apply, smul_eq_mul, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Every vector orthogonal to `1_n` is an eigenvector of `Σ_n - I_n` with eigenvalue `-ρ`. -/
theorem equicorrMatrix_sub_one_mulVec_of_orth {n : ℕ} (ρ : ℝ) {v : Fin n → ℝ}
    (hv : ∑ j : Fin n, v j = 0) :
    (equicorrMatrix n ρ - 1).mulVec v = (-ρ) • v := by
  funext i
  rw [equicorrMatrix_sub_one_mulVec_apply, hv]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Explicit basis `e_{k+1} - e_0` (`k = 0, ..., n - 2`) of the `(n - 1)`-dimensional
orthogonal complement `1_n⊥`. -/
def orthBasisVec (n : ℕ) (_hn : 1 ≤ n) (k : Fin (n - 1)) : Fin n → ℝ :=
  fun i => (if i.val = k.val + 1 then 1 else 0) - (if i.val = 0 then 1 else 0)

theorem orthBasisVec_sum_zero (n : ℕ) (hn : 1 ≤ n) (k : Fin (n - 1)) :
    ∑ i : Fin n, orthBasisVec n hn k i = 0 := by
  simp only [orthBasisVec, Finset.sum_sub_distrib]
  have h1 : ∑ i : Fin n, (if i.val = k.val + 1 then (1 : ℝ) else 0) = 1 := by
    let idx : Fin n := ⟨k.val + 1, by omega⟩
    have hiff : ∀ i : Fin n, (i.val = k.val + 1) ↔ i = idx := by
      intro i
      exact ⟨fun h => Fin.ext h, fun h => by subst h; rfl⟩
    simp_rw [hiff]
    rw [Finset.sum_ite_eq']
    simp
  have h0 : ∑ i : Fin n, (if i.val = 0 then (1 : ℝ) else 0) = 1 := by
    let idx0 : Fin n := ⟨0, by omega⟩
    have hiff : ∀ i : Fin n, (i.val = 0) ↔ i = idx0 := by
      intro i
      exact ⟨fun h => Fin.ext h, fun h => by subst h; rfl⟩
    simp_rw [hiff]
    rw [Finset.sum_ite_eq']
    simp
  rw [h1, h0, sub_self]

theorem orthBasisVec_eigen (n : ℕ) (hn : 1 ≤ n) (ρ : ℝ) (k : Fin (n - 1)) :
    (equicorrMatrix n ρ).mulVec (orthBasisVec n hn k) = (1 - ρ) • orthBasisVec n hn k :=
  equicorrMatrix_mulVec_of_orth ρ (orthBasisVec_sum_zero n hn k)

/-- The `n - 1` eigenvectors `orthBasisVec` are linearly independent. -/
theorem orthBasisVec_linearIndependent (n : ℕ) (hn : 1 ≤ n) (a : Fin (n - 1) → ℝ)
    (h : ∀ i : Fin n, ∑ k : Fin (n - 1), a k * orthBasisVec n hn k i = 0) :
    ∀ k : Fin (n - 1), a k = 0 := by
  intro k0
  have hi := h ⟨k0.val + 1, by omega⟩
  have hterm : ∀ k : Fin (n - 1),
      a k * orthBasisVec n hn k ⟨k0.val + 1, by omega⟩ = if k0 = k then a k else 0 := by
    intro k
    simp only [orthBasisVec]
    have hne0 : ¬ (k0.val + 1 = 0) := by omega
    simp only [hne0, ↓reduceIte, sub_zero]
    by_cases hk : k0 = k
    · subst hk; simp
    · have hval : k0.val ≠ k.val := fun heq => hk (Fin.ext heq)
      simp [hk, hval]
  simp_rw [hterm] at hi
  rw [Finset.sum_ite_eq] at hi
  simpa using hi

/-- Every vector in `1_n⊥` is a linear combination of the `n - 1` basis eigenvectors. -/
theorem orthBasisVec_span (n : ℕ) (hn : 1 ≤ n) {v : Fin n → ℝ}
    (hv : ∑ i : Fin n, v i = 0) (i : Fin n) :
    v i = ∑ k : Fin (n - 1), v ⟨k.val + 1, by omega⟩ * orthBasisVec n hn k i := by
  by_cases hi0 : i.val = 0
  · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
    have hterm : ∀ k : Fin (n - 1),
        v ⟨k.val + 1, by omega⟩ * orthBasisVec n hn k i = - v ⟨k.val + 1, by omega⟩ := by
      intro k
      simp only [orthBasisVec, hi0, ↓reduceIte]
      simp
    simp_rw [hterm, Finset.sum_neg_distrib]
    have hsplit : ∑ j : Fin n, v j =
        v ⟨0, by omega⟩ + ∑ k : Fin (n - 1), v ⟨k.val + 1, by omega⟩ := by
      have hmem : (⟨0, by omega⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
      rw [← Finset.add_sum_erase _ _ hmem]
      congr 1
      refine Finset.sum_bij (fun (j : Fin n) (hj : j ∈ Finset.univ.erase ⟨0, by omega⟩) =>
          (⟨j.val - 1, by
            have hne : j ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hj).1
            have hjpos : 0 < j.val := Nat.pos_of_ne_zero (fun h0 => hne (Fin.ext h0))
            omega⟩ : Fin (n - 1))) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro j₁ hj₁ j₂ hj₂ hEq
        have h1 : j₁ ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hj₁).1
        have h2 : j₂ ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hj₂).1
        have hp1 : 0 < j₁.val := Nat.pos_of_ne_zero (fun h0 => h1 (Fin.ext h0))
        have hp2 : 0 < j₂.val := Nat.pos_of_ne_zero (fun h0 => h2 (Fin.ext h0))
        have hval : j₁.val - 1 = j₂.val - 1 := congrArg Fin.val hEq
        exact Fin.ext (by omega)
      · intro k _
        refine ⟨⟨k.val + 1, by omega⟩, ?_, ?_⟩
        · simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          intro hEq
          have : k.val + 1 = 0 := congrArg Fin.val hEq
          omega
        · exact Fin.ext (by simp)
      · intro j hj
        have hne : j ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hj).1
        have hjpos : 0 < j.val := Nat.pos_of_ne_zero (fun h0 => hne (Fin.ext h0))
        congr 1
        exact Fin.ext (by dsimp only; omega)
    rw [hi_eq]
    linarith
  · have hipos : 0 < i.val := Nat.pos_of_ne_zero hi0
    let k0 : Fin (n - 1) := ⟨i.val - 1, by omega⟩
    have hterm : ∀ k : Fin (n - 1),
        v ⟨k.val + 1, by omega⟩ * orthBasisVec n hn k i =
          if k0 = k then v ⟨k.val + 1, by omega⟩ else 0 := by
      intro k
      simp only [orthBasisVec, hi0, ↓reduceIte, sub_zero]
      by_cases hk : k0 = k
      · subst hk
        have hval : i.val = k0.val + 1 := by dsimp [k0]; omega
        rw [if_pos hval, if_pos rfl, mul_one]
      · have hval : ¬ (i.val = k.val + 1) := by
          intro heq
          apply hk
          exact Fin.ext (by dsimp [k0]; omega)
        rw [if_neg hval, if_neg hk, mul_zero]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte]
    congr 1
    exact Fin.ext (by dsimp [k0]; omega)

/-- Orthogonal decomposition of `‖v‖₂²`, `‖Σ_n v‖₂²`, and `‖(Σ_n - I_n) v‖₂²` into the `1_n`
and `1_n⊥` eigenspaces. -/
theorem equicorrMatrix_orth_l2NormSq {n : ℕ} (hn : 1 ≤ n) (ρ : ℝ) (v : Fin n → ℝ) :
    let c : ℝ := (∑ j : Fin n, v j) / (n : ℝ)
    let vperp : Fin n → ℝ := fun i => v i - c
    (∑ i : Fin n, vperp i = 0) ∧
    (l2NormSq v = (n : ℝ) * c ^ 2 + l2NormSq vperp) ∧
    (l2NormSq ((equicorrMatrix n ρ).mulVec v) =
      (1 + ((n : ℝ) - 1) * ρ) ^ 2 * ((n : ℝ) * c ^ 2) + (1 - ρ) ^ 2 * l2NormSq vperp) ∧
    (l2NormSq ((equicorrMatrix n ρ - 1).mulVec v) =
      (((n : ℝ) - 1) * ρ) ^ 2 * ((n : ℝ) * c ^ 2) + ρ ^ 2 * l2NormSq vperp) := by
  intro c vperp
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hsum_v : ∑ j : Fin n, v j = (n : ℝ) * c := by
    dsimp [c]
    field_simp [hn_ne]
  have hsum_perp : ∑ i : Fin n, vperp i = 0 := by
    simp only [vperp, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hsum_v, sub_self]
  have hv_sq : l2NormSq v = (n : ℝ) * c ^ 2 + l2NormSq vperp := by
    have hpt : ∀ i : Fin n, (v i) ^ 2 = c ^ 2 + 2 * c * vperp i + (vperp i) ^ 2 := by
      intro i; dsimp [vperp]; ring
    simp only [l2NormSq]
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hsum_perp]
    ring
  have hsig_sq : l2NormSq ((equicorrMatrix n ρ).mulVec v) =
      (1 + ((n : ℝ) - 1) * ρ) ^ 2 * ((n : ℝ) * c ^ 2) + (1 - ρ) ^ 2 * l2NormSq vperp := by
    have hpt : ∀ i : Fin n,
        ((equicorrMatrix n ρ).mulVec v i) ^ 2 =
          (1 + ((n : ℝ) - 1) * ρ) ^ 2 * c ^ 2 +
            2 * (1 + ((n : ℝ) - 1) * ρ) * (1 - ρ) * c * vperp i +
            (1 - ρ) ^ 2 * (vperp i) ^ 2 := by
      intro i
      rw [equicorrMatrix_mulVec_apply, hsum_v]
      have hvi : v i = c + vperp i := by dsimp [vperp]; ring
      rw [hvi]
      ring
    simp only [l2NormSq]
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum, hsum_perp]
    ring
  have hsub_sq : l2NormSq ((equicorrMatrix n ρ - 1).mulVec v) =
      (((n : ℝ) - 1) * ρ) ^ 2 * ((n : ℝ) * c ^ 2) + ρ ^ 2 * l2NormSq vperp := by
    have hpt : ∀ i : Fin n,
        ((equicorrMatrix n ρ - 1).mulVec v i) ^ 2 =
          (((n : ℝ) - 1) * ρ) ^ 2 * c ^ 2 -
            2 * (((n : ℝ) - 1) * ρ) * ρ * c * vperp i +
            ρ ^ 2 * (vperp i) ^ 2 := by
      intro i
      rw [equicorrMatrix_sub_one_mulVec_apply, hsum_v]
      have hvi : v i = c + vperp i := by dsimp [vperp]; ring
      rw [hvi]
      ring
    simp only [l2NormSq]
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum, hsum_perp]
    ring
  exact ⟨hsum_perp, hv_sq, hsig_sq, hsub_sq⟩

/-- Proposition 3.1: Euclidean operator-norm upper bound `‖Σ_n v‖₂ ≤ (1 + (n - 1) ρ) ‖v‖₂`. -/
theorem equicorrMatrix_l2Norm_le {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (v : Fin n → ℝ) :
    l2Norm ((equicorrMatrix n ρ).mulVec v) ≤ (1 + ((n : ℝ) - 1) * ρ) * l2Norm v := by
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlam1_pos : 0 ≤ 1 + ((n : ℝ) - 1) * ρ := by nlinarith
  obtain ⟨_, hv_sq, hsig_sq, _⟩ := equicorrMatrix_orth_l2NormSq hn ρ v
  have hvp_nonneg : 0 ≤ l2NormSq (fun i : Fin n => v i - (∑ j : Fin n, v j) / (n : ℝ)) :=
    l2NormSq_nonneg _
  have hcomp : (1 - ρ) ^ 2 ≤ (1 + ((n : ℝ) - 1) * ρ) ^ 2 := by nlinarith
  have hsq : l2NormSq ((equicorrMatrix n ρ).mulVec v) ≤
      (1 + ((n : ℝ) - 1) * ρ) ^ 2 * l2NormSq v := by
    rw [hsig_sq, hv_sq]
    nlinarith
  calc l2Norm ((equicorrMatrix n ρ).mulVec v)
      = Real.sqrt (l2NormSq ((equicorrMatrix n ρ).mulVec v)) := rfl
    _ ≤ Real.sqrt ((1 + ((n : ℝ) - 1) * ρ) ^ 2 * l2NormSq v) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt ((1 + ((n : ℝ) - 1) * ρ) ^ 2) * Real.sqrt (l2NormSq v) :=
        Real.sqrt_mul (sq_nonneg _) _
    _ = (1 + ((n : ℝ) - 1) * ρ) * l2Norm v := by rw [Real.sqrt_sq hlam1_pos, l2Norm]

/-- Proposition 3.1: operator-norm bound for `Σ_n` is attained at `1_n`. -/
theorem equicorrMatrix_l2Norm_allOnes {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ} (hρ0 : 0 < ρ) :
    l2Norm ((equicorrMatrix n ρ).mulVec (allOnes n)) =
      (1 + ((n : ℝ) - 1) * ρ) * l2Norm (allOnes n) := by
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlam1_nonneg : 0 ≤ 1 + ((n : ℝ) - 1) * ρ := by nlinarith
  rw [equicorrMatrix_mulVec_allOnes]
  have hsq : l2NormSq ((1 + ((n : ℝ) - 1) * ρ) • allOnes n) =
      (1 + ((n : ℝ) - 1) * ρ) ^ 2 * l2NormSq (allOnes n) := by
    simp only [l2NormSq, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [l2Norm, hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hlam1_nonneg, l2Norm]

/-- Proposition 3.1: Euclidean operator-norm upper bound
`‖(Σ_n - I_n) v‖₂ ≤ ρ (n - 1) ‖v‖₂` for all `n ≥ 1`. -/
theorem equicorrMatrix_sub_one_l2Norm_le {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ} (hρ0 : 0 < ρ)
    (v : Fin n → ℝ) :
    l2Norm ((equicorrMatrix n ρ - 1).mulVec v) ≤ (ρ * ((n : ℝ) - 1)) * l2Norm v := by
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hμ_nonneg : 0 ≤ ρ * ((n : ℝ) - 1) := by nlinarith
  obtain ⟨_, hv_sq, _, hsub_sq⟩ := equicorrMatrix_orth_l2NormSq hn ρ v
  have hsq : l2NormSq ((equicorrMatrix n ρ - 1).mulVec v) ≤
      (ρ * ((n : ℝ) - 1)) ^ 2 * l2NormSq v := by
    by_cases hn1 : n = 1
    · subst hn1
      have hvp0 : l2NormSq (fun i : Fin 1 => v i - (∑ j : Fin 1, v j) / ((1 : ℕ) : ℝ)) = 0 := by
        simp [l2NormSq]
      rw [hsub_sq, hvp0]
      simp only [Nat.cast_one, sub_self, zero_mul, mul_zero, zero_pow two_ne_zero, add_zero,
        le_refl]
    · have hn2 : 2 ≤ n := by omega
      have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      have hvp_nonneg : 0 ≤ l2NormSq (fun i : Fin n => v i - (∑ j : Fin n, v j) / (n : ℝ)) :=
        l2NormSq_nonneg _
      have hle_ρ : ρ ≤ ((n : ℝ) - 1) * ρ := by nlinarith
      have hcomp : ρ ^ 2 ≤ (((n : ℝ) - 1) * ρ) ^ 2 := by nlinarith
      rw [hsub_sq, hv_sq]
      nlinarith
  calc l2Norm ((equicorrMatrix n ρ - 1).mulVec v)
      = Real.sqrt (l2NormSq ((equicorrMatrix n ρ - 1).mulVec v)) := rfl
    _ ≤ Real.sqrt ((ρ * ((n : ℝ) - 1)) ^ 2 * l2NormSq v) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt ((ρ * ((n : ℝ) - 1)) ^ 2) * Real.sqrt (l2NormSq v) :=
        Real.sqrt_mul (sq_nonneg _) _
    _ = (ρ * ((n : ℝ) - 1)) * l2Norm v := by rw [Real.sqrt_sq hμ_nonneg, l2Norm]

/-- Proposition 3.1: operator-norm bound for `Σ_n - I_n` is attained at `1_n`. -/
theorem equicorrMatrix_sub_one_l2Norm_allOnes {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ} (hρ0 : 0 < ρ) :
    l2Norm ((equicorrMatrix n ρ - 1).mulVec (allOnes n)) =
      (ρ * ((n : ℝ) - 1)) * l2Norm (allOnes n) := by
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hμ_nonneg : 0 ≤ ρ * ((n : ℝ) - 1) := by nlinarith
  rw [equicorrMatrix_sub_one_mulVec_allOnes]
  have hsq : l2NormSq ((((n : ℝ) - 1) * ρ) • allOnes n) =
      (ρ * ((n : ℝ) - 1)) ^ 2 * l2NormSq (allOnes n) := by
    simp only [l2NormSq, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    ring
  rw [l2Norm, hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hμ_nonneg, l2Norm]

end GaussianFdrFnr
