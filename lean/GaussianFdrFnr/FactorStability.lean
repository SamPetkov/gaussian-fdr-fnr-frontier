import GaussianFdrFnr.FiniteSample
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Factor Adjustment, Quantitative Stability, and Calibration

This module formalizes the deterministic, algebraic, pathwise, and asymptotic stability results
from Sections 6, 7, and 9 of *The exact FDR--FNR frontier and a separable gap under one-factor
Gaussian dependence* (Hexagon `2611.00659v1`):
- **Lemma 6.1 (`lem:factor`)**: exact common displacement `Ŷᵢ = Yᵢ - Δ_n`,
  `Δ_n = a (Θ̄_n - π₁) + Z̄_n = Ȳ_n - a π₁`, factor-error identity, MSE/variance algebraic
  identities, and sub-Gaussian exponent scaling equivalence (`h_a = 1 + a² / 4`);
- **Lemma 6.2 (`lem:crossing`)**: pathwise crossing bounds for `D`, `D₀`, `D₁`, mixture density
  bound `f(y) ≤ (2π)^{-1/2}`, crossing-rate identity `d_n`, and `d_n → 0`;
- **Lemma 6.3 (`lem:ratio-deterministic`)**: deterministic ratio perturbation
  `|FDP' - FDP| ≤ 2 D / R` and `|FNP' - FNP| ≤ 2 D / S`;
- **Lemma 6.4 (`lem:ratio-stability`)**: pathwise event decomposition and `e_n^R(t), e_n^S(t) → 0`;
- **Propositions 7.3--7.4 (`prop:finite-fdr`, `prop:achievability`)**: global calibration coin
  identities, `γ_n (β + e_n^R) ≤ α`, `γ_n → 1`, and calibrated FNR convergence;
- **Theorem 7.7 (`thm:plugin`, Steps 1 & 3)** arctan metric distortion bound and plug-in ratio
  perturbation bound, plus the **Section 9** endpoint comparisons (`eq:reject-none-endpoint-comparison`,
  `eq:reject-all-endpoint-comparison`) and layer-cake approximation (`eq:layer-cake-array`).
-/

namespace GaussianFdrFnr

open Filter

/-! ### Exact common displacement and factor-adjustment identities (Lemma 6.1, `lem:factor`) -/

/-- Sample mean `v̄ = (1 / n) ∑ i, vᵢ`. -/
noncomputable def sampleMean {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, v i) / (n : ℝ)

/-- One-factor Gaussian observation `Xᵢ = μ Θᵢ + √ρ Z₀ + √(1 - ρ) Zᵢ` (eq. `eq:model`). -/
noncomputable def modelObs (p : ModelParams) {n : ℕ} (θ : Fin n → ℝ) (z0 : ℝ)
    (z : Fin n → ℝ) (i : Fin n) : ℝ :=
  p.mu * θ i + Real.sqrt p.rho * z0 + Real.sqrt (1 - p.rho) * z i

/-- Revealed-factor oracle residual `Yᵢ = (Xᵢ - √ρ Z₀) / √(1 - ρ)` (eq. `eq:Yoracle`). -/
noncomputable def oracleResidual (p : ModelParams) (x z0 : ℝ) : ℝ :=
  (x - Real.sqrt p.rho * z0) / Real.sqrt (1 - p.rho)

/-- Full-sample factor estimate `Ẑ₀ = (X̄_n - μ π₁) / √ρ` (eq. `eq:factor-estimator`). -/
noncomputable def factorEst (p : ModelParams) {n : ℕ} (X : Fin n → ℝ) : ℝ :=
  (sampleMean X - p.mu * p.pi1) / Real.sqrt p.rho

/-- Factor-adjusted observation `Ŷᵢ = (Xᵢ - √ρ Ẑ₀) / √(1 - ρ)` (eq. `eq:Yhat`). -/
noncomputable def adjustedResidual (p : ModelParams) {n : ℕ} (X : Fin n → ℝ) (i : Fin n) : ℝ :=
  (X i - Real.sqrt p.rho * factorEst p X) / Real.sqrt (1 - p.rho)

/-- Common scalar displacement `Δ_n = √(ρ / (1 - ρ)) (Ẑ₀ - Z₀)` (eq. `eq:Delta`). -/
noncomputable def commonDisp (p : ModelParams) {n : ℕ} (X : Fin n → ℝ) (z0 : ℝ) : ℝ :=
  Real.sqrt (p.rho / (1 - p.rho)) * (factorEst p X - z0)

/-- Sub-Gaussian variance proxy `h_a = 1 + a² / 4` (eq. `eq:ha`). -/
noncomputable def subgaussianScale (a : ℝ) : ℝ :=
  1 + a ^ 2 / 4

theorem subgaussianScale_pos (a : ℝ) : 0 < subgaussianScale a := by
  unfold subgaussianScale; positivity

/-- Eq. `eq:Ymixture`: `Yᵢ = a Θᵢ + Zᵢ`. -/
theorem oracleResidual_eq (p : ModelParams) {n : ℕ} (θ : Fin n → ℝ) (z0 : ℝ)
    (z : Fin n → ℝ) (i : Fin n) :
    oracleResidual p (modelObs p θ z0 z i) z0 = p.effSignal * θ i + z i := by
  unfold oracleResidual modelObs ModelParams.effSignal
  have hsq_ne : Real.sqrt (1 - p.rho) ≠ 0 := (Real.sqrt_pos.mpr p.one_sub_rho_pos).ne'
  field_simp [hsq_ne]
  ring

/-- Second equality in eq. `eq:Yhat`: `Ŷᵢ = (Xᵢ - X̄_n + μ π₁) / √(1 - ρ)`. -/
theorem adjustedResidual_eq_explicit (p : ModelParams) {n : ℕ} (X : Fin n → ℝ) (i : Fin n) :
    adjustedResidual p X i = (X i - sampleMean X + p.mu * p.pi1) / Real.sqrt (1 - p.rho) := by
  unfold adjustedResidual factorEst
  have hrho_ne : Real.sqrt p.rho ≠ 0 := (Real.sqrt_pos.mpr p.hrho_pos).ne'
  have h1m_ne : Real.sqrt (1 - p.rho) ≠ 0 := (Real.sqrt_pos.mpr p.one_sub_rho_pos).ne'
  field_simp [hrho_ne, h1m_ne]
  ring

/-- Eq. `eq:Zhat-error`: `Ẑ₀ - Z₀ = (μ (Θ̄_n - π₁) + √(1 - ρ) Z̄_n) / √ρ`. -/
theorem factorEst_error_eq (p : ModelParams) {n : ℕ} (hn : 1 ≤ n)
    (θ : Fin n → ℝ) (z0 : ℝ) (z : Fin n → ℝ) :
    factorEst p (modelObs p θ z0 z) - z0 =
      (p.mu * (sampleMean θ - p.pi1) + Real.sqrt (1 - p.rho) * sampleMean z) /
        Real.sqrt p.rho := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hmean : sampleMean (modelObs p θ z0 z) =
      p.mu * sampleMean θ + Real.sqrt p.rho * z0 + Real.sqrt (1 - p.rho) * sampleMean z := by
    unfold sampleMean modelObs
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_ne]
  unfold factorEst
  rw [hmean]
  have hrho_ne : Real.sqrt p.rho ≠ 0 := (Real.sqrt_pos.mpr p.hrho_pos).ne'
  field_simp [hrho_ne]
  ring

/-- **Lemma 6.1 (`lem:factor`, eq. `eq:common-shift`)**: `Ŷᵢ = Yᵢ - Δ_n` for every coordinate. -/
theorem adjustedResidual_eq_sub_disp (p : ModelParams) {n : ℕ} (X : Fin n → ℝ) (z0 : ℝ)
    (i : Fin n) :
    adjustedResidual p X i = oracleResidual p (X i) z0 - commonDisp p X z0 := by
  unfold adjustedResidual oracleResidual commonDisp
  rw [Real.sqrt_div p.hrho_pos.le]
  have h1m_ne : Real.sqrt (1 - p.rho) ≠ 0 := (Real.sqrt_pos.mpr p.one_sub_rho_pos).ne'
  field_simp [h1m_ne]
  ring

/-- **Lemma 6.1 (`lem:factor`, eq. `eq:Delta-formula`)**:
`Δ_n = a (Θ̄_n - π₁) + Z̄_n = Ȳ_n - a π₁`. -/
theorem commonDisp_eq_formula (p : ModelParams) {n : ℕ} (hn : 1 ≤ n)
    (θ : Fin n → ℝ) (z0 : ℝ) (z : Fin n → ℝ) :
    commonDisp p (modelObs p θ z0 z) z0 =
      p.effSignal * (sampleMean θ - p.pi1) + sampleMean z ∧
    commonDisp p (modelObs p θ z0 z) z0 =
      sampleMean (fun i => oracleResidual p (modelObs p θ z0 z i) z0) - p.effSignal * p.pi1 := by
  have h1 : commonDisp p (modelObs p θ z0 z) z0 =
      p.effSignal * (sampleMean θ - p.pi1) + sampleMean z := by
    unfold commonDisp
    rw [factorEst_error_eq p hn θ z0 z, Real.sqrt_div p.hrho_pos.le]
    unfold ModelParams.effSignal
    have hrho_ne : Real.sqrt p.rho ≠ 0 := (Real.sqrt_pos.mpr p.hrho_pos).ne'
    have h1m_ne : Real.sqrt (1 - p.rho) ≠ 0 := (Real.sqrt_pos.mpr p.one_sub_rho_pos).ne'
    field_simp [hrho_ne, h1m_ne]
  have h2 : sampleMean (fun i => oracleResidual p (modelObs p θ z0 z i) z0) =
      p.effSignal * sampleMean θ + sampleMean z := by
    simp_rw [oracleResidual_eq]
    unfold sampleMean
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  exact ⟨h1, by rw [h1, h2]; ring⟩

/-- **Lemma 6.1 (`lem:factor`, eqs. `eq:factor-mse`, `eq:Delta-var`, `eq:Zhat-tail`)**:
Exact algebraic variance and sub-Gaussian tail-exponent identities. -/
theorem factor_variance_and_exponent_identities (p : ModelParams) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    ((p.mu ^ 2 * (p.pi0 * p.pi1 / (n : ℝ)) + (1 - p.rho) * (1 / (n : ℝ))) / p.rho =
      (p.mu ^ 2 * p.pi0 * p.pi1 + 1 - p.rho) / ((n : ℝ) * p.rho)) ∧
    (p.effSignal ^ 2 * (p.pi0 * p.pi1 / (n : ℝ)) + 1 / (n : ℝ) =
      (1 + p.effSignal ^ 2 * p.pi0 * p.pi1) / (n : ℝ)) ∧
    ((n : ℝ) * (Real.sqrt (p.rho / (1 - p.rho)) * x) ^ 2 /
        (2 * subgaussianScale p.effSignal) =
      (n : ℝ) * p.rho * x ^ 2 / (2 * (1 - p.rho + p.mu ^ 2 / 4))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hrho_ne : p.rho ≠ 0 := p.hrho_pos.ne'
  have h1m_pos : 0 < 1 - p.rho := p.one_sub_rho_pos
  have h1m_ne : 1 - p.rho ≠ 0 := h1m_pos.ne'
  refine ⟨?_, ?_, ?_⟩
  · field_simp [hn_ne, hrho_ne]; ring
  · field_simp [hn_ne]; ring
  · rw [mul_pow, Real.sq_sqrt (div_nonneg p.hrho_pos.le h1m_pos.le)]
    unfold subgaussianScale
    rw [p.effSignal_sq]
    have hden1 : 1 + p.mu ^ 2 / (1 - p.rho) / 4 ≠ 0 := by
      have := p.hmu_pos; positivity
    have hden2 : 1 - p.rho + p.mu ^ 2 / 4 ≠ 0 := by
      have := p.hmu_pos; positivity
    field_simp [h1m_ne, hden1, hden2]

/-! ### Pathwise threshold-crossing bounds and rate convergence (Lemma 6.2, `lem:crossing`) -/

/-- Hamming distance `D = ∑ i, |δ'ᵢ - δᵢ|` between two Boolean decision vectors. -/
def hammingDist {n : ℕ} (δ₁ δ₂ : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => δ₁ i ≠ δ₂ i)).card

/-- Label-restricted crossing count `D_b = ∑ i, 1{Θᵢ = b} |δ'ᵢ - δᵢ|`. -/
def labeledHammingDist {n : ℕ} (θ δ₁ δ₂ : Fin n → Bool) (b : Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => θ i = b ∧ δ₁ i ≠ δ₂ i)).card

/-- Threshold decision rule `dᵢ = 1{Yᵢ ≥ t}`. -/
noncomputable def thresholdDec {n : ℕ} (Y : Fin n → ℝ) (t : ℝ) : Fin n → Bool :=
  fun i => decide (t ≤ Y i)

/-- **Lemma 6.2 (`lem:crossing`, eq. `eq:pathwise-D`)**: Pathwise crossing bound
`D / n ≤ (1 / n) ∑ i, 1{|Yᵢ - t| ≤ η} + 1{|Δ| > η}` (no independence assumed). -/
theorem pathwise_crossing_bound {n : ℕ} (hn : 1 ≤ n) (Y : Fin n → ℝ) (t Δ η : ℝ) :
    (hammingDist (thresholdDec (fun i => Y i - Δ) t) (thresholdDec Y t) : ℝ) / (n : ℝ) ≤
      (∑ i : Fin n, if |Y i - t| ≤ η then (1 : ℝ) else 0) / (n : ℝ) +
        (if η < |Δ| then (1 : ℝ) else 0) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  by_cases hΔ : η < |Δ|
  · simp only [hΔ, ↓reduceIte]
    have hD_le_n : (hammingDist (thresholdDec (fun i => Y i - Δ) t) (thresholdDec Y t) : ℝ) ≤
        (n : ℝ) := by
      unfold hammingDist
      have hcard : (Finset.univ.filter (fun i : Fin n =>
          thresholdDec (fun i => Y i - Δ) t i ≠ thresholdDec Y t i)).card ≤ n := by
        calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
          _ = n := by simp
      exact_mod_cast hcard
    have hD_le_one :
        (hammingDist (thresholdDec (fun i => Y i - Δ) t) (thresholdDec Y t) : ℝ) / (n : ℝ) ≤ 1 :=
      (div_le_one hn_pos).mpr hD_le_n
    have hsum_nonneg : 0 ≤ (∑ i : Fin n, if |Y i - t| ≤ η then (1 : ℝ) else 0) / (n : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num) hn_pos.le
    linarith
  · push Not at hΔ
    simp only [not_lt.mpr hΔ, ↓reduceIte, add_zero]
    refine div_le_div_of_nonneg_right ?_ hn_pos.le
    have hsub : (Finset.univ.filter (fun i : Fin n =>
          thresholdDec (fun i => Y i - Δ) t i ≠ thresholdDec Y t i)) ⊆
        (Finset.univ.filter (fun i : Fin n => |Y i - t| ≤ η)) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, thresholdDec] at hi ⊢
      have habsΔ := abs_le.mp hΔ
      by_cases h1 : t ≤ Y i
      · have h2 : ¬ (t ≤ Y i - Δ) := by
          intro h2
          apply hi
          simp [h1, h2]
        push Not at h2
        rw [abs_of_nonneg (sub_nonneg.mpr h1)]
        linarith
      · have h2 : t ≤ Y i - Δ := by
          by_contra h2
          apply hi
          simp [h1, h2]
        push Not at h1
        rw [abs_of_neg (sub_neg.mpr h1)]
        linarith
    have hcard_le : (hammingDist (thresholdDec (fun i => Y i - Δ) t) (thresholdDec Y t) : ℝ) ≤
        ((Finset.univ.filter (fun i : Fin n => |Y i - t| ≤ η)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    rw [Finset.card_filter] at hcard_le
    simpa only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using hcard_le

/-- **Lemma 6.2 (`lem:crossing`, label-restricted pathwise bound)** for `D₀` (`b = false`)
and `D₁` (`b = true`). -/
theorem pathwise_crossing_bound_labeled {n : ℕ} (hn : 1 ≤ n) (θ : Fin n → Bool) (b : Bool)
    (Y : Fin n → ℝ) (t Δ η : ℝ) :
    (labeledHammingDist θ (thresholdDec (fun i => Y i - Δ) t) (thresholdDec Y t) b : ℝ) /
        (n : ℝ) ≤
      (∑ i : Fin n, if θ i = b ∧ |Y i - t| ≤ η then (1 : ℝ) else 0) / (n : ℝ) +
        (if η < |Δ| then (1 : ℝ) else 0) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  by_cases hΔ : η < |Δ|
  · simp only [hΔ, ↓reduceIte]
    have hD_le_n :
        (labeledHammingDist θ (thresholdDec (fun i => Y i - Δ) t) (thresholdDec Y t) b : ℝ) ≤
          (n : ℝ) := by
      unfold labeledHammingDist
      have hcard : (Finset.univ.filter (fun i : Fin n =>
          θ i = b ∧ thresholdDec (fun i => Y i - Δ) t i ≠ thresholdDec Y t i)).card ≤ n := by
        calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
          _ = n := by simp
      exact_mod_cast hcard
    have hD_le_one :
        (labeledHammingDist θ (thresholdDec (fun i => Y i - Δ) t) (thresholdDec Y t) b : ℝ) /
          (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hD_le_n
    have hsum_nonneg :
        0 ≤ (∑ i : Fin n, if θ i = b ∧ |Y i - t| ≤ η then (1 : ℝ) else 0) / (n : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num) hn_pos.le
    linarith
  · push Not at hΔ
    simp only [not_lt.mpr hΔ, ↓reduceIte, add_zero]
    refine div_le_div_of_nonneg_right ?_ hn_pos.le
    have hsub : (Finset.univ.filter (fun i : Fin n =>
          θ i = b ∧ thresholdDec (fun i => Y i - Δ) t i ≠ thresholdDec Y t i)) ⊆
        (Finset.univ.filter (fun i : Fin n => θ i = b ∧ |Y i - t| ≤ η)) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, thresholdDec] at hi ⊢
      refine ⟨hi.1, ?_⟩
      have habsΔ := abs_le.mp hΔ
      by_cases h1 : t ≤ Y i
      · have h2 : ¬ (t ≤ Y i - Δ) := by intro h2; apply hi.2; simp [h1, h2]
        push Not at h2
        rw [abs_of_nonneg (sub_nonneg.mpr h1)]; linarith
      · have h2 : t ≤ Y i - Δ := by by_contra h2; apply hi.2; simp [h1, h2]
        push Not at h1
        rw [abs_of_neg (sub_neg.mpr h1)]; linarith
    have hcard_le :
        (labeledHammingDist θ (thresholdDec (fun i => Y i - Δ) t) (thresholdDec Y t) b : ℝ) ≤
          ((Finset.univ.filter (fun i : Fin n => θ i = b ∧ |Y i - t| ≤ η)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    rw [Finset.card_filter] at hcard_le
    simpa only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using hcard_le

/-- Mixture density upper bound `sup_y f(y) ≤ M = (2π)^{-1/2}` (Lemma 6.2 proof). -/
theorem mixture_density_le_peak (c : CurveParams) (y : ℝ) :
    c.pi0 * stdNormalPDF y + c.pi1 * stdNormalPDF (y - c.a) ≤ stdNormalPeak := by
  have h1 := stdNormalPDF_le_peak y
  have h2 := stdNormalPDF_le_peak (y - c.a)
  have hsum := c.pi0_add_pi1
  have hrhs : stdNormalPeak = c.pi0 * stdNormalPeak + c.pi1 * stdNormalPeak := by
    rw [← add_mul, hsum, one_mul]
  nlinarith [c.pi0_pos, c.hpi1_pos]

/-- Interval probability bound `∫_{t - η}^{t + η} φ(y) dy ≤ 2 M η` (Lemma 6.2 proof). -/
theorem interval_crossing_prob_le (t : ℝ) {η : ℝ} (hη : 0 ≤ η) :
    ∫ y in Set.Ioc (t - η) (t + η), stdNormalPDF y ≤ 2 * stdNormalPeak * η := by
  have h := setIntegral_Ioc_stdNormalPDF_le (show t - η ≤ t + η by linarith)
  linarith

/-- Deterministic radius `η_n = √(4 h_a log n / n)` (eq. `eq:eta-n`). -/
noncomputable def crossingEta (a : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (4 * subgaussianScale a * Real.log (n : ℝ) / (n : ℝ))

/-- Expected-crossing rate bound `d_n = 4 M √(h_a log n / n) + 2 / n²` (eq. `eq:dn`). -/
noncomputable def crossingBound (a : ℝ) (n : ℕ) : ℝ :=
  4 * stdNormalPeak * Real.sqrt (subgaussianScale a * Real.log (n : ℝ) / (n : ℝ)) +
    2 / ((n : ℝ) ^ 2)

/-- Exact match `2 M η_n + 2 exp(-n η_n² / (2 h_a)) = d_n` for `n ≥ 2` (eqs. `eq:eta-n`--`eq:dn`). -/
theorem crossingBound_eq (a : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    2 * stdNormalPeak * crossingEta a n +
      2 * Real.exp (-((n : ℝ) * (crossingEta a n) ^ 2) / (2 * subgaussianScale a)) =
    crossingBound a n := by
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.one_lt_two hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
  have hh_pos : 0 < subgaussianScale a := subgaussianScale_pos a
  have hrad : 0 ≤ 4 * subgaussianScale a * Real.log (n : ℝ) / (n : ℝ) := by positivity
  have heta1 : crossingEta a n =
      2 * Real.sqrt (subgaussianScale a * Real.log (n : ℝ) / (n : ℝ)) := by
    unfold crossingEta
    have hmul : 4 * subgaussianScale a * Real.log (n : ℝ) / (n : ℝ) =
        4 * (subgaussianScale a * Real.log (n : ℝ) / (n : ℝ)) := by ring
    rw [hmul, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    rw [h4]
  have heta_sq : (crossingEta a n) ^ 2 = 4 * subgaussianScale a * Real.log (n : ℝ) / (n : ℝ) :=
    Real.sq_sqrt hrad
  have hexp_arg : -((n : ℝ) * (crossingEta a n) ^ 2) / (2 * subgaussianScale a) =
      -(Real.log (n : ℝ) + Real.log (n : ℝ)) := by
    rw [heta_sq]
    field_simp [hn_pos.ne', hh_pos.ne']
    ring
  have hexp_val : Real.exp (-((n : ℝ) * (crossingEta a n) ^ 2) / (2 * subgaussianScale a)) =
      1 / ((n : ℝ) ^ 2) := by
    rw [hexp_arg, Real.exp_neg, Real.exp_add, Real.exp_log hn_pos, one_div, sq]
  rw [hexp_val, heta1]
  unfold crossingBound
  ring

/-- Elementary bound `log x / x ≤ 2 / √x` for `x ≥ 1`. -/
theorem log_div_self_le {x : ℝ} (hx : 1 ≤ x) :
    Real.log x / x ≤ 2 / Real.sqrt x := by
  have hx_pos : 0 < x := by linarith
  have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hlog_sq : Real.log x = Real.log (Real.sqrt x) + Real.log (Real.sqrt x) := by
    rw [← Real.log_mul hsq_pos.ne' hsq_pos.ne', Real.mul_self_sqrt hx_pos.le]
  have hle_exp : Real.log (Real.sqrt x) ≤ Real.sqrt x := by
    have h := Real.add_one_le_exp (Real.log (Real.sqrt x))
    rw [Real.exp_log hsq_pos] at h
    linarith
  have hlog_le : Real.log x ≤ 2 * Real.sqrt x := by linarith
  rw [div_le_div_iff₀ hx_pos hsq_pos]
  calc Real.log x * Real.sqrt x
      ≤ (2 * Real.sqrt x) * Real.sqrt x := mul_le_mul_of_nonneg_right hlog_le hsq_pos.le
    _ = 2 * (Real.sqrt x * Real.sqrt x) := by ring
    _ = 2 * x := by rw [Real.mul_self_sqrt hx_pos.le]

/-- `d_n → 0` as `n → ∞` (eq. `eq:dn`). -/
theorem crossingBound_tendsto_zero (a : ℝ) :
    Tendsto (crossingBound a) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hM : 0 < stdNormalPeak := stdNormalPeak_pos
  have hh : 0 < subgaussianScale a := subgaussianScale_pos a
  set c1 : ℝ := 4 * stdNormalPeak
  have hc1 : 0 < c1 := by positivity
  -- Choose N large enough that both terms are < ε / 2
  set R1 : ℝ := (2 * subgaussianScale a * (2 * c1 / ε) ^ 2) ^ 2 + 2
  set R2 : ℝ := 4 / ε + 2
  obtain ⟨N, hN⟩ := exists_nat_gt (max R1 R2)
  refine ⟨N, fun n hn => ?_⟩
  have hn_R : max R1 R2 < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hn)
  have hn_R1 : R1 < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn_R
  have hn_R2 : R2 < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hn_R
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by
    have : 2 ≤ R2 := by dsimp [R2]; linarith [div_pos (by norm_num : (0 : ℝ) < 4) hε]
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_ge1
  have hterm_nonneg : 0 ≤ crossingBound a n := by
    unfold crossingBound; positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hterm_nonneg]
  have h1 : c1 * Real.sqrt (subgaussianScale a * Real.log (n : ℝ) / (n : ℝ)) < ε / 2 := by
    have hsq_gt : 2 * subgaussianScale a * (2 * c1 / ε) ^ 2 < Real.sqrt (n : ℝ) := by
      have hpos_lhs : 0 ≤ 2 * subgaussianScale a * (2 * c1 / ε) ^ 2 := by positivity
      have hsq_lt : (2 * subgaussianScale a * (2 * c1 / ε) ^ 2) ^ 2 < (n : ℝ) := by
        dsimp [R1] at hn_R1; linarith
      calc 2 * subgaussianScale a * (2 * c1 / ε) ^ 2
          = Real.sqrt ((2 * subgaussianScale a * (2 * c1 / ε) ^ 2) ^ 2) :=
            (Real.sqrt_sq hpos_lhs).symm
        _ < Real.sqrt (n : ℝ) := Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
    have hrad_lt : subgaussianScale a * Real.log (n : ℝ) / (n : ℝ) < (ε / (2 * c1)) ^ 2 := by
      have hlog := log_div_self_le hn_ge1
      have h1' : subgaussianScale a * Real.log (n : ℝ) / (n : ℝ) ≤
          2 * subgaussianScale a / Real.sqrt (n : ℝ) :=
        calc subgaussianScale a * Real.log (n : ℝ) / (n : ℝ)
            = subgaussianScale a * (Real.log (n : ℝ) / (n : ℝ)) := by ring
          _ ≤ subgaussianScale a * (2 / Real.sqrt (n : ℝ)) :=
              mul_le_mul_of_nonneg_left hlog hh.le
          _ = 2 * subgaussianScale a / Real.sqrt (n : ℝ) := by ring
      have h2' : 2 * subgaussianScale a / Real.sqrt (n : ℝ) < (ε / (2 * c1)) ^ 2 := by
        rw [div_lt_iff₀ (Real.sqrt_pos.mpr hn_pos)]
        have hpos_eps : 0 < (ε / (2 * c1)) ^ 2 := by positivity
        have hmul := mul_lt_mul_of_pos_right hsq_gt hpos_eps
        have hcancel : 2 * subgaussianScale a * (2 * c1 / ε) ^ 2 * (ε / (2 * c1)) ^ 2 =
            2 * subgaussianScale a := by
          field_simp [hε.ne', hc1.ne']
        linarith
      linarith
    have hsqrt_lt : Real.sqrt (subgaussianScale a * Real.log (n : ℝ) / (n : ℝ)) < ε / (2 * c1) := by
      calc Real.sqrt (subgaussianScale a * Real.log (n : ℝ) / (n : ℝ))
          < Real.sqrt ((ε / (2 * c1)) ^ 2) := Real.sqrt_lt_sqrt (by positivity) hrad_lt
        _ = ε / (2 * c1) := Real.sqrt_sq (by positivity)
    have hmul := mul_lt_mul_of_pos_left hsqrt_lt hc1
    have hcancel : c1 * (ε / (2 * c1)) = ε / 2 := by field_simp [hc1.ne']
    linarith
  have h2 : 2 / ((n : ℝ) ^ 2) < ε / 2 := by
    have hn_gt : 4 / ε < (n : ℝ) := by dsimp [R2] at hn_R2; linarith
    have hn_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hdiv : 2 / ((n : ℝ) ^ 2) ≤ 2 / (n : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hn_pos]
      nlinarith
    have hlt2 : 2 / (n : ℝ) < ε / 2 := by
      rw [div_lt_iff₀ hn_pos]
      have hmul := (div_lt_iff₀ hε).mp hn_gt
      linarith
    linarith
  unfold crossingBound
  linarith

/-! ### Deterministic ratio perturbation and stability errors (Lemmas 6.3--6.4) -/

theorem rejCount_diff_le_hamming {n : ℕ} (δ₁ δ₂ : Fin n → Bool) :
    |(rejCount δ₁ : ℝ) - (rejCount δ₂ : ℝ)| ≤ (hammingDist δ₁ δ₂ : ℝ) := by
  have hle1 : rejCount δ₁ ≤ rejCount δ₂ + hammingDist δ₁ δ₂ := by
    unfold rejCount hammingDist
    have hsub : Finset.univ.filter (fun i : Fin n => δ₁ i = true) ⊆
        Finset.univ.filter (fun i : Fin n => δ₂ i = true) ∪
          Finset.univ.filter (fun i : Fin n => δ₁ i ≠ δ₂ i) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
      by_cases h2 : δ₂ i = true
      · exact Or.inl h2
      · exact Or.inr (by rw [hi]; exact Ne.symm h2)
    calc (Finset.univ.filter (fun i : Fin n => δ₁ i = true)).card
        ≤ (Finset.univ.filter (fun i : Fin n => δ₂ i = true) ∪
            Finset.univ.filter (fun i : Fin n => δ₁ i ≠ δ₂ i)).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.univ.filter (fun i : Fin n => δ₂ i = true)).card +
            (Finset.univ.filter (fun i : Fin n => δ₁ i ≠ δ₂ i)).card :=
          Finset.card_union_le _ _
  have hle2 : rejCount δ₂ ≤ rejCount δ₁ + hammingDist δ₁ δ₂ := by
    unfold rejCount hammingDist
    have hsub : Finset.univ.filter (fun i : Fin n => δ₂ i = true) ⊆
        Finset.univ.filter (fun i : Fin n => δ₁ i = true) ∪
          Finset.univ.filter (fun i : Fin n => δ₁ i ≠ δ₂ i) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
      by_cases h1 : δ₁ i = true
      · exact Or.inl h1
      · exact Or.inr (by rw [hi]; exact h1)
    calc (Finset.univ.filter (fun i : Fin n => δ₂ i = true)).card
        ≤ (Finset.univ.filter (fun i : Fin n => δ₁ i = true) ∪
            Finset.univ.filter (fun i : Fin n => δ₁ i ≠ δ₂ i)).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.univ.filter (fun i : Fin n => δ₁ i = true)).card +
            (Finset.univ.filter (fun i : Fin n => δ₁ i ≠ δ₂ i)).card :=
          Finset.card_union_le _ _
  have h1r : (rejCount δ₁ : ℝ) ≤ (rejCount δ₂ : ℝ) + (hammingDist δ₁ δ₂ : ℝ) := by
    exact_mod_cast hle1
  have h2r : (rejCount δ₂ : ℝ) ≤ (rejCount δ₁ : ℝ) + (hammingDist δ₁ δ₂ : ℝ) := by
    exact_mod_cast hle2
  rw [abs_le]
  constructor <;> linarith

theorem falseDisc_diff_le_hamming {n : ℕ} (θ δ₁ δ₂ : Fin n → Bool) :
    |(falseDisc θ δ₁ : ℝ) - (falseDisc θ δ₂ : ℝ)| ≤ (hammingDist δ₁ δ₂ : ℝ) := by
  have hle1 : falseDisc θ δ₁ ≤ falseDisc θ δ₂ + hammingDist δ₁ δ₂ := by
    unfold falseDisc hammingDist
    have hsub : Finset.univ.filter (fun i : Fin n => θ i = false ∧ δ₁ i = true) ⊆
        Finset.univ.filter (fun i : Fin n => θ i = false ∧ δ₂ i = true) ∪
          Finset.univ.filter (fun i : Fin n => δ₁ i ≠ δ₂ i) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
      by_cases h2 : δ₂ i = true
      · exact Or.inl ⟨hi.1, h2⟩
      · exact Or.inr (by rw [hi.2]; exact Ne.symm h2)
    calc (Finset.univ.filter (fun i : Fin n => θ i = false ∧ δ₁ i = true)).card
        ≤ (Finset.univ.filter (fun i : Fin n => θ i = false ∧ δ₂ i = true) ∪
            Finset.univ.filter (fun i : Fin n => δ₁ i ≠ δ₂ i)).card :=
          Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
  have hle2 : falseDisc θ δ₂ ≤ falseDisc θ δ₁ + hammingDist δ₁ δ₂ := by
    unfold falseDisc hammingDist
    have hsub : Finset.univ.filter (fun i : Fin n => θ i = false ∧ δ₂ i = true) ⊆
        Finset.univ.filter (fun i : Fin n => θ i = false ∧ δ₁ i = true) ∪
          Finset.univ.filter (fun i : Fin n => δ₁ i ≠ δ₂ i) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
      by_cases h1 : δ₁ i = true
      · exact Or.inl ⟨hi.1, h1⟩
      · exact Or.inr (by rw [hi.2]; exact h1)
    calc (Finset.univ.filter (fun i : Fin n => θ i = false ∧ δ₂ i = true)).card
        ≤ (Finset.univ.filter (fun i : Fin n => θ i = false ∧ δ₁ i = true) ∪
            Finset.univ.filter (fun i : Fin n => δ₁ i ≠ δ₂ i)).card :=
          Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
  have h1r : (falseDisc θ δ₁ : ℝ) ≤ (falseDisc θ δ₂ : ℝ) + (hammingDist δ₁ δ₂ : ℝ) := by
    exact_mod_cast hle1
  have h2r : (falseDisc θ δ₂ : ℝ) ≤ (falseDisc θ δ₁ : ℝ) + (hammingDist δ₁ δ₂ : ℝ) := by
    exact_mod_cast hle2
  rw [abs_le]
  constructor <;> linarith

/-- **Lemma 6.3 (`lem:ratio-deterministic`, FDP part, eq. `eq:ratio-perturbation`)**:
If `R(δ) > 0`, then `|FDP(θ, δ') - FDP(θ, δ)| ≤ 2 D(δ', δ) / R(δ)`. -/
theorem fdp_perturbation_le {n : ℕ} (θ δ δ' : Fin n → Bool) (hR : 0 < rejCount δ) :
    |fdp θ δ' - fdp θ δ| ≤ 2 * (hammingDist δ δ' : ℝ) / (rejCount δ : ℝ) := by
  have hR_pos : (0 : ℝ) < (rejCount δ : ℝ) := by exact_mod_cast hR
  by_cases hbig : (rejCount δ : ℝ) / 2 ≤ (hammingDist δ δ' : ℝ)
  · have h1 : |fdp θ δ' - fdp θ δ| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [fdp_nonneg θ δ, fdp_le_one θ δ, fdp_nonneg θ δ', fdp_le_one θ δ']
    have h2 : 1 ≤ 2 * (hammingDist δ δ' : ℝ) / (rejCount δ : ℝ) :=
      (one_le_div hR_pos).mpr (by linarith)
    linarith
  · push Not at hbig
    have hRdiff := rejCount_diff_le_hamming δ δ'
    have hVdiff := falseDisc_diff_le_hamming θ δ δ'
    have hR'_pos_real : (0 : ℝ) < (rejCount δ' : ℝ) := by
      linarith [(abs_le.mp hRdiff).2]
    have hR'_pos : 0 < rejCount δ' := by exact_mod_cast hR'_pos_real
    have hmax1 : max (rejCount δ) 1 = rejCount δ := max_eq_left hR
    have hmax2 : max (rejCount δ') 1 = rejCount δ' := max_eq_left hR'_pos
    unfold fdp
    rw [hmax1, hmax2]
    have hdecomp : (falseDisc θ δ' : ℝ) / (rejCount δ' : ℝ) -
        (falseDisc θ δ : ℝ) / (rejCount δ : ℝ) =
      ((falseDisc θ δ' : ℝ) - (falseDisc θ δ : ℝ)) / (rejCount δ : ℝ) +
        (falseDisc θ δ' : ℝ) / (rejCount δ' : ℝ) *
          (((rejCount δ : ℝ) - (rejCount δ' : ℝ)) / (rejCount δ : ℝ)) := by
      field_simp [hR_pos.ne', hR'_pos_real.ne']
      ring
    rw [hdecomp]
    have hV'_le : (falseDisc θ δ' : ℝ) / (rejCount δ' : ℝ) ≤ 1 := by
      rw [div_le_one hR'_pos_real]
      exact_mod_cast falseDisc_le_rejCount θ δ'
    have hV'_nonneg : 0 ≤ (falseDisc θ δ' : ℝ) / (rejCount δ' : ℝ) := by positivity
    calc |((falseDisc θ δ' : ℝ) - (falseDisc θ δ : ℝ)) / (rejCount δ : ℝ) +
            (falseDisc θ δ' : ℝ) / (rejCount δ' : ℝ) *
              (((rejCount δ : ℝ) - (rejCount δ' : ℝ)) / (rejCount δ : ℝ))|
        ≤ |((falseDisc θ δ' : ℝ) - (falseDisc θ δ : ℝ)) / (rejCount δ : ℝ)| +
            |(falseDisc θ δ' : ℝ) / (rejCount δ' : ℝ) *
              (((rejCount δ : ℝ) - (rejCount δ' : ℝ)) / (rejCount δ : ℝ))| := abs_add_le _ _
      _ = |(falseDisc θ δ' : ℝ) - (falseDisc θ δ : ℝ)| / (rejCount δ : ℝ) +
            ((falseDisc θ δ' : ℝ) / (rejCount δ' : ℝ)) *
              (|(rejCount δ : ℝ) - (rejCount δ' : ℝ)| / (rejCount δ : ℝ)) := by
          rw [abs_div, abs_mul, abs_div, abs_div, abs_of_pos hR_pos, abs_of_pos hR'_pos_real,
            abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (falseDisc θ δ'))]
      _ ≤ (hammingDist δ δ' : ℝ) / (rejCount δ : ℝ) +
            1 * ((hammingDist δ δ' : ℝ) / (rejCount δ : ℝ)) := by
          have ht1 : |(falseDisc θ δ' : ℝ) - (falseDisc θ δ : ℝ)| / (rejCount δ : ℝ) ≤
              (hammingDist δ δ' : ℝ) / (rejCount δ : ℝ) := by
            rw [abs_sub_comm]
            exact div_le_div_of_nonneg_right hVdiff hR_pos.le
          have ht2 : ((falseDisc θ δ' : ℝ) / (rejCount δ' : ℝ)) *
              (|(rejCount δ : ℝ) - (rejCount δ' : ℝ)| / (rejCount δ : ℝ)) ≤
              1 * ((hammingDist δ δ' : ℝ) / (rejCount δ : ℝ)) :=
            mul_le_mul hV'_le (div_le_div_of_nonneg_right hRdiff hR_pos.le)
              (by positivity) (by norm_num)
          linarith
      _ = 2 * (hammingDist δ δ' : ℝ) / (rejCount δ : ℝ) := by ring

/-- **Lemma 6.3 (`lem:ratio-deterministic`, FNP part)**:
If `S(δ) > 0`, then `|FNP(θ, δ') - FNP(θ, δ)| ≤ 2 D(δ', δ) / S(δ)`. -/
theorem fnp_perturbation_le {n : ℕ} (θ δ δ' : Fin n → Bool) (hS : 0 < accCount δ) :
    |fnp θ δ' - fnp θ δ| ≤ 2 * (hammingDist δ δ' : ℝ) / (accCount δ : ℝ) := by
  have hfnp1 : fnp θ δ = fdp (fun i => !θ i) (fun i => !δ i) := by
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
  have hfnp2 : fnp θ δ' = fdp (fun i => !θ i) (fun i => !δ' i) := by
    unfold fnp fdp falseNonDisc falseDisc
    rw [accCount_eq_card]
    unfold rejCount
    have h1 : (Finset.univ.filter (fun i : Fin n => θ i = true ∧ δ' i = false)).card =
        (Finset.univ.filter (fun i : Fin n => (!θ i) = false ∧ (!δ' i) = true)).card := by
      congr 1; ext i; cases θ i <;> cases δ' i <;> simp
    have h2 : (Finset.univ.filter (fun i : Fin n => δ' i = false)).card =
        (Finset.univ.filter (fun i : Fin n => (!δ' i) = true)).card := by
      congr 1; ext i; cases δ' i <;> simp
    rw [h1, h2]
  have hS_eq : accCount δ = rejCount (fun i => !δ i) := by
    rw [accCount_eq_card]
    unfold rejCount
    congr 1; ext i; cases δ i <;> simp
  have hH_eq : hammingDist δ δ' = hammingDist (fun i => !δ i) (fun i => !δ' i) := by
    unfold hammingDist
    congr 1; ext i; cases δ i <;> cases δ' i <;> simp
  rw [hfnp1, hfnp2, hS_eq, hH_eq]
  exact fdp_perturbation_le (fun i => !θ i) (fun i => !δ i) (fun i => !δ' i) (by omega)

/-- Pathwise event decomposition used in Lemma 6.4 (`lem:ratio-stability`):
`|FDP(θ, δ') - FDP(θ, δ)| ≤ 4 D / (n p) + 1{R < n p / 2}`. -/
theorem fdp_stability_pointwise {n : ℕ} (hn : 1 ≤ n) (θ δ δ' : Fin n → Bool)
    {p : ℝ} (hp : 0 < p) :
    |fdp θ δ' - fdp θ δ| ≤
      4 * (hammingDist δ δ' : ℝ) / ((n : ℝ) * p) +
        (if (rejCount δ : ℝ) < (n : ℝ) * p / 2 then (1 : ℝ) else 0) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  by_cases hlow : (rejCount δ : ℝ) < (n : ℝ) * p / 2
  · simp only [hlow, ↓reduceIte]
    have h1 : |fdp θ δ' - fdp θ δ| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [fdp_nonneg θ δ, fdp_le_one θ δ, fdp_nonneg θ δ', fdp_le_one θ δ']
    have h2 : 0 ≤ 4 * (hammingDist δ δ' : ℝ) / ((n : ℝ) * p) := by positivity
    linarith
  · push Not at hlow
    simp only [not_lt.mpr hlow, ↓reduceIte, add_zero]
    have hR_pos_real : (0 : ℝ) < (rejCount δ : ℝ) := by linarith [mul_pos hn_pos hp]
    have hR_pos : 0 < rejCount δ := by exact_mod_cast hR_pos_real
    have hpert := fdp_perturbation_le θ δ δ' hR_pos
    have hstep : 2 * (hammingDist δ δ' : ℝ) / (rejCount δ : ℝ) ≤
        4 * (hammingDist δ δ' : ℝ) / ((n : ℝ) * p) := by
      rw [div_le_div_iff₀ hR_pos_real (mul_pos hn_pos hp)]
      have hD_nonneg : (0 : ℝ) ≤ (hammingDist δ δ' : ℝ) := by positivity
      nlinarith
    linarith

/-- Stability error `e_n(p) = 4 d_n / p + exp(-n p / 8)` (Lemma 6.4, eqs. `eq:eRn-t`--`eq:eSn-t`). -/
noncomputable def stabilityError (a p : ℝ) (n : ℕ) : ℝ :=
  4 * crossingBound a n / p + Real.exp (-((n : ℝ) * p / 8))

/-- `e_n^R(t) → 0` and `e_n^S(t) → 0` as `n → ∞` (eq. `eq:e-to-zero`). -/
theorem stabilityError_tendsto_zero (a : ℝ) {p : ℝ} (hp : 0 < p) :
    Tendsto (stabilityError a p) atTop (nhds 0) := by
  have h1 : Tendsto (fun n : ℕ => 4 * crossingBound a n / p) atTop (nhds (4 * 0 / p)) :=
    ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (4 : ℝ)) atTop (nhds 4)).mul
      (crossingBound_tendsto_zero a)).div_const p
  have h2 : Tendsto (fun n : ℕ => Real.exp (-((n : ℝ) * p / 8))) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (8 / (p * ε) + 1)
    refine ⟨N, fun n hn => ?_⟩
    have hn_gt : 8 / (p * ε) + 1 < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hn)
    rw [Real.dist_eq, sub_zero, abs_of_pos (Real.exp_pos _), Real.exp_neg]
    have hden_gt : 1 / ε < (n : ℝ) * p / 8 := by
      have hmul := (div_lt_iff₀ (mul_pos hp hε)).mp (show 8 / (p * ε) < (n : ℝ) by linarith)
      rw [div_lt_div_iff₀ hε (by norm_num : (0 : ℝ) < 8)]
      linarith
    have hlin : (n : ℝ) * p / 8 < Real.exp ((n : ℝ) * p / 8) := by
      linarith [Real.add_one_le_exp ((n : ℝ) * p / 8)]
    have hinv_pos : 0 < 1 / ε := one_div_pos.mpr hε
    calc (Real.exp ((n : ℝ) * p / 8))⁻¹
        < (1 / ε)⁻¹ := inv_strictAnti₀ hinv_pos (lt_trans hden_gt hlin)
      _ = ε := by field_simp [hε.ne']
  have hsum := h1.add h2
  unfold stabilityError
  simpa using hsum

/-! ### Global calibration coin and asymptotic optimality (Propositions 7.3--7.4) -/

/-- Pathwise global-coin FDP identity `FDP(ξ δ) = ξ FDP(δ)` (Proposition 7.3 proof). -/
theorem fdp_global_coin {n : ℕ} (θ δ : Fin n → Bool) (ξ : Bool) :
    fdp θ (fun i => ξ && δ i) = if ξ then fdp θ δ else 0 := by
  cases ξ
  · simp [fdp_rejectNone]
  · simp

/-- Pathwise global-coin FNP identity `FNP(ξ δ) = ξ FNP(δ) + (1 - ξ) (1 / n) ∑ Θᵢ`
(Proposition 7.4 proof). -/
theorem fnp_global_coin {n : ℕ} (hn : 1 ≤ n) (θ δ : Fin n → Bool) (ξ : Bool) :
    fnp θ (fun i => ξ && δ i) = if ξ then fnp θ δ else (signalCount θ : ℝ) / (n : ℝ) := by
  cases ξ
  · simpa using fnp_rejectNone hn θ
  · simp

/-- Global calibration probability `γ = min {1, α / (β + e)}` (Definition 7.1, eq. `eq:gamma`). -/
noncomputable def calibProb (α β e : ℝ) : ℝ :=
  if β + e = 0 then 1 else min 1 (α / (β + e))

theorem calibProb_mem_Icc {α β e : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (he : 0 ≤ e) :
    calibProb α β e ∈ Set.Icc (0 : ℝ) 1 := by
  unfold calibProb
  split_ifs with h0
  · exact ⟨by norm_num, le_rfl⟩
  · have hpos : 0 < β + e := lt_of_le_of_ne (by linarith) (Ne.symm h0)
    exact ⟨le_min (by norm_num) (div_nonneg hα hpos.le), min_le_left _ _⟩

/-- **Proposition 7.3 (`prop:finite-fdr`, calibration inequality)**:
`γ (β + e) ≤ α` for all `α, β, e ≥ 0`. -/
theorem calibProb_mul_le {α β e : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (he : 0 ≤ e) :
    calibProb α β e * (β + e) ≤ α := by
  unfold calibProb
  split_ifs with h0
  · rw [h0, mul_zero]; exact hα
  · have hpos : 0 < β + e := lt_of_le_of_ne (by linarith) (Ne.symm h0)
    have hle : min 1 (α / (β + e)) ≤ α / (β + e) := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_right hle hpos.le
    have hcancel : α / (β + e) * (β + e) = α := div_mul_cancel₀ α hpos.ne'
    linarith

/-- **Proposition 7.4 (`prop:achievability`)**: If `0 < α`, `0 ≤ β ≤ α`, `e_n ≥ 0`, and
`e_n → 0`, then `γ_n → 1` and `γ_n (B + e_n^S) + (1 - γ_n) π₁ → B`. -/
theorem calibProb_tendsto_one {α β : ℝ} (hα : 0 < α) (hβ0 : 0 ≤ β) (hβα : β ≤ α)
    {eR : ℕ → ℝ} (heR_nonneg : ∀ n, 0 ≤ eR n) (heR_lim : Tendsto eR atTop (nhds 0)) :
    Tendsto (fun n => calibProb α β (eR n)) atTop (nhds 1) := by
  by_cases hlt : β < α
  · have hev : ∀ᶠ n in atTop, calibProb α β (eR n) = 1 := by
      have hsmall := (Metric.tendsto_atTop.mp heR_lim) (α - β) (sub_pos.mpr hlt)
      obtain ⟨N, hN⟩ := hsmall
      refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
      have hd := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (heR_nonneg n)] at hd
      unfold calibProb
      split_ifs with h0
      · rfl
      · have hpos : 0 < β + eR n := lt_of_le_of_ne (by linarith [heR_nonneg n]) (Ne.symm h0)
        exact min_eq_left ((one_le_div hpos).mpr (by linarith))
    exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
  · have hβeq : β = α := le_antisymm hβα (not_lt.mp hlt)
    subst β
    have heq : ∀ n : ℕ, calibProb α α (eR n) = α / (α + eR n) := by
      intro n
      unfold calibProb
      have hpos : 0 < α + eR n := by linarith [heR_nonneg n]
      rw [if_neg hpos.ne']
      exact min_eq_right ((div_le_one hpos).mpr (by linarith [heR_nonneg n]))
    simp_rw [heq]
    have hden : Tendsto (fun n : ℕ => α + eR n) atTop (nhds (α + 0)) :=
      tendsto_const_nhds.add heR_lim
    rw [add_zero] at hden
    have hdiv : Tendsto (fun n : ℕ => α / (α + eR n)) atTop (nhds (α / α)) :=
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => α) atTop (nhds α)).div hden hα.ne'
    simpa [div_self hα.ne'] using hdiv

theorem calibrated_fnr_bound_tendsto {α β B pi1 : ℝ} (hα : 0 < α) (hβ0 : 0 ≤ β) (hβα : β ≤ α)
    {eR eS : ℕ → ℝ} (heR_nonneg : ∀ n, 0 ≤ eR n)
    (heR_lim : Tendsto eR atTop (nhds 0)) (heS_lim : Tendsto eS atTop (nhds 0)) :
    Tendsto (fun n => calibProb α β (eR n) * (B + eS n) +
        (1 - calibProb α β (eR n)) * pi1) atTop (nhds B) := by
  have hγ := calibProb_tendsto_one hα hβ0 hβα heR_nonneg heR_lim
  have h1 : Tendsto (fun n => calibProb α β (eR n) * (B + eS n)) atTop (nhds (1 * (B + 0))) :=
    hγ.mul (tendsto_const_nhds.add heS_lim)
  have h2 : Tendsto (fun n => (1 - calibProb α β (eR n)) * pi1) atTop (nhds ((1 - 1) * pi1)) :=
    (tendsto_const_nhds.sub hγ).mul tendsto_const_nhds
  have hsum := h1.add h2
  have hval : 1 * (B + 0) + (1 - 1) * pi1 = B := by ring
  rw [hval] at hsum
  exact hsum

/-! ### Plug-in metric/ratio inequalities (Theorem 7.7) and Section 9 deterministic lemmas -/

/-- **Theorem 7.7 (`thm:plugin`, Step 1)**: Arctan metric distortion bound
`|arctan(κ t + m) - arctan(t)| ≤ |m| + |κ - 1|` for `κ ∈ [1/2, 2]`. -/
theorem arctan_affine_dist_le {κ : ℝ} (hκ1 : (1 / 2 : ℝ) ≤ κ) (hκ2 : κ ≤ 2) (m t : ℝ) :
    |Real.arctan (κ * t + m) - Real.arctan t| ≤ |m| + |κ - 1| := by
  have hderiv : ∀ s : ℝ, HasDerivAt Real.arctan (1 + s ^ 2)⁻¹ s := fun s => by
    simpa [one_div] using Real.hasDerivAt_arctan s
  have hcont : Continuous (fun s : ℝ => (1 + s ^ 2)⁻¹) :=
    (continuous_const.add (continuous_pow 2)).inv₀
      (fun s => ne_of_gt (by positivity : (0 : ℝ) < 1 + s ^ 2))
  have harctan_sub_nonneg : ∀ a b : ℝ, a ≤ b → 0 ≤ Real.arctan b - Real.arctan a := by
    intro a b hab
    have hftc : Real.arctan b - Real.arctan a = ∫ s in a..b, (1 + s ^ 2)⁻¹ :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => hderiv s) (hcont.intervalIntegrable _ _)).symm
    rw [hftc]
    have h0 : (0 : ℝ) = ∫ _s in a..b, (0 : ℝ) := by simp
    rw [h0]
    exact intervalIntegral.integral_mono_on hab
      (continuous_const.intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _) (fun s _ => by positivity)
  have hlip : ∀ a b : ℝ, |Real.arctan b - Real.arctan a| ≤ |b - a| := by
    intro a b
    have hftc : Real.arctan b - Real.arctan a = ∫ s in a..b, (1 + s ^ 2)⁻¹ :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => hderiv s) (hcont.intervalIntegrable _ _)).symm
    rcases le_total a b with hab | hba
    · rw [abs_of_nonneg (harctan_sub_nonneg a b hab),
        abs_of_nonneg (sub_nonneg.mpr hab), hftc]
      have hconst : b - a = ∫ _s in a..b, (1 : ℝ) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [hconst]
      refine intervalIntegral.integral_mono_on hab
        (hcont.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) fun s _ => ?_
      exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg s])
    · rw [abs_sub_comm (Real.arctan b), abs_sub_comm b,
        abs_of_nonneg (harctan_sub_nonneg b a hba),
        abs_of_nonneg (sub_nonneg.mpr hba)]
      have hftc2 : Real.arctan a - Real.arctan b = ∫ s in b..a, (1 + s ^ 2)⁻¹ :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ => hderiv s) (hcont.intervalIntegrable _ _)).symm
      rw [hftc2]
      have hconst : a - b = ∫ _s in b..a, (1 : ℝ) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [hconst]
      refine intervalIntegral.integral_mono_on hba
        (hcont.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) fun s _ => ?_
      exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg s])
  have hpart1 : |Real.arctan (κ * t + m) - Real.arctan (κ * t)| ≤ |m| := by
    have h := hlip (κ * t) (κ * t + m)
    simpa using h
  have hpart2 : |Real.arctan (κ * t) - Real.arctan t| ≤ |κ - 1| := by
    have hmax_fac : |t| / (1 + t ^ 2 / 4) ≤ 1 := by
      have hden : 0 < 1 + t ^ 2 / 4 := by positivity
      rw [div_le_one hden]
      nlinarith [sq_nonneg (|t| - 2), sq_abs t]
    have hbound_int : ∀ a b : ℝ, a ≤ b →
        (∀ s ∈ Set.Icc a b, t ^ 2 / 4 ≤ s ^ 2) →
        Real.arctan b - Real.arctan a ≤ (b - a) / (1 + t ^ 2 / 4) := by
      intro a b hab hs
      have hftc : Real.arctan b - Real.arctan a = ∫ s in a..b, (1 + s ^ 2)⁻¹ :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ => hderiv s) (hcont.intervalIntegrable _ _)).symm
      rw [hftc]
      have hconst : (b - a) / (1 + t ^ 2 / 4) = ∫ _s in a..b, (1 + t ^ 2 / 4)⁻¹ := by
        rw [intervalIntegral.integral_const, smul_eq_mul, div_eq_mul_inv]
      rw [hconst]
      refine intervalIntegral.integral_mono_on hab
        (hcont.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) fun s hsmem => ?_
      exact inv_anti₀ (by positivity) (by linarith [hs s hsmem])
    have hstep : |Real.arctan (κ * t) - Real.arctan t| ≤ |κ * t - t| / (1 + t ^ 2 / 4) := by
      rcases le_total t (κ * t) with hle | hge
      · rw [abs_of_nonneg (harctan_sub_nonneg t (κ * t) hle),
          abs_of_nonneg (sub_nonneg.mpr hle)]
        refine hbound_int t (κ * t) hle fun s hs => ?_
        rcases le_or_gt 0 t with ht0 | ht0
        · have hs_ge : t / 2 ≤ s := by linarith [hs.1]
          nlinarith
        · have hs_le : s ≤ t / 2 := by nlinarith [hs.2]
          nlinarith
      · rw [abs_sub_comm (Real.arctan (κ * t)), abs_sub_comm (κ * t),
          abs_of_nonneg (harctan_sub_nonneg (κ * t) t hge),
          abs_of_nonneg (sub_nonneg.mpr hge)]
        refine hbound_int (κ * t) t hge fun s hs => ?_
        rcases le_or_gt 0 t with ht0 | ht0
        · have hs_ge : t / 2 ≤ s := by nlinarith [hs.1]
          nlinarith
        · have hs_le : s ≤ t / 2 := by linarith [hs.2]
          nlinarith
    have hprod : |κ * t - t| / (1 + t ^ 2 / 4) = |κ - 1| * (|t| / (1 + t ^ 2 / 4)) := by
      have heq : κ * t - t = (κ - 1) * t := by ring
      rw [heq, abs_mul, mul_div_assoc]
    calc |Real.arctan (κ * t) - Real.arctan t|
        ≤ |κ * t - t| / (1 + t ^ 2 / 4) := hstep
      _ = |κ - 1| * (|t| / (1 + t ^ 2 / 4)) := hprod
      _ ≤ |κ - 1| * 1 := mul_le_mul_of_nonneg_left hmax_fac (abs_nonneg _)
      _ = |κ - 1| := mul_one _
  calc |Real.arctan (κ * t + m) - Real.arctan t|
      = |(Real.arctan (κ * t + m) - Real.arctan (κ * t)) +
          (Real.arctan (κ * t) - Real.arctan t)| := by ring_nf
    _ ≤ |Real.arctan (κ * t + m) - Real.arctan (κ * t)| +
          |Real.arctan (κ * t) - Real.arctan t| := abs_add_le _ _
    _ ≤ |m| + |κ - 1| := by linarith

/-- **Theorem 7.7 (`thm:plugin`, Step 3)**: Deterministic plug-in ratio bound
`|V / R - a_num / p_den| ≤ 2 ζ / c` when `R / n ≥ c > 0`. -/
theorem plugin_ratio_error_le {v_frac r_frac a_num p_den c ζ : ℝ}
    (hc : 0 < c) (hr_ge : c ≤ r_frac) (ha_nonneg : 0 ≤ a_num) (ha_le : a_num ≤ p_den)
    (hp_pos : 0 < p_den) (hv : |v_frac - a_num| ≤ ζ) (hr : |r_frac - p_den| ≤ ζ) :
    |v_frac / r_frac - a_num / p_den| ≤ 2 * ζ / c := by
  have hr_pos : 0 < r_frac := lt_of_lt_of_le hc hr_ge
  have hdecomp : v_frac / r_frac - a_num / p_den =
      (v_frac - a_num) / r_frac + (a_num / p_den) * ((p_den - r_frac) / r_frac) := by
    field_simp [hr_pos.ne', hp_pos.ne']
    ring
  rw [hdecomp]
  have hfrac_le : a_num / p_den ≤ 1 := (div_le_one hp_pos).mpr ha_le
  have hfrac_nonneg : 0 ≤ a_num / p_den := div_nonneg ha_nonneg hp_pos.le
  have hζ_nonneg : 0 ≤ ζ := le_trans (abs_nonneg _) hv
  calc |(v_frac - a_num) / r_frac + (a_num / p_den) * ((p_den - r_frac) / r_frac)|
      ≤ |(v_frac - a_num) / r_frac| + |(a_num / p_den) * ((p_den - r_frac) / r_frac)| :=
        abs_add_le _ _
    _ = |v_frac - a_num| / r_frac + (a_num / p_den) * (|r_frac - p_den| / r_frac) := by
        rw [abs_div, abs_mul, abs_div, abs_div, abs_of_pos hr_pos, abs_of_pos hp_pos,
          abs_of_nonneg ha_nonneg, abs_sub_comm p_den]
    _ ≤ ζ / c + 1 * (ζ / c) := by
        have h1 : |v_frac - a_num| / r_frac ≤ ζ / c := by
          rw [div_le_div_iff₀ hr_pos hc]
          nlinarith
        have h2 : (a_num / p_den) * (|r_frac - p_den| / r_frac) ≤ 1 * (ζ / c) := by
          have h2' : |r_frac - p_den| / r_frac ≤ ζ / c := by
            rw [div_le_div_iff₀ hr_pos hc]
            nlinarith
          exact mul_le_mul hfrac_le h2' (by positivity) (by norm_num)
        linarith
    _ = 2 * ζ / c := by ring

/-- **Section 9 (`eq:reject-none-endpoint-comparison`)**: Direct comparison with reject-none:
`|FNP(θ, δ) - (1 / n) ∑ Θᵢ| ≤ 2 R / n ≤ 4 R / n` for every `n ≥ 1`. -/
theorem reject_none_fnp_comparison {n : ℕ} (hn : 1 ≤ n) (θ δ : Fin n → Bool) :
    |fnp θ δ - (signalCount θ : ℝ) / (n : ℝ)| ≤ 4 * (rejCount δ : ℝ) / (n : ℝ) := by
  have hpert := fnp_perturbation_le θ (fun _ => false) δ (by
    unfold accCount rejCount; simp; omega)
  have hH_eq : hammingDist (fun _ => false) δ = rejCount δ := by
    unfold hammingDist rejCount
    congr 1; ext i; cases δ i <;> simp
  have hS_none : accCount (fun _ : Fin n => false) = n := by
    unfold accCount rejCount; simp
  rw [fnp_rejectNone hn, hH_eq, hS_none] at hpert
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hR_nonneg : (0 : ℝ) ≤ (rejCount δ : ℝ) := by positivity
  calc |fnp θ δ - (signalCount θ : ℝ) / (n : ℝ)|
      ≤ 2 * (rejCount δ : ℝ) / (n : ℝ) := hpert
    _ ≤ 4 * (rejCount δ : ℝ) / (n : ℝ) := by
        rw [div_le_div_iff₀ hn_pos hn_pos]; nlinarith

/-- **Section 9 (`eq:reject-all-endpoint-comparison`)**: Direct comparison with reject-all:
`|FDP(θ, δ) - (1 / n) ∑ (1 - Θᵢ)| ≤ 2 (n - R) / n ≤ 4 (n - R) / n` for every `n ≥ 1`. -/
theorem reject_all_fdp_comparison {n : ℕ} (hn : 1 ≤ n) (θ δ : Fin n → Bool) :
    |fdp θ δ - (nullCount θ : ℝ) / (n : ℝ)| ≤ 4 * (accCount δ : ℝ) / (n : ℝ) := by
  have hpert := fdp_perturbation_le θ (fun _ => true) δ (by
    unfold rejCount; simp; omega)
  have hH_eq : hammingDist (fun _ => true) δ = accCount δ := by
    rw [accCount_eq_card]
    unfold hammingDist
    congr 1; ext i; cases δ i <;> simp
  have hR_all : rejCount (fun _ : Fin n => true) = n := by
    unfold rejCount; simp
  rw [fdp_rejectAll hn, hH_eq, hR_all] at hpert
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hS_nonneg : (0 : ℝ) ≤ (accCount δ : ℝ) := by positivity
  calc |fdp θ δ - (nullCount θ : ℝ) / (n : ℝ)|
      ≤ 2 * (accCount δ : ℝ) / (n : ℝ) := hpert
    _ ≤ 4 * (accCount δ : ℝ) / (n : ℝ) := by
        rw [div_le_div_iff₀ hn_pos hn_pos]; nlinarith

/-- **Section 9 (`eq:layer-cake-array`)**: Deterministic layer-cake approximation
`|(1 / n) ∑_{i=1}^n 1{x ≥ (i - 1/2) / n} - x| ≤ 1 / (2 n)` for all `x ∈ [0, 1]` and `n ≥ 1`. -/
theorem layer_cake_approx {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |(∑ i : Fin n, if ((i.val : ℝ) + 1 / 2) / (n : ℝ) ≤ x then (1 : ℝ) else 0) / (n : ℝ) - x| ≤
      1 / (2 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  let F : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => ((i.val : ℝ) + 1 / 2) / (n : ℝ) ≤ x)
  set k : ℕ := F.card
  have hsum_eq : (∑ i : Fin n, if ((i.val : ℝ) + 1 / 2) / (n : ℝ) ≤ x then (1 : ℝ) else 0) =
      (k : ℝ) := by
    have h := Finset.card_filter (s := (Finset.univ : Finset (Fin n)))
      (p := fun i : Fin n => ((i.val : ℝ) + 1 / 2) / (n : ℝ) ≤ x)
    have hcast : (k : ℝ) = ∑ i : Fin n, if ((i.val : ℝ) + 1 / 2) / (n : ℝ) ≤ x then (1 : ℝ) else 0 := by
      dsimp [k, F]
      rw [h]
      simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    exact hcast.symm
  rw [hsum_eq]
  have hF_eq : F = prefixFinset n k := by
    have hk_le : k ≤ n := by
      dsimp [k, F]
      calc (Finset.univ.filter _).card ≤ (Finset.univ : Finset (Fin n)).card :=
            Finset.card_filter_le _ _
        _ = n := by simp
    have hsub : F ⊆ prefixFinset n k := by
      intro i hi
      simp only [prefixFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hge
      push Not at hge
      have hpref_sub : prefixFinset n (i.val + 1) ⊆ F := by
        intro j hj
        simp only [prefixFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        have hj_le_i : (j.val : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast (show j.val ≤ i.val by omega)
        have hstep : ((j.val : ℝ) + 1 / 2) / (n : ℝ) ≤ ((i.val : ℝ) + 1 / 2) / (n : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hn_pos.le
        exact le_trans hstep hi
      have hcard_ge := Finset.card_le_card hpref_sub
      rw [card_prefixFinset (Nat.succ_le_of_lt i.isLt)] at hcard_ge
      change i.val + 1 ≤ k at hcard_ge
      omega
    exact Finset.eq_of_subset_of_card_le hsub (by rw [card_prefixFinset hk_le])
  have hlow : (k : ℝ) - 1 / 2 ≤ (n : ℝ) * x := by
    by_cases hk0 : k = 0
    · rw [hk0]; simp; nlinarith
    · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
      have hk_le : k ≤ n := by
        dsimp [k, F]
        calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
          _ = n := by simp
      let idx : Fin n := ⟨k - 1, by omega⟩
      have hmem : idx ∈ F := by
        rw [hF_eq]
        simp only [prefixFinset, Finset.mem_filter, Finset.mem_univ, true_and, idx]
        omega
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, idx] at hmem
      have hmul := (div_le_iff₀ hn_pos).mp hmem
      have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub hk_pos, Nat.cast_one]
      rw [hcast] at hmul
      linarith
  have hhigh : (n : ℝ) * x ≤ (k : ℝ) + 1 / 2 := by
    by_cases hkn : k = n
    · rw [hkn]; nlinarith
    · have hk_le : k ≤ n := by
        dsimp [k, F]
        calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
          _ = n := by simp
      let idx : Fin n := ⟨k, by omega⟩
      have hnotmem : idx ∉ F := by
        rw [hF_eq]
        simp only [prefixFinset, Finset.mem_filter, Finset.mem_univ, true_and, idx]
        omega
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, not_le, idx] at hnotmem
      have hmul := (lt_div_iff₀ hn_pos).mp hnotmem
      linarith
  have heq_diff : (k : ℝ) / (n : ℝ) - x = ((k : ℝ) - (n : ℝ) * x) / (n : ℝ) := by
    field_simp [hn_pos.ne']
  rw [heq_diff, abs_div, abs_of_pos hn_pos, div_le_div_iff₀ hn_pos (by positivity)]
  have habs : |(k : ℝ) - (n : ℝ) * x| ≤ 1 / 2 := by
    rw [abs_le]; constructor <;> linarith
  nlinarith

end GaussianFdrFnr
