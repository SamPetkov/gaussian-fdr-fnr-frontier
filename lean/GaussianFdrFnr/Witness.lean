import GaussianFdrFnr.SeparableGap
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Certified Gaussian Gap Witness (Corollary 9.6 and Case (b) Certification)

This module formalizes Corollary 9.6 (`cor:certified-separable-witness`) and the Case (b)
strict-gap witness paragraph following Theorem 9.8 of *The exact FDR--FNR frontier and a
separable gap under one-factor Gaussian dependence* (Hexagon `2611.00659v1`), proving every
analytic and rational inequality from first principles (including Mills' inequality and the
bounds `e > 19 / 7` and `π > 49 / 16`):
- parameters `(π₁, μ, ρ, κ) = (1/4, 2, 1/2, 2/5)` give effective signal `a = 2√2` (`a² = 8`);
- at midpoint threshold `t = √2` with `η = Φ̄(√2)`:
  `q_{2√2}(√2) = 3 η / (1 + 2 η)` and `r_{2√2}(√2) = η / (3 - 2 η)`;
- `η < e⁻¹ / (2√π) < 1 / 9`, hence `q_{2√2}(√2) < 3 / 11 < 1 / 3` and `r_{2√2}(√2) < 1 / 25`;
- `H_{2/5} < 41 / 275 < 13 / 75 < 1 / 4 = min {π₁, (2/5) π₀}`, with endpoint margin
  `> 111 / 1100 > 23 / 300`;
- every minimizer `t_*` of `H_{2/5}` is finite, `α_* = q_{2√2}(t_*) ∈ (0, 3/4)`, and every
  measurable response `d ∈ D` satisfies `R(d) + (2/5) Q(d) > H_{2/5}`;
- the same parameters satisfy `r_{2√2}(√2) + (1/3) q_{2√2}(√2) < 1/4 = π₁`, placing them in
  Case (b) of Theorem 9.8: `B_{2√2}(α) < ℓ(α)` and strict convex-hull separable domination
  hold at every interior level `α ∈ (0, 3/4)`.
-/

namespace GaussianFdrFnr

/-- Witness model parameters `(π₁, μ, ρ) = (1/4, 2, 1/2)` (eq. `eq:certified-witness-parameters`). -/
noncomputable def witnessParams : ModelParams where
  pi1 := 1 / 4
  mu := 2
  rho := 1 / 2
  hpi1_pos := by norm_num
  hpi1_lt_one := by norm_num
  hmu_pos := by norm_num
  hrho_pos := by norm_num
  hrho_lt_one := by norm_num

/-- Witness scalarization weight `κ = 2 / 5` (eq. `eq:certified-witness-parameters`). -/
noncomputable def witnessKappa : ℝ := 2 / 5

theorem witnessParams_pi0 : witnessParams.pi0 = 3 / 4 := by
  unfold ModelParams.pi0 witnessParams; norm_num

theorem witness_effSignal : witnessParams.effSignal = 2 * Real.sqrt 2 := by
  unfold ModelParams.effSignal witnessParams
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hhalf]
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqh_pos : 0 < Real.sqrt (1 / 2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hprod : Real.sqrt (1 / 2 : ℝ) * Real.sqrt 2 = 1 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  field_simp [hsqh_pos.ne']
  linarith

theorem witness_effSignal_sq : witnessParams.effSignal ^ 2 = 8 := by
  rw [witness_effSignal]
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  nlinarith

/-- Eq. `eq:witness-qr`: exact midpoint FDR and FNR formulas at `t = √2` (`η = Φ̄(√2)`). -/
theorem witness_midpoint_qr :
    let η := stdNormalTail (Real.sqrt 2)
    oracleFdr witnessParams.toCurve (Real.sqrt 2) = 3 * η / (1 + 2 * η) ∧
    oracleFnr witnessParams.toCurve (Real.sqrt 2) = η / (3 - 2 * η) := by
  intro η
  have hsub : Real.sqrt 2 - witnessParams.toCurve.a = -Real.sqrt 2 := by
    simp only [ModelParams.toCurve_a, witness_effSignal]
    ring
  have htail_neg : stdNormalTail (-Real.sqrt 2) = 1 - η := by
    rw [← stdNormalCDF_eq_stdNormalTail_neg, stdNormalCDF_eq_one_sub_tail]
  have hcdf_neg : stdNormalCDF (-Real.sqrt 2) = η := by
    rw [stdNormalCDF_eq_stdNormalTail_neg, neg_neg]
  have hcdf_pos : stdNormalCDF (Real.sqrt 2) = 1 - η := stdNormalCDF_eq_one_sub_tail (Real.sqrt 2)
  have hpi0 : witnessParams.toCurve.pi0 = 3 / 4 := witnessParams_pi0
  have hpi1 : witnessParams.toCurve.pi1 = 1 / 4 := rfl
  have hη_pos : 0 < η := stdNormalTail_pos (Real.sqrt 2)
  have hη_lt1 : η < 1 := stdNormalTail_lt_one (Real.sqrt 2)
  constructor
  · unfold oracleFdr rejProb
    rw [hsub, htail_neg, hpi0, hpi1]
    change (3 / 4 : ℝ) * η / ((3 / 4 : ℝ) * η + 1 / 4 * (1 - η)) = 3 * η / (1 + 2 * η)
    have hden1 : (3 / 4 : ℝ) * η + 1 / 4 * (1 - η) ≠ 0 := by linarith
    have hden2 : 1 + 2 * η ≠ 0 := by linarith
    rw [div_eq_div_iff hden1 hden2]
    ring
  · unfold oracleFnr accProb
    rw [hsub, hcdf_neg, hcdf_pos, hpi0, hpi1]
    have hden1 : (3 / 4 : ℝ) * (1 - η) + 1 / 4 * η ≠ 0 := by linarith
    have hden2 : 3 - 2 * η ≠ 0 := by linarith
    rw [div_eq_div_iff hden1 hden2]
    ring

theorem exp_one_gt_19_div_7 : (19 : ℝ) / 7 < Real.exp 1 := by
  have h := Real.exp_one_gt_d9
  linarith

theorem pi_gt_49_div_16 : (49 : ℝ) / 16 < Real.pi := by
  have h := Real.pi_gt_d2
  linarith

/-- Certified Mills upper bound `η = Φ̄(√2) < e⁻¹ / (2√π) < 1 / 9`. -/
theorem witness_tail_lt_one_ninth : stdNormalTail (Real.sqrt 2) < 1 / 9 := by
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hmills := mills_inequality hsq2_pos
  have heval : stdNormalPDF (Real.sqrt 2) / Real.sqrt 2 =
      (Real.exp 1)⁻¹ / (2 * Real.sqrt Real.pi) := by
    unfold stdNormalPDF
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hexp : Real.exp (-(2 : ℝ) / 2) = (Real.exp 1)⁻¹ := by
      have : -(2 : ℝ) / 2 = -1 := by norm_num
      rw [this, Real.exp_neg]
    rw [hexp]
    have hmul : Real.sqrt (2 * Real.pi) * Real.sqrt 2 = 2 * Real.sqrt Real.pi := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      calc Real.sqrt 2 * Real.sqrt Real.pi * Real.sqrt 2
          = (Real.sqrt 2 * Real.sqrt 2) * Real.sqrt Real.pi := by ring
        _ = 2 * Real.sqrt Real.pi := by rw [Real.mul_self_sqrt (by norm_num)]
    have hne1 : Real.sqrt (2 * Real.pi) ≠ 0 := by
      have := Real.pi_pos; positivity
    have hexp_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    calc (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp 1)⁻¹ / Real.sqrt 2
        = (Real.exp 1)⁻¹ / (Real.sqrt (2 * Real.pi) * Real.sqrt 2) := by
          field_simp [hne1, hsq2_pos.ne', hexp_ne]
      _ = (Real.exp 1)⁻¹ / (2 * Real.sqrt Real.pi) := by rw [hmul]
  have hconst_bound : (Real.exp 1)⁻¹ / (2 * Real.sqrt Real.pi) < 1 / 9 := by
    have he := exp_one_gt_19_div_7
    have hpi := pi_gt_49_div_16
    have he_sq : (19 / 7 : ℝ) ^ 2 < (Real.exp 1) ^ 2 := by nlinarith
    have hprod : (81 : ℝ) < 4 * (Real.exp 1) ^ 2 * Real.pi := by
      calc (81 : ℝ)
          < 4 * (19 / 7 : ℝ) ^ 2 * (49 / 16 : ℝ) := by norm_num
        _ < 4 * (Real.exp 1) ^ 2 * (49 / 16 : ℝ) := by
            exact mul_lt_mul_of_pos_right (by linarith) (by norm_num)
        _ < 4 * (Real.exp 1) ^ 2 * Real.pi := by
            exact mul_lt_mul_of_pos_left hpi (by positivity)
    have hlhs_pos : 0 < (Real.exp 1)⁻¹ / (2 * Real.sqrt Real.pi) := by
      have hpi_pos := Real.pi_pos
      positivity
    have hsq_lhs : ((Real.exp 1)⁻¹ / (2 * Real.sqrt Real.pi)) ^ 2 =
        1 / (4 * (Real.exp 1) ^ 2 * Real.pi) := by
      rw [div_pow, inv_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]
      have hexp_ne : (Real.exp 1) ^ 2 ≠ 0 := by positivity
      have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp [hexp_ne, hpi_ne]
      ring
    have hsq_lt : ((Real.exp 1)⁻¹ / (2 * Real.sqrt Real.pi)) ^ 2 < (1 / 9 : ℝ) ^ 2 := by
      rw [hsq_lhs]
      have hden_pos : 0 < 4 * (Real.exp 1) ^ 2 * Real.pi := by
        have hpi_pos := Real.pi_pos; positivity
      rw [div_lt_iff₀ hden_pos]
      nlinarith
    nlinarith
  linarith

/-- Certified midpoint FDR and FNR bounds (`q < 3/11 < 1/3`, `r < 1/25`). -/
theorem witness_midpoint_bounds :
    oracleFdr witnessParams.toCurve (Real.sqrt 2) < 3 / 11 ∧
    oracleFdr witnessParams.toCurve (Real.sqrt 2) < 1 / 3 ∧
    oracleFnr witnessParams.toCurve (Real.sqrt 2) < 1 / 25 := by
  obtain ⟨hq, hr⟩ := witness_midpoint_qr
  set η := stdNormalTail (Real.sqrt 2)
  have hη_pos : 0 < η := stdNormalTail_pos (Real.sqrt 2)
  have hη_lt : η < 1 / 9 := witness_tail_lt_one_ninth
  have hq1 : oracleFdr witnessParams.toCurve (Real.sqrt 2) < 3 / 11 := by
    rw [hq, div_lt_iff₀ (by linarith : (0 : ℝ) < 1 + 2 * η)]
    linarith
  have hq2 : oracleFdr witnessParams.toCurve (Real.sqrt 2) < 1 / 3 := by linarith
  have hr1 : oracleFnr witnessParams.toCurve (Real.sqrt 2) < 1 / 25 := by
    rw [hr, div_lt_iff₀ (by linarith : (0 : ℝ) < 3 - 2 * η)]
    linarith
  exact ⟨hq1, hq2, hr1⟩

/-- **Corollary 9.6 (`cor:certified-separable-witness`, eq. `eq:certified-H-bound`)**:
Certified upper bounds `H_{2/5} < 41/275 < 13/75 < 1/4 = min {π₁, (2/5) π₀}` and endpoint
margins `> 111/1100 > 23/300`. -/
theorem certified_separable_witness_bounds :
    oracleWeightedVal witnessParams.toCurve witnessKappa < 41 / 275 ∧
    oracleWeightedVal witnessParams.toCurve witnessKappa < 13 / 75 ∧
    min witnessParams.pi1 (witnessKappa * witnessParams.pi0) = 1 / 4 ∧
    (23 : ℝ) / 300 <
      min witnessParams.pi1 (witnessKappa * witnessParams.pi0) -
        oracleWeightedVal witnessParams.toCurve witnessKappa ∧
    (111 : ℝ) / 1100 <
      min witnessParams.pi1 (witnessKappa * witnessParams.pi0) -
        oracleWeightedVal witnessParams.toCurve witnessKappa := by
  obtain ⟨hq1, _, hr1⟩ := witness_midpoint_bounds
  have hH_le : oracleWeightedVal witnessParams.toCurve witnessKappa ≤
      oracleFnr witnessParams.toCurve (Real.sqrt 2) +
        witnessKappa * oracleFdr witnessParams.toCurve (Real.sqrt 2) :=
    oracleWeightedVal_le_threshold witnessParams.toCurve witnessKappa (.finite (Real.sqrt 2))
  have hH_tight : oracleWeightedVal witnessParams.toCurve witnessKappa < 41 / 275 := by
    unfold witnessKappa at hH_le ⊢
    linarith
  have hH_pub : oracleWeightedVal witnessParams.toCurve witnessKappa < 13 / 75 := by linarith
  have hend : min witnessParams.pi1 (witnessKappa * witnessParams.pi0) = 1 / 4 := by
    rw [witnessParams_pi0]
    unfold witnessParams witnessKappa
    norm_num
  refine ⟨hH_tight, hH_pub, hend, by linarith, by linarith⟩

/-- **Corollary 9.6 (supported-face and strict separation consequences)**:
Every minimizer `t_*` of `H_{2/5}` is finite, its touching point `α_* = q_{2√2}(t_*)` lies
strictly in `(0, 3/4)` with `B_{2√2}(α_*) = r_{2√2}(t_*)` and `H_{2/5} = B_{2√2}(α_*) + (2/5) α_*`,
and every measurable response `d : ℝ → [0, 1]` satisfies `R(d) + (2/5) Q(d) > H_{2/5}`. -/
theorem certified_witness_supported_face :
    (∀ tstar : ExtThreshold,
      extOracleFnr witnessParams.toCurve tstar +
          witnessKappa * extOracleFdr witnessParams.toCurve tstar =
        oracleWeightedVal witnessParams.toCurve witnessKappa →
      (∃ t : ℝ, tstar = .finite t) ∧
      extOracleFdr witnessParams.toCurve tstar ∈ Set.Ioo (0 : ℝ) (3 / 4) ∧
      oracleFrontier witnessParams.toCurve (extOracleFdr witnessParams.toCurve tstar) =
        extOracleFnr witnessParams.toCurve tstar ∧
      oracleWeightedVal witnessParams.toCurve witnessKappa =
        oracleFrontier witnessParams.toCurve (extOracleFdr witnessParams.toCurve tstar) +
          witnessKappa * extOracleFdr witnessParams.toCurve tstar) ∧
    (∀ d : ℝ → ℝ, IsResponse d →
      oracleWeightedVal witnessParams.toCurve witnessKappa <
        sepR witnessParams d + witnessKappa * sepQ witnessParams d) := by
  obtain ⟨_, hH_pub, hend, _, _⟩ := certified_separable_witness_bounds
  have hstrict : oracleWeightedVal witnessParams.toCurve witnessKappa <
      min witnessParams.pi1 (witnessKappa * witnessParams.pi0) := by
    rw [hend]; linarith
  have hκ_pos : 0 < witnessKappa := by unfold witnessKappa; norm_num
  constructor
  · intro tstar hmin
    have hfin : ∃ t : ℝ, tstar = .finite t := by
      cases tstar with
      | posInf =>
        simp only [extOracleFnr, extOracleFdr, mul_zero, add_zero, ModelParams.toCurve_pi1] at hmin
        have hlt := lt_of_lt_of_le hstrict (min_le_left _ _)
        linarith
      | negInf =>
        simp only [extOracleFnr, extOracleFdr, zero_add, ModelParams.toCurve_pi0] at hmin
        have hlt := lt_of_lt_of_le hstrict (min_le_right _ _)
        linarith
      | finite t => exact ⟨t, rfl⟩
    obtain ⟨t, rfl⟩ := hfin
    have hq_mem : extOracleFdr witnessParams.toCurve (.finite t) ∈ Set.Ioo (0 : ℝ) (3 / 4) := by
      change oracleFdr witnessParams.toCurve t ∈ Set.Ioo (0 : ℝ) (3 / 4)
      refine ⟨oracleFdr_pos _ t, ?_⟩
      have hlt := oracleFdr_lt_pi0 witnessParams.toCurve t
      rw [ModelParams.toCurve_pi0, witnessParams_pi0] at hlt
      exact hlt
    have htouch := oracleWeightedVal_touching_point witnessParams.toCurve hκ_pos hmin
    exact ⟨⟨t, rfl⟩, hq_mem, htouch.1, htouch.2⟩
  · intro d hd
    exact sep_weighted_strict_of_endpoint_strict witnessParams hκ_pos hstrict hd

/-- **Theorem 9.8 Case (b) certification for the witness parameters** (paper Section 9):
At `(π₁, μ, ρ) = (1/4, 2, 1/2)`, the midpoint threshold satisfies
`r_{2√2}(√2) + κ₀ q_{2√2}(√2) < π₁ = 1/4`. Consequently, for EVERY interior level
`α ∈ (0, 3/4)`, the oracle frontier lies strictly below the endpoint chord (`B_{2√2}(α) < ℓ(α)`)
and every convex combination of separable response risks with `q ≤ α` satisfies `r > B_{2√2}(α)`. -/
theorem witness_strict_case_all_levels :
    oracleFnr witnessParams.toCurve (Real.sqrt 2) +
        kappa0 witnessParams.toCurve * oracleFdr witnessParams.toCurve (Real.sqrt 2) <
      witnessParams.pi1 ∧
    (∀ α ∈ Set.Ioo (0 : ℝ) (3 / 4),
      oracleFrontier witnessParams.toCurve α < endpointChord witnessParams.toCurve α) ∧
    (∀ α ∈ Set.Ioo (0 : ℝ) (3 / 4), ∀ q r : ℝ,
      (q, r) ∈ convexHull ℝ (sepRiskSet witnessParams) → q ≤ α →
      oracleFrontier witnessParams.toCurve α < r) := by
  obtain ⟨_, hq2, hr1⟩ := witness_midpoint_bounds
  have hκ0 : kappa0 witnessParams.toCurve = 1 / 3 := by
    unfold kappa0
    rw [ModelParams.toCurve_pi1, ModelParams.toCurve_pi0, witnessParams_pi0]
    unfold witnessParams; norm_num
  have hstrict_mid : oracleFnr witnessParams.toCurve (Real.sqrt 2) +
      kappa0 witnessParams.toCurve * oracleFdr witnessParams.toCurve (Real.sqrt 2) <
      witnessParams.pi1 := by
    have hpi1 : witnessParams.pi1 = 1 / 4 := rfl
    rw [hκ0, hpi1]
    linarith
  have hcaseb : ∃ t : ℝ, oracleFnr witnessParams.toCurve t +
      kappa0 witnessParams.toCurve * oracleFdr witnessParams.toCurve t <
      witnessParams.toCurve.pi1 := ⟨Real.sqrt 2, hstrict_mid⟩
  have hbelow := (strict_case_iff witnessParams.toCurve).mp hcaseb
  refine ⟨hstrict_mid, ?_, ?_⟩
  · intro α hα
    refine hbelow α ?_
    rw [ModelParams.toCurve_pi0, witnessParams_pi0]
    exact hα
  · intro α hα q r hmem hfeas
    have hα1 : α < witnessParams.pi0 := by rw [witnessParams_pi0]; exact hα.2
    exact sep_hull_strict_domination witnessParams hcaseb hα.1 hα1 hmem hfeas

end GaussianFdrFnr
