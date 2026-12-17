import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Standard Normal Density, Tails, Mills' Inequality, and Tail-Ratio Monotonicity

This module develops the analytic Gaussian primitives used throughout *The exact FDR--FNR
frontier and a separable gap under one-factor Gaussian dependence* (Hexagon `2611.00659v1`):
- standard normal density `φ(x) = (2π)^{-1/2} exp(-x²/2)`, CDF `Φ(t)`, and upper tail `Φ̄(t)`;
- symmetry `Φ(t) = Φ̄(-t)` and Lipschitz continuity `|Φ̄(t₁) - Φ̄(t₂)| ≤ (2π)^{-1/2} |t₁ - t₂|`;
- Mills' strict inequality `Φ̄(x) < φ(x) / x` for `x > 0`;
- exponential tail-ratio lower bound `Φ̄(t - a) ≥ exp(a t - a² / 2) Φ̄(t)` for `a > 0`;
- strict monotonicity of `t ↦ Φ̄(t - a) / Φ̄(t)` and strict antitonicity of
  `t ↦ Φ(t) / Φ(t - a)` for `a > 0`;
- translation invariance of Lebesgue integrals on `ℝ` for integrable functions.
-/

namespace GaussianFdrFnr

open MeasureTheory Filter

/-- Standard normal density `φ(x) = (2π)^{-1/2} exp(-x² / 2)`. -/
noncomputable def stdNormalPDF (x : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2)

/-- Standard normal upper tail `Φ̄(t) = ∫_{x > t} φ(x) dx`. -/
noncomputable def stdNormalTail (t : ℝ) : ℝ :=
  ∫ x in Set.Ioi t, stdNormalPDF x

/-- Standard normal cumulative distribution function `Φ(t) = ∫_{x ≤ t} φ(x) dx`. -/
noncomputable def stdNormalCDF (t : ℝ) : ℝ :=
  ∫ x in Set.Iic t, stdNormalPDF x

/-- Peak value `M = (2π)^{-1/2}` of the standard normal density. -/
noncomputable def stdNormalPeak : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹

theorem stdNormalPeak_pos : 0 < stdNormalPeak := by
  unfold stdNormalPeak
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

theorem stdNormalPDF_pos (x : ℝ) : 0 < stdNormalPDF x := by
  unfold stdNormalPDF
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

theorem stdNormalPDF_nonneg (x : ℝ) : 0 ≤ stdNormalPDF x :=
  (stdNormalPDF_pos x).le

theorem stdNormalPDF_neg (x : ℝ) : stdNormalPDF (-x) = stdNormalPDF x := by
  simp [stdNormalPDF]

theorem stdNormalPDF_le_peak (x : ℝ) : stdNormalPDF x ≤ stdNormalPeak := by
  unfold stdNormalPDF stdNormalPeak
  have hpeak : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := stdNormalPeak_pos.le
  have hexp : Real.exp (-(x ^ 2) / 2) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg x])
  nlinarith

theorem stdNormalPDF_le_of_abs_le {x y : ℝ} (h : |x| ≤ |y|) :
    stdNormalPDF y ≤ stdNormalPDF x := by
  unfold stdNormalPDF
  have hpeak : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := stdNormalPeak_pos.le
  have hsq : x ^ 2 ≤ y ^ 2 := sq_le_sq.mpr h
  have hexp : Real.exp (-(y ^ 2) / 2) ≤ Real.exp (-(x ^ 2) / 2) :=
    Real.exp_le_exp.mpr (by linarith)
  exact mul_le_mul_of_nonneg_left hexp hpeak

theorem stdNormalPDF_shift (a x : ℝ) :
    stdNormalPDF (x - a) = stdNormalPDF x * Real.exp (a * x - a ^ 2 / 2) := by
  unfold stdNormalPDF
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem continuous_stdNormalPDF : Continuous stdNormalPDF := by
  unfold stdNormalPDF
  exact continuous_const.mul
    (Real.continuous_exp.comp ((continuous_pow 2).neg.div_const 2))

theorem integrable_stdNormalPDF : Integrable stdNormalPDF := by
  have h0 : Integrable (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x ^ 2)) :=
    integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
  have heq : stdNormalPDF =
      fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
    funext x
    unfold stdNormalPDF
    congr 2
    ring
  rw [heq]
  exact h0.const_mul _

theorem integrable_stdNormalPDF_shift (a : ℝ) :
    Integrable (fun x : ℝ => stdNormalPDF (x - a)) := by
  have hdom : Integrable (fun x : ℝ =>
      (stdNormalPeak * Real.exp (a ^ 2 / 2)) * Real.exp (-(1 / 4 : ℝ) * x ^ 2)) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _
  refine Integrable.mono' hdom
    (continuous_stdNormalPDF.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (stdNormalPDF_nonneg _)]
  unfold stdNormalPDF stdNormalPeak
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) stdNormalPeak_pos.le
  nlinarith [sq_nonneg (x - 2 * a)]

theorem integral_stdNormalPDF : ∫ x : ℝ, stdNormalPDF x = 1 := by
  have heq : (fun x : ℝ => stdNormalPDF x) =
      fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
    funext x
    unfold stdNormalPDF
    congr 2
    ring
  rw [heq, integral_const_mul, integral_gaussian (1 / 2 : ℝ)]
  have hdiv : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
  rw [hdiv]
  have hne : Real.sqrt (2 * Real.pi) ≠ 0 := by
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  exact inv_mul_cancel₀ hne

/-- Sequential convergence of finite-interval integrals `∫_{t}^{t + n} f` to `∫_{x > t} f`. -/
theorem tendsto_setIntegral_Ioc_Ioi {f : ℝ → ℝ} (hf : Integrable f) (t c : ℝ) :
    Tendsto (fun n : ℕ => ∫ x in Set.Ioc t (t + c + (n : ℝ)), f x)
      atTop (nhds (∫ x in Set.Ioi t, f x)) := by
  have hrew : ∀ n : ℕ, ∫ x in Set.Ioc t (t + c + (n : ℝ)), f x =
      ∫ x, (Set.Ioc t (t + c + (n : ℝ))).indicator f x :=
    fun n => (integral_indicator measurableSet_Ioc).symm
  simp_rw [hrew]
  rw [← integral_indicator measurableSet_Ioi]
  refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖) ?_ hf.norm ?_ ?_
  · intro n
    exact hf.aestronglyMeasurable.indicator measurableSet_Ioc
  · intro n
    refine ae_of_all _ fun x => ?_
    by_cases hx : x ∈ Set.Ioc t (t + c + (n : ℝ))
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx]
  · refine ae_of_all _ fun x => ?_
    by_cases htx : t < x
    · obtain ⟨N, hN⟩ := exists_nat_gt (x - t - c)
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
      have hn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hx_mem : x ∈ Set.Ioc t (t + c + (n : ℝ)) := ⟨htx, by linarith⟩
      have hx_oi : x ∈ Set.Ioi t := htx
      simp [Set.indicator_of_mem hx_mem, Set.indicator_of_mem hx_oi]
    · refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ => ?_
      have hx_not_oc : x ∉ Set.Ioc t (t + c + (n : ℝ)) := fun h => htx h.1
      have hx_not_oi : x ∉ Set.Ioi t := htx
      simp [Set.indicator_of_notMem hx_not_oc, Set.indicator_of_notMem hx_not_oi]

/-- Sequential convergence of finite-interval integrals `∫_{t - n}^{t} f` to `∫_{x ≤ t} f`. -/
theorem tendsto_setIntegral_Ioc_Iic {f : ℝ → ℝ} (hf : Integrable f) (t : ℝ) :
    Tendsto (fun n : ℕ => ∫ x in Set.Ioc (t - (n : ℝ)) t, f x)
      atTop (nhds (∫ x in Set.Iic t, f x)) := by
  have hrew : ∀ n : ℕ, ∫ x in Set.Ioc (t - (n : ℝ)) t, f x =
      ∫ x, (Set.Ioc (t - (n : ℝ)) t).indicator f x :=
    fun n => (integral_indicator measurableSet_Ioc).symm
  simp_rw [hrew]
  rw [← integral_indicator measurableSet_Iic]
  refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖) ?_ hf.norm ?_ ?_
  · intro n
    exact hf.aestronglyMeasurable.indicator measurableSet_Ioc
  · intro n
    refine ae_of_all _ fun x => ?_
    by_cases hx : x ∈ Set.Ioc (t - (n : ℝ)) t
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx]
  · refine ae_of_all _ fun x => ?_
    by_cases hxt : x ≤ t
    · obtain ⟨N, hN⟩ := exists_nat_gt (t - x)
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
      have hn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hx_mem : x ∈ Set.Ioc (t - (n : ℝ)) t := ⟨by linarith, hxt⟩
      have hx_ic : x ∈ Set.Iic t := hxt
      simp [Set.indicator_of_mem hx_mem, Set.indicator_of_mem hx_ic]
    · refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ => ?_
      have hx_not_oc : x ∉ Set.Ioc (t - (n : ℝ)) t := fun h => hxt h.2
      have hx_not_ic : x ∉ Set.Iic t := hxt
      simp [Set.indicator_of_notMem hx_not_oc, Set.indicator_of_notMem hx_not_ic]

/-- Sequential convergence of `∫_{z - n}^{z + n} f` to `∫ f` for any integrable `f : ℝ → ℝ`. -/
theorem tendsto_setIntegral_Ioc_univ {f : ℝ → ℝ} (hf : Integrable f) (z : ℝ) :
    Tendsto (fun n : ℕ => ∫ x in Set.Ioc (z - (n : ℝ)) (z + (n : ℝ)), f x)
      atTop (nhds (∫ x, f x)) := by
  have hrew : ∀ n : ℕ, ∫ x in Set.Ioc (z - (n : ℝ)) (z + (n : ℝ)), f x =
      ∫ x, (Set.Ioc (z - (n : ℝ)) (z + (n : ℝ))).indicator f x :=
    fun n => (integral_indicator measurableSet_Ioc).symm
  simp_rw [hrew]
  refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖) ?_ hf.norm ?_ ?_
  · intro n
    exact hf.aestronglyMeasurable.indicator measurableSet_Ioc
  · intro n
    refine ae_of_all _ fun x => ?_
    by_cases hx : x ∈ Set.Ioc (z - (n : ℝ)) (z + (n : ℝ))
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx]
  · refine ae_of_all _ fun x => ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (|x - z| + 1)
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
    have hn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlt : |x - z| < (n : ℝ) := by linarith
    have habs := abs_lt.mp hlt
    have hx_mem : x ∈ Set.Ioc (z - (n : ℝ)) (z + (n : ℝ)) := ⟨by linarith, by linarith⟩
    simp [Set.indicator_of_mem hx_mem]

/-- Translation invariance of the Lebesgue integral on `ℝ` for any integrable function. -/
theorem integral_add_right_eq_self_of_integrable {f : ℝ → ℝ} (z : ℝ)
    (hf : Integrable f) (hfz : Integrable (fun x => f (x + z))) :
    ∫ x : ℝ, f (x + z) = ∫ x : ℝ, f x := by
  have h1 := tendsto_setIntegral_Ioc_univ hfz 0
  have h2 := tendsto_setIntegral_Ioc_univ hf z
  have heq : (fun n : ℕ => ∫ x in Set.Ioc (0 - (n : ℝ)) (0 + (n : ℝ)), f (x + z)) =
      fun n : ℕ => ∫ x in Set.Ioc (z - (n : ℝ)) (z + (n : ℝ)), f x := by
    funext n
    have hle1 : (0 : ℝ) - (n : ℝ) ≤ 0 + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hle2 : z - (n : ℝ) ≤ z + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [← intervalIntegral.integral_of_le hle1, ← intervalIntegral.integral_of_le hle2,
      intervalIntegral.integral_comp_add_right f z]
    congr 1 <;> ring
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

/-- Right-subtraction invariance of the Lebesgue integral on `ℝ`. -/
theorem integral_sub_right_eq_self_of_integrable {f : ℝ → ℝ} (z : ℝ)
    (hf : Integrable f) (hfz : Integrable (fun x => f (x - z))) :
    ∫ x : ℝ, f (x - z) = ∫ x : ℝ, f x := by
  have hfz' : Integrable (fun x => f (x + (-z))) := by
    simpa [sub_eq_add_neg] using hfz
  simpa [sub_eq_add_neg] using integral_add_right_eq_self_of_integrable (-z) hf hfz'

theorem integral_stdNormalPDF_shift (a : ℝ) :
    ∫ x : ℝ, stdNormalPDF (x - a) = 1 := by
  rw [integral_sub_right_eq_self_of_integrable a integrable_stdNormalPDF
    (integrable_stdNormalPDF_shift a), integral_stdNormalPDF]

theorem stdNormalCDF_add_stdNormalTail (t : ℝ) :
    stdNormalCDF t + stdNormalTail t = 1 := by
  unfold stdNormalCDF stdNormalTail
  have hdisj : Disjoint (Set.Iic t) (Set.Ioi t) :=
    Set.disjoint_left.mpr (fun _ hx1 hx2 => not_lt_of_ge (Set.mem_Iic.mp hx1) (Set.mem_Ioi.mp hx2))
  have hunion : Set.Iic t ∪ Set.Ioi t = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ioi, Set.mem_univ, iff_true]
    exact le_or_gt x t
  rw [← setIntegral_union hdisj measurableSet_Ioi
    integrable_stdNormalPDF.integrableOn integrable_stdNormalPDF.integrableOn,
    hunion, setIntegral_univ, integral_stdNormalPDF]

theorem stdNormalCDF_eq_one_sub_tail (t : ℝ) :
    stdNormalCDF t = 1 - stdNormalTail t := by
  linarith [stdNormalCDF_add_stdNormalTail t]

theorem stdNormalTail_eq_one_sub_cdf (t : ℝ) :
    stdNormalTail t = 1 - stdNormalCDF t := by
  linarith [stdNormalCDF_add_stdNormalTail t]

/-- Symmetry `Φ(t) = Φ̄(-t)` of the standard normal distribution. -/
theorem stdNormalCDF_eq_stdNormalTail_neg (t : ℝ) :
    stdNormalCDF t = stdNormalTail (-t) := by
  unfold stdNormalCDF stdNormalTail
  have h1 := tendsto_setIntegral_Ioc_Iic integrable_stdNormalPDF t
  have h2 := tendsto_setIntegral_Ioc_Ioi integrable_stdNormalPDF (-t) 0
  have heq : (fun n : ℕ => ∫ x in Set.Ioc (t - (n : ℝ)) t, stdNormalPDF x) =
      fun n : ℕ => ∫ x in Set.Ioc (-t) (-t + 0 + (n : ℝ)), stdNormalPDF x := by
    funext n
    have hle1 : t - (n : ℝ) ≤ t := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hle2 : -t ≤ -t + 0 + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [← intervalIntegral.integral_of_le hle1, ← intervalIntegral.integral_of_le hle2]
    have hneg : ∫ x in (t - (n : ℝ))..t, stdNormalPDF x =
        ∫ x in (t - (n : ℝ))..t, stdNormalPDF (-x) := by
      simp_rw [stdNormalPDF_neg]
    rw [hneg, intervalIntegral.integral_comp_neg stdNormalPDF]
    congr 1
    ring
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

theorem stdNormalCDF_zero : stdNormalCDF 0 = 1 / 2 := by
  have h1 := stdNormalCDF_add_stdNormalTail 0
  have h2 := stdNormalCDF_eq_stdNormalTail_neg 0
  simp only [neg_zero] at h2
  linarith

theorem stdNormalTail_zero : stdNormalTail 0 = 1 / 2 := by
  linarith [stdNormalCDF_add_stdNormalTail 0, stdNormalCDF_zero]

theorem stdNormalTail_sub_eq_setIntegral {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) :
    stdNormalTail t₁ - stdNormalTail t₂ = ∫ x in Set.Ioc t₁ t₂, stdNormalPDF x := by
  unfold stdNormalTail
  have hdisj : Disjoint (Set.Ioc t₁ t₂) (Set.Ioi t₂) :=
    Set.disjoint_left.mpr (fun _ hx1 hx2 => not_lt_of_ge hx1.2 hx2)
  have hunion : Set.Ioc t₁ t₂ ∪ Set.Ioi t₂ = Set.Ioi t₁ := by
    ext x
    simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ioi]
    constructor
    · rintro (⟨h1, _⟩ | h2)
      · exact h1
      · exact lt_of_le_of_lt h h2
    · intro h1
      rcases le_or_gt x t₂ with hle | hgt
      · exact Or.inl ⟨h1, hle⟩
      · exact Or.inr hgt
  have hadd : ∫ x in Set.Ioi t₁, stdNormalPDF x =
      (∫ x in Set.Ioc t₁ t₂, stdNormalPDF x) + ∫ x in Set.Ioi t₂, stdNormalPDF x := by
    rw [← hunion]
    exact setIntegral_union hdisj measurableSet_Ioi
      integrable_stdNormalPDF.integrableOn integrable_stdNormalPDF.integrableOn
  linarith

theorem stdNormalTail_nonneg (t : ℝ) : 0 ≤ stdNormalTail t :=
  setIntegral_nonneg measurableSet_Ioi (fun x _ => stdNormalPDF_nonneg x)

theorem stdNormalCDF_nonneg (t : ℝ) : 0 ≤ stdNormalCDF t :=
  setIntegral_nonneg measurableSet_Iic (fun x _ => stdNormalPDF_nonneg x)

theorem stdNormalTail_pos (t : ℝ) : 0 < stdNormalTail t := by
  have hle : t ≤ t + 1 := by linarith
  have hsub := stdNormalTail_sub_eq_setIntegral hle
  have h2 : 0 ≤ stdNormalTail (t + 1) := stdNormalTail_nonneg (t + 1)
  have hlow : stdNormalPDF (|t| + 1) ≤ ∫ x in Set.Ioc t (t + 1), stdNormalPDF x := by
    rw [← intervalIntegral.integral_of_le hle]
    have hconst : stdNormalPDF (|t| + 1) = ∫ _x in t..(t + 1), stdNormalPDF (|t| + 1) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [hconst]
    refine intervalIntegral.integral_mono_on hle
      (continuous_const.intervalIntegrable _ _)
      (continuous_stdNormalPDF.intervalIntegrable _ _) ?_
    intro x hx
    refine stdNormalPDF_le_of_abs_le ?_
    have h1 : |x| ≤ |t| + 1 := by
      rw [abs_le]
      constructor <;> linarith [hx.1, hx.2, neg_abs_le t, le_abs_self t]
    have h2' : 0 ≤ |t| + 1 := by positivity
    rwa [abs_of_nonneg h2']
  have hpos : 0 < stdNormalPDF (|t| + 1) := stdNormalPDF_pos _
  linarith

theorem stdNormalTail_lt_one (t : ℝ) : stdNormalTail t < 1 := by
  have h := stdNormalCDF_add_stdNormalTail t
  have hpos : 0 < stdNormalCDF t := by
    rw [stdNormalCDF_eq_stdNormalTail_neg]
    exact stdNormalTail_pos (-t)
  linarith

theorem stdNormalCDF_pos (t : ℝ) : 0 < stdNormalCDF t := by
  rw [stdNormalCDF_eq_stdNormalTail_neg]
  exact stdNormalTail_pos (-t)

theorem stdNormalCDF_lt_one (t : ℝ) : stdNormalCDF t < 1 := by
  linarith [stdNormalCDF_add_stdNormalTail t, stdNormalTail_pos t]

/-- Lower bound `Φ̄(t) ≥ φ(t + 1)` for `t ≥ 0` (used in Lemma 9.7 `lem:not-chord`). -/
theorem stdNormalTail_ge_pdf_add_one {t : ℝ} (ht : 0 ≤ t) :
    stdNormalPDF (t + 1) ≤ stdNormalTail t := by
  have hle : t ≤ t + 1 := by linarith
  have hsub := stdNormalTail_sub_eq_setIntegral hle
  have h2 : 0 ≤ stdNormalTail (t + 1) := stdNormalTail_nonneg (t + 1)
  have hlow : stdNormalPDF (t + 1) ≤ ∫ x in Set.Ioc t (t + 1), stdNormalPDF x := by
    rw [← intervalIntegral.integral_of_le hle]
    have hconst : stdNormalPDF (t + 1) = ∫ _x in t..(t + 1), stdNormalPDF (t + 1) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [hconst]
    refine intervalIntegral.integral_mono_on hle
      (continuous_const.intervalIntegrable _ _)
      (continuous_stdNormalPDF.intervalIntegrable _ _) ?_
    intro x hx
    refine stdNormalPDF_le_of_abs_le ?_
    rw [abs_of_nonneg (by linarith [hx.1]), abs_of_nonneg (by linarith)]
    exact hx.2
  linarith

theorem stdNormalTail_strictAnti : StrictAnti stdNormalTail := by
  intro t₁ t₂ hlt
  have hsub := stdNormalTail_sub_eq_setIntegral hlt.le
  set B : ℝ := max |t₁| |t₂|
  have hB_nonneg : 0 ≤ B := le_trans (abs_nonneg t₁) (le_max_left _ _)
  have hlow : (t₂ - t₁) * stdNormalPDF B ≤ ∫ x in Set.Ioc t₁ t₂, stdNormalPDF x := by
    rw [← intervalIntegral.integral_of_le hlt.le]
    have hconst : (t₂ - t₁) * stdNormalPDF B = ∫ _x in t₁..t₂, stdNormalPDF B := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [hconst]
    refine intervalIntegral.integral_mono_on hlt.le
      (continuous_const.intervalIntegrable _ _)
      (continuous_stdNormalPDF.intervalIntegrable _ _) ?_
    intro x hx
    refine stdNormalPDF_le_of_abs_le ?_
    rw [abs_of_nonneg hB_nonneg, abs_le]
    constructor
    · linarith [hx.1, neg_abs_le t₁, le_max_left |t₁| |t₂|]
    · linarith [hx.2, le_abs_self t₂, le_max_right |t₁| |t₂|]
  have hpos : 0 < (t₂ - t₁) * stdNormalPDF B :=
    mul_pos (sub_pos.mpr hlt) (stdNormalPDF_pos B)
  linarith

theorem stdNormalCDF_strictMono : StrictMono stdNormalCDF := by
  intro t₁ t₂ hlt
  rw [stdNormalCDF_eq_one_sub_tail, stdNormalCDF_eq_one_sub_tail]
  linarith [stdNormalTail_strictAnti hlt]

/-- Interval probability bound `∫_{t - η}^{t + η} φ(y) dy ≤ 2 M η` (`M = (2π)^{-1/2}`). -/
theorem setIntegral_Ioc_stdNormalPDF_le {a b : ℝ} (hab : a ≤ b) :
    ∫ x in Set.Ioc a b, stdNormalPDF x ≤ stdNormalPeak * (b - a) := by
  rw [← intervalIntegral.integral_of_le hab]
  have hconst : stdNormalPeak * (b - a) = ∫ _x in a..b, stdNormalPeak := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hconst]
  exact intervalIntegral.integral_mono_on hab
    (continuous_stdNormalPDF.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _)
    (fun x _ => stdNormalPDF_le_peak x)

theorem stdNormalTail_abs_sub_le (t₁ t₂ : ℝ) :
    |stdNormalTail t₁ - stdNormalTail t₂| ≤ stdNormalPeak * |t₁ - t₂| := by
  rcases le_total t₁ t₂ with h | h
  · have hsub := stdNormalTail_sub_eq_setIntegral h
    have hnonneg : 0 ≤ stdNormalTail t₁ - stdNormalTail t₂ := by
      linarith [stdNormalTail_strictAnti.antitone h]
    rw [abs_of_nonneg hnonneg, hsub, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    exact setIntegral_Ioc_stdNormalPDF_le h
  · have hsub := stdNormalTail_sub_eq_setIntegral h
    have hnonneg : 0 ≤ stdNormalTail t₂ - stdNormalTail t₁ := by
      linarith [stdNormalTail_strictAnti.antitone h]
    rw [abs_sub_comm, abs_of_nonneg hnonneg, hsub, abs_of_nonneg (sub_nonneg.mpr h)]
    exact setIntegral_Ioc_stdNormalPDF_le h

theorem continuous_stdNormalTail : Continuous stdNormalTail := by
  rw [Metric.continuous_iff]
  intro t ε hε
  refine ⟨ε / (stdNormalPeak + 1), div_pos hε (by linarith [stdNormalPeak_pos]), fun x hx => ?_⟩
  rw [Real.dist_eq] at hx ⊢
  calc |stdNormalTail x - stdNormalTail t|
      ≤ stdNormalPeak * |x - t| := stdNormalTail_abs_sub_le x t
    _ ≤ (stdNormalPeak + 1) * |x - t| := by
        nlinarith [abs_nonneg (x - t)]
    _ < (stdNormalPeak + 1) * (ε / (stdNormalPeak + 1)) :=
        mul_lt_mul_of_pos_left hx (by linarith [stdNormalPeak_pos])
    _ = ε := by
        have hne : stdNormalPeak + 1 ≠ 0 := by linarith [stdNormalPeak_pos]
        field_simp [hne]

theorem continuous_stdNormalCDF : Continuous stdNormalCDF := by
  have heq : stdNormalCDF = fun t => 1 - stdNormalTail t := funext stdNormalCDF_eq_one_sub_tail
  rw [heq]
  exact continuous_const.sub continuous_stdNormalTail

/-- Mills' strict inequality: `Φ̄(t) < φ(t) / t` for every `t > 0`. -/
theorem mills_inequality {t : ℝ} (ht : 0 < t) :
    stdNormalTail t < stdNormalPDF t / t := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun u => -stdNormalPDF u / t)
      ((x / t) * stdNormalPDF x) x := by
    intro x
    have h1 : HasDerivAt (fun u : ℝ => -(u ^ 2) / 2) (-x) x := by
      have hmul : HasDerivAt (fun u : ℝ => -(u * u) / 2) (-(1 * x + x * 1) / 2) x :=
        ((hasDerivAt_id x).mul (hasDerivAt_id x)).neg.div_const (2 : ℝ)
      have hfun : (fun u : ℝ => -(u * u) / 2) = fun u : ℝ => -(u ^ 2) / 2 := by
        funext u; ring
      have hval : -(1 * x + x * 1) / 2 = -x := by ring
      rwa [hfun, hval] at hmul
    have h2 : HasDerivAt (fun u : ℝ => Real.exp (-(u ^ 2) / 2))
        (Real.exp (-(x ^ 2) / 2) * (-x)) x := h1.exp
    have h3 := h2.const_mul (-stdNormalPeak / t)
    have hfun : (fun y : ℝ => -stdNormalPeak / t * Real.exp (-(y ^ 2) / 2)) =
        fun u : ℝ => -stdNormalPDF u / t := by
      funext u
      unfold stdNormalPDF stdNormalPeak
      ring
    have hval : -stdNormalPeak / t * (Real.exp (-(x ^ 2) / 2) * (-x)) =
        (x / t) * stdNormalPDF x := by
      unfold stdNormalPDF stdNormalPeak
      ring
    rwa [hfun, hval] at h3
  have hbound : ∀ n : ℕ,
      ∫ x in Set.Ioc t (t + 2 + (n : ℝ)), stdNormalPDF x ≤
        stdNormalPDF t / t - stdNormalPDF (t + 2) / t := by
    intro n
    set b : ℝ := t + 2 + (n : ℝ)
    have htb : t ≤ b := by dsimp [b]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have h12 : t + 1 ≤ t + 2 := by linarith
    have ht1 : t ≤ t + 1 := by linarith
    have h2b : t + 2 ≤ b := by dsimp [b]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hftc : ∫ x in t..b, (x / t) * stdNormalPDF x =
        stdNormalPDF t / t - stdNormalPDF b / t := by
      have hcont : Continuous (fun x : ℝ => (x / t) * stdNormalPDF x) :=
        (continuous_id.div_const t).mul continuous_stdNormalPDF
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
        (hcont.intervalIntegrable _ _)]
      ring
    have hdiff_cont : Continuous (fun x : ℝ => (x / t - 1) * stdNormalPDF x) :=
      ((continuous_id.div_const t).sub continuous_const).mul continuous_stdNormalPDF
    have hnonneg_diff : ∀ x ∈ Set.Icc t b, 0 ≤ (x / t - 1) * stdNormalPDF x := by
      intro x hx
      have hxt : 1 ≤ x / t := (one_le_div ht).mpr hx.1
      exact mul_nonneg (sub_nonneg.mpr hxt) (stdNormalPDF_nonneg x)
    have hpart1 : 0 ≤ ∫ x in t..(t + 1), (x / t - 1) * stdNormalPDF x := by
      have h0 : (0 : ℝ) = ∫ _x in t..(t + 1), (0 : ℝ) := by simp
      rw [h0]
      exact intervalIntegral.integral_mono_on ht1
        (continuous_const.intervalIntegrable _ _)
        (hdiff_cont.intervalIntegrable _ _)
        (fun x hx => hnonneg_diff x ⟨hx.1, le_trans hx.2 (by linarith)⟩)
    have hpart3 : 0 ≤ ∫ x in (t + 2)..b, (x / t - 1) * stdNormalPDF x := by
      have h0 : (0 : ℝ) = ∫ _x in (t + 2)..b, (0 : ℝ) := by simp
      rw [h0]
      exact intervalIntegral.integral_mono_on h2b
        (continuous_const.intervalIntegrable _ _)
        (hdiff_cont.intervalIntegrable _ _)
        (fun x hx => hnonneg_diff x ⟨by linarith [hx.1], hx.2⟩)
    have hpart2 : stdNormalPDF (t + 2) / t ≤
        ∫ x in (t + 1)..(t + 2), (x / t - 1) * stdNormalPDF x := by
      have hconst : stdNormalPDF (t + 2) / t =
          ∫ _x in (t + 1)..(t + 2), (stdNormalPDF (t + 2) / t) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring
      rw [hconst]
      refine intervalIntegral.integral_mono_on h12
        (continuous_const.intervalIntegrable _ _)
        (hdiff_cont.intervalIntegrable _ _) ?_
      intro x hx
      have hpdf : stdNormalPDF (t + 2) ≤ stdNormalPDF x := by
        refine stdNormalPDF_le_of_abs_le ?_
        rw [abs_of_nonneg (by linarith [hx.1]), abs_of_nonneg (by linarith)]
        exact hx.2
      have hfac : 1 / t ≤ x / t - 1 := by
        have hle' : t + 1 ≤ x := hx.1
        have hdiv : (t + 1) / t ≤ x / t := div_le_div_of_nonneg_right hle' ht.le
        have hadd : (t + 1) / t = 1 + 1 / t := by field_simp [ht.ne']
        linarith
      calc stdNormalPDF (t + 2) / t
          = (1 / t) * stdNormalPDF (t + 2) := by ring
        _ ≤ (x / t - 1) * stdNormalPDF (t + 2) :=
            mul_le_mul_of_nonneg_right hfac (stdNormalPDF_nonneg _)
        _ ≤ (x / t - 1) * stdNormalPDF x :=
            mul_le_mul_of_nonneg_left hpdf (by linarith [one_div_pos.mpr ht])
    have hsplit : ∫ x in t..b, (x / t - 1) * stdNormalPDF x =
        (∫ x in t..(t + 1), (x / t - 1) * stdNormalPDF x) +
        (∫ x in (t + 1)..(t + 2), (x / t - 1) * stdNormalPDF x) +
        (∫ x in (t + 2)..b, (x / t - 1) * stdNormalPDF x) := by
      have ha1 := intervalIntegral.integral_add_adjacent_intervals
        (hdiff_cont.intervalIntegrable (μ := volume) t (t + 1))
        (hdiff_cont.intervalIntegrable (μ := volume) (t + 1) (t + 2))
      have ha2 := intervalIntegral.integral_add_adjacent_intervals
        (hdiff_cont.intervalIntegrable (μ := volume) t (t + 2))
        (hdiff_cont.intervalIntegrable (μ := volume) (t + 2) b)
      linarith
    have hlin : ∫ x in t..b, (x / t - 1) * stdNormalPDF x =
        (∫ x in t..b, (x / t) * stdNormalPDF x) - ∫ x in t..b, stdNormalPDF x := by
      have hsub : (fun x : ℝ => (x / t - 1) * stdNormalPDF x) =
          fun x => (x / t) * stdNormalPDF x - stdNormalPDF x := by
        funext x; ring
      have hint1 : IntervalIntegrable (fun x : ℝ => (x / t) * stdNormalPDF x) volume t b :=
        ((continuous_id.div_const t).mul continuous_stdNormalPDF).intervalIntegrable _ _
      have hint2 : IntervalIntegrable stdNormalPDF volume t b :=
        continuous_stdNormalPDF.intervalIntegrable _ _
      rw [hsub]
      exact intervalIntegral.integral_sub hint1 hint2
    have hb_nonneg : 0 ≤ stdNormalPDF b / t := div_nonneg (stdNormalPDF_nonneg b) ht.le
    rw [← intervalIntegral.integral_of_le htb]
    linarith
  have hlim := tendsto_setIntegral_Ioc_Ioi integrable_stdNormalPDF t 2
  have hle_lim : stdNormalTail t ≤ stdNormalPDF t / t - stdNormalPDF (t + 2) / t :=
    le_of_tendsto hlim (Eventually.of_forall hbound)
  have hmargin : 0 < stdNormalPDF (t + 2) / t := div_pos (stdNormalPDF_pos _) ht
  linarith

theorem stdNormalTail_tendsto_atTop : Tendsto stdNormalTail atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨max 1 (stdNormalPeak / ε + 1), fun t ht => ?_⟩
  have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
  have ht_pos : 0 < t := by linarith
  have ht2 : stdNormalPeak / ε < t := by linarith [le_max_right (1 : ℝ) (stdNormalPeak / ε + 1)]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (stdNormalTail_nonneg t)]
  calc stdNormalTail t
      < stdNormalPDF t / t := mills_inequality ht_pos
    _ ≤ stdNormalPeak / t := div_le_div_of_nonneg_right (stdNormalPDF_le_peak t) ht_pos.le
    _ < ε := by
        rw [div_lt_iff₀ ht_pos]
        have := (div_lt_iff₀ hε).mp ht2
        linarith

theorem tendsto_atBot_nhds_iff {α : Type*} [PseudoMetricSpace α] {f : ℝ → α} {a : α} :
    Tendsto f atBot (nhds a) ↔ ∀ ε > 0, ∃ T : ℝ, ∀ t ≤ T, dist (f t) a < ε := by
  have hneg_top : Tendsto (fun t : ℝ => -t) atTop atBot := by
    rw [tendsto_atBot]
    intro b
    exact eventually_atTop.mpr ⟨-b, fun t ht => by linarith⟩
  have hneg_bot : Tendsto (fun t : ℝ => -t) atBot atTop := by
    rw [tendsto_atTop]
    intro b
    exact eventually_atBot.mpr ⟨-b, fun t ht => by linarith⟩
  constructor
  · intro hf ε hε
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp (hf.comp hneg_top) ε hε
    exact ⟨-T, fun t ht => by simpa [Function.comp_apply] using hT (-t) (by linarith)⟩
  · intro h
    have htop : Tendsto (fun t : ℝ => f (-t)) atTop (nhds a) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨T, hT⟩ := h ε hε
      exact ⟨-T, fun t ht => hT (-t) (by linarith)⟩
    have hcomp := htop.comp hneg_bot
    have heq : (fun t : ℝ => f (-t)) ∘ (fun t : ℝ => -t) = f := by
      funext t; simp
    rwa [heq] at hcomp

theorem stdNormalTail_tendsto_atBot : Tendsto stdNormalTail atBot (nhds 1) := by
  rw [tendsto_atBot_nhds_iff]
  intro ε hε
  obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.mp stdNormalTail_tendsto_atTop) ε hε
  refine ⟨-T, fun t ht => ?_⟩
  have h1 := hT (-t) (by linarith)
  rw [Real.dist_eq, sub_zero] at h1
  rw [Real.dist_eq, stdNormalTail_eq_one_sub_cdf, stdNormalCDF_eq_stdNormalTail_neg]
  have heq : (1 - stdNormalTail (-t)) - 1 = -stdNormalTail (-t) := by ring
  rw [heq, abs_neg]
  exact h1

theorem stdNormalCDF_tendsto_atTop : Tendsto stdNormalCDF atTop (nhds 1) := by
  have h : Tendsto (fun t : ℝ => 1 - stdNormalTail t) atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub stdNormalTail_tendsto_atTop
  have heq : (fun t : ℝ => 1 - stdNormalTail t) = stdNormalCDF :=
    funext (fun t => (stdNormalCDF_eq_one_sub_tail t).symm)
  rw [heq, sub_zero] at h
  exact h

theorem stdNormalCDF_tendsto_atBot : Tendsto stdNormalCDF atBot (nhds 0) := by
  have h : Tendsto (fun t : ℝ => 1 - stdNormalTail t) atBot (nhds (1 - 1)) :=
    tendsto_const_nhds.sub stdNormalTail_tendsto_atBot
  have heq : (fun t : ℝ => 1 - stdNormalTail t) = stdNormalCDF :=
    funext (fun t => (stdNormalCDF_eq_one_sub_tail t).symm)
  rw [heq, sub_self] at h
  exact h

/-- Shift formula `Φ̄(t - a) = ∫_{x > t} φ(x - a) dx`. -/
theorem stdNormalTail_sub_eq_shift (t a : ℝ) :
    stdNormalTail (t - a) = ∫ x in Set.Ioi t, stdNormalPDF (x - a) := by
  unfold stdNormalTail
  have h1 := tendsto_setIntegral_Ioc_Ioi (integrable_stdNormalPDF_shift a) t 0
  have h2 := tendsto_setIntegral_Ioc_Ioi integrable_stdNormalPDF (t - a) 0
  have heq : (fun n : ℕ => ∫ x in Set.Ioc t (t + 0 + (n : ℝ)), stdNormalPDF (x - a)) =
      fun n : ℕ => ∫ x in Set.Ioc (t - a) (t - a + 0 + (n : ℝ)), stdNormalPDF x := by
    funext n
    have hle1 : t ≤ t + 0 + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hle2 : t - a ≤ t - a + 0 + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [← intervalIntegral.integral_of_le hle1, ← intervalIntegral.integral_of_le hle2,
      intervalIntegral.integral_comp_sub_right stdNormalPDF a]
    congr 1
    ring
  rw [heq] at h1
  exact (tendsto_nhds_unique h1 h2).symm

/-- Exponential tail-ratio lower bound: for `a > 0` and all `t ∈ ℝ`,
`exp(a t - a² / 2) Φ̄(t) ≤ Φ̄(t - a)`. -/
theorem stdNormalTail_shift_ge (t : ℝ) {a : ℝ} (ha : 0 < a) :
    Real.exp (a * t - a ^ 2 / 2) * stdNormalTail t ≤ stdNormalTail (t - a) := by
  rw [stdNormalTail_sub_eq_shift, stdNormalTail, ← integral_const_mul]
  refine setIntegral_mono_on
    (integrable_stdNormalPDF.const_mul _).integrableOn
    (integrable_stdNormalPDF_shift a).integrableOn measurableSet_Ioi ?_
  intro x hx
  rw [stdNormalPDF_shift]
  have hexp : Real.exp (a * t - a ^ 2 / 2) ≤ Real.exp (a * x - a ^ 2 / 2) :=
    Real.exp_le_exp.mpr (by nlinarith [Set.mem_Ioi.mp hx])
  nlinarith [stdNormalPDF_nonneg x]

/-- Tail ratio `Φ̄(t - a) / Φ̄(t)` diverges to `+∞` as `t → +∞` for `a > 0`. -/
theorem stdNormalTail_ratio_tendsto_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ => stdNormalTail (t - a) / stdNormalTail t) atTop atTop := by
  have hlin : Tendsto (fun t : ℝ => a * t - a ^ 2 / 2) atTop atTop := by
    rw [tendsto_atTop]
    intro b
    refine eventually_atTop.mpr ⟨(b + a ^ 2 / 2) / a, fun t ht => ?_⟩
    have hmul : b + a ^ 2 / 2 ≤ a * t := by
      have := (div_le_iff₀ ha).mp ht
      linarith
    linarith
  have hexp : Tendsto (fun t : ℝ => Real.exp (a * t - a ^ 2 / 2)) atTop atTop :=
    Real.tendsto_exp_atTop.comp hlin
  refine tendsto_atTop_mono (fun t => ?_) hexp
  exact (le_div_iff₀ (stdNormalTail_pos t)).mpr (stdNormalTail_shift_ge t ha)

/-- Strict monotonicity of the Gaussian tail ratio `t ↦ Φ̄(t - a) / Φ̄(t)` for `a > 0`. -/
theorem stdNormalTail_ratio_strictMono {a : ℝ} (ha : 0 < a) :
    StrictMono (fun t : ℝ => stdNormalTail (t - a) / stdNormalTail t) := by
  intro t₁ t₂ hlt
  rw [div_lt_div_iff₀ (stdNormalTail_pos t₁) (stdNormalTail_pos t₂)]
  have hdisj : Disjoint (Set.Ioc t₁ t₂) (Set.Ioi t₂) :=
    Set.disjoint_left.mpr (fun _ hx1 hx2 => not_lt_of_ge hx1.2 hx2)
  have hunion : Set.Ioc t₁ t₂ ∪ Set.Ioi t₂ = Set.Ioi t₁ := by
    ext x
    simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ioi]
    constructor
    · rintro (⟨h1, _⟩ | h2)
      · exact h1
      · exact lt_trans hlt h2
    · intro h1
      rcases le_or_gt x t₂ with hle | hgt
      · exact Or.inl ⟨h1, hle⟩
      · exact Or.inr hgt
  set A : ℝ := ∫ x in Set.Ioc t₁ t₂, stdNormalPDF x
  set B : ℝ := stdNormalTail t₂
  set A' : ℝ := ∫ x in Set.Ioc t₁ t₂, stdNormalPDF (x - a)
  set B' : ℝ := stdNormalTail (t₂ - a)
  have hsplit1 : stdNormalTail t₁ = A + B := by
    linarith [stdNormalTail_sub_eq_setIntegral hlt.le]
  have hsplit2 : stdNormalTail (t₁ - a) = A' + B' := by
    dsimp [A', B']
    rw [stdNormalTail_sub_eq_shift t₁ a, stdNormalTail_sub_eq_shift t₂ a, ← hunion]
    exact setIntegral_union hdisj measurableSet_Ioi
      (integrable_stdNormalPDF_shift a).integrableOn
      (integrable_stdNormalPDF_shift a).integrableOn
  have hA_pos : 0 < A := by
    have := stdNormalTail_strictAnti hlt
    linarith
  have hB_pos : 0 < B := stdNormalTail_pos t₂
  set c : ℝ := Real.exp (a * t₂ - a ^ 2 / 2)
  have hB'_ge : c * B ≤ B' := stdNormalTail_shift_ge t₂ ha
  have hA'_lt : A' < c * A := by
    set mid : ℝ := (t₁ + t₂) / 2
    have hm1 : t₁ < mid := by dsimp [mid]; linarith
    have hm2 : mid < t₂ := by dsimp [mid]; linarith
    have hcont_diff : Continuous (fun x : ℝ =>
        (c - Real.exp (a * x - a ^ 2 / 2)) * stdNormalPDF x) :=
      (continuous_const.sub
        (Real.continuous_exp.comp ((continuous_const.mul continuous_id).sub continuous_const))).mul
        continuous_stdNormalPDF
    have hnonneg : ∀ x ∈ Set.Icc t₁ t₂,
        0 ≤ (c - Real.exp (a * x - a ^ 2 / 2)) * stdNormalPDF x := by
      intro x hx
      have hle' : Real.exp (a * x - a ^ 2 / 2) ≤ c :=
        Real.exp_le_exp.mpr (by nlinarith [hx.2])
      exact mul_nonneg (sub_nonneg.mpr hle') (stdNormalPDF_nonneg x)
    have hgap : 0 < c - Real.exp (a * mid - a ^ 2 / 2) :=
      sub_pos.mpr (Real.exp_lt_exp.mpr (by nlinarith))
    set Mbound : ℝ := max |t₁| |mid|
    have hM_nonneg : 0 ≤ Mbound := le_trans (abs_nonneg t₁) (le_max_left _ _)
    have hleft : (mid - t₁) * ((c - Real.exp (a * mid - a ^ 2 / 2)) * stdNormalPDF Mbound) ≤
        ∫ x in t₁..mid, (c - Real.exp (a * x - a ^ 2 / 2)) * stdNormalPDF x := by
      have hconst : (mid - t₁) * ((c - Real.exp (a * mid - a ^ 2 / 2)) * stdNormalPDF Mbound) =
          ∫ _x in t₁..mid, ((c - Real.exp (a * mid - a ^ 2 / 2)) * stdNormalPDF Mbound) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
      rw [hconst]
      refine intervalIntegral.integral_mono_on hm1.le
        (continuous_const.intervalIntegrable _ _)
        (hcont_diff.intervalIntegrable _ _) ?_
      intro x hx
      have hexp : c - Real.exp (a * mid - a ^ 2 / 2) ≤ c - Real.exp (a * x - a ^ 2 / 2) := by
        have := Real.exp_le_exp.mpr (show a * x - a ^ 2 / 2 ≤ a * mid - a ^ 2 / 2 by nlinarith [hx.2])
        linarith
      have hpdf : stdNormalPDF Mbound ≤ stdNormalPDF x := by
        refine stdNormalPDF_le_of_abs_le ?_
        rw [abs_of_nonneg hM_nonneg, abs_le]
        constructor
        · linarith [hx.1, neg_abs_le t₁, le_max_left |t₁| |mid|]
        · linarith [hx.2, le_abs_self mid, le_max_right |t₁| |mid|]
      exact mul_le_mul hexp hpdf (stdNormalPDF_nonneg _) (by linarith)
    have hright : 0 ≤ ∫ x in mid..t₂, (c - Real.exp (a * x - a ^ 2 / 2)) * stdNormalPDF x := by
      have h0 : (0 : ℝ) = ∫ _x in mid..t₂, (0 : ℝ) := by simp
      rw [h0]
      exact intervalIntegral.integral_mono_on hm2.le
        (continuous_const.intervalIntegrable _ _)
        (hcont_diff.intervalIntegrable _ _)
        (fun x hx => hnonneg x ⟨le_trans hm1.le hx.1, hx.2⟩)
    have htot : ∫ x in t₁..t₂, (c - Real.exp (a * x - a ^ 2 / 2)) * stdNormalPDF x =
        c * A - A' := by
      have hfun : (fun x : ℝ => (c - Real.exp (a * x - a ^ 2 / 2)) * stdNormalPDF x) =
          fun x => c * stdNormalPDF x - stdNormalPDF (x - a) := by
        funext x
        rw [stdNormalPDF_shift]
        ring
      have hint1 : IntervalIntegrable (fun x : ℝ => c * stdNormalPDF x) volume t₁ t₂ :=
        (continuous_const.mul continuous_stdNormalPDF).intervalIntegrable _ _
      have hint2 : IntervalIntegrable (fun x : ℝ => stdNormalPDF (x - a)) volume t₁ t₂ :=
        (continuous_stdNormalPDF.comp (continuous_id.sub continuous_const)).intervalIntegrable _ _
      rw [hfun, intervalIntegral.integral_sub hint1 hint2,
        intervalIntegral.integral_of_le hlt.le,
        intervalIntegral.integral_of_le hlt.le,
        integral_const_mul]
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hcont_diff.intervalIntegrable (μ := volume) t₁ mid)
      (hcont_diff.intervalIntegrable (μ := volume) mid t₂)
    have hpos_left : 0 < (mid - t₁) *
        ((c - Real.exp (a * mid - a ^ 2 / 2)) * stdNormalPDF Mbound) :=
      mul_pos (sub_pos.mpr hm1) (mul_pos hgap (stdNormalPDF_pos Mbound))
    linarith
  rw [hsplit1, hsplit2]
  nlinarith

/-- Strict antitonicity of `t ↦ Φ(t) / Φ(t - a)` for `a > 0`. -/
theorem stdNormalCDF_ratio_strictAnti {a : ℝ} (ha : 0 < a) :
    StrictAnti (fun t : ℝ => stdNormalCDF t / stdNormalCDF (t - a)) := by
  intro t₁ t₂ hlt
  have h1 : a - t₂ < a - t₁ := by linarith
  have hmono := stdNormalTail_ratio_strictMono ha h1
  have hrew : ∀ t : ℝ, stdNormalCDF t / stdNormalCDF (t - a) =
      stdNormalTail ((a - t) - a) / stdNormalTail (a - t) := by
    intro t
    rw [stdNormalCDF_eq_stdNormalTail_neg, stdNormalCDF_eq_stdNormalTail_neg]
    congr 2 <;> ring
  dsimp only at hmono ⊢
  rw [hrew t₁, hrew t₂]
  exact hmono

/-- The CDF ratio `Φ(t) / Φ(t - a)` diverges to `+∞` as `t → -∞` for `a > 0`. -/
theorem stdNormalCDF_ratio_tendsto_atBot {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ => stdNormalCDF t / stdNormalCDF (t - a)) atBot atTop := by
  have hrew : (fun t : ℝ => stdNormalCDF t / stdNormalCDF (t - a)) =
      (fun u : ℝ => stdNormalTail (u - a) / stdNormalTail u) ∘ (fun t : ℝ => a - t) := by
    funext t
    simp only [Function.comp_apply]
    rw [stdNormalCDF_eq_stdNormalTail_neg, stdNormalCDF_eq_stdNormalTail_neg]
    congr 2 <;> ring
  rw [hrew]
  have hsub : Tendsto (fun t : ℝ => a - t) atBot atTop := by
    rw [tendsto_atTop]
    intro b
    exact eventually_atBot.mpr ⟨a - b, fun t ht => by linarith⟩
  exact (stdNormalTail_ratio_tendsto_atTop ha).comp hsub

end GaussianFdrFnr
