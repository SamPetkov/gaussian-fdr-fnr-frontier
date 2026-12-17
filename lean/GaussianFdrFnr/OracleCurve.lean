import GaussianFdrFnr.Normal
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Model Parameters, Local FDR, and the Extended Oracle Threshold Curve

This module formalizes the parameter space, effective signal `a = μ / √(1 - ρ)`, local false
discovery rate `W(y)` (Section 4.1, eq. `eq:Wformula`), the extended threshold curve
`Γ_a = {(q_a(t), r_a(t)) : t ∈ ℝ ∪ {-∞, +∞}}` (Section 2, eqs. `eq:pt`--`eq:endpoints`),
the curve monotonicity/continuity/compactness assertions of Proposition 8.2 (`prop:geometry`),
and the uniform parameter-box tail bounds of Lemma 7.5(i) (`lem:param-continuity`).
-/

namespace GaussianFdrFnr

open Filter

/-- Parameters `(π₁, a) ∈ (0, 1) × (0, ∞)` governing an independent Gaussian threshold curve. -/
structure CurveParams where
  pi1 : ℝ
  a : ℝ
  hpi1_pos : 0 < pi1
  hpi1_lt_one : pi1 < 1
  ha_pos : 0 < a

namespace CurveParams

/-- Null prior weight `π₀ = 1 - π₁`. -/
def pi0 (c : CurveParams) : ℝ := 1 - c.pi1

theorem pi0_pos (c : CurveParams) : 0 < c.pi0 := by
  unfold pi0; linarith [c.hpi1_lt_one]

theorem pi0_lt_one (c : CurveParams) : c.pi0 < 1 := by
  unfold pi0; linarith [c.hpi1_pos]

theorem pi0_add_pi1 (c : CurveParams) : c.pi0 + c.pi1 = 1 := by
  unfold pi0; ring

end CurveParams

/-- Parameters `(π₁, μ, ρ) ∈ (0, 1) × (0, ∞) × (0, 1)` of the one-factor Gaussian model. -/
structure ModelParams where
  pi1 : ℝ
  mu : ℝ
  rho : ℝ
  hpi1_pos : 0 < pi1
  hpi1_lt_one : pi1 < 1
  hmu_pos : 0 < mu
  hrho_pos : 0 < rho
  hrho_lt_one : rho < 1

namespace ModelParams

/-- Null prior weight `π₀ = 1 - π₁`. -/
def pi0 (p : ModelParams) : ℝ := 1 - p.pi1

theorem pi0_pos (p : ModelParams) : 0 < p.pi0 := by
  unfold pi0; linarith [p.hpi1_lt_one]

theorem pi0_lt_one (p : ModelParams) : p.pi0 < 1 := by
  unfold pi0; linarith [p.hpi1_pos]

theorem pi0_add_pi1 (p : ModelParams) : p.pi0 + p.pi1 = 1 := by
  unfold pi0; ring

theorem one_sub_rho_pos (p : ModelParams) : 0 < 1 - p.rho := by
  linarith [p.hrho_lt_one]

/-- Effective signal `a = μ / √(1 - ρ)` (eq. `eq:a`). -/
noncomputable def effSignal (p : ModelParams) : ℝ :=
  p.mu / Real.sqrt (1 - p.rho)

theorem effSignal_pos (p : ModelParams) : 0 < p.effSignal := by
  unfold effSignal
  have h1 : 0 < 1 - p.rho := p.one_sub_rho_pos
  have hmu : 0 < p.mu := p.hmu_pos
  positivity

theorem effSignal_sq (p : ModelParams) : p.effSignal ^ 2 = p.mu ^ 2 / (1 - p.rho) := by
  unfold effSignal
  rw [div_pow, Real.sq_sqrt p.one_sub_rho_pos.le]

/-- Induced independent-model curve parameters `(π₁, a)`. -/
noncomputable def toCurve (p : ModelParams) : CurveParams where
  pi1 := p.pi1
  a := p.effSignal
  hpi1_pos := p.hpi1_pos
  hpi1_lt_one := p.hpi1_lt_one
  ha_pos := p.effSignal_pos

@[simp]
theorem toCurve_pi1 (p : ModelParams) : p.toCurve.pi1 = p.pi1 := rfl

@[simp]
theorem toCurve_pi0 (p : ModelParams) : p.toCurve.pi0 = p.pi0 := rfl

@[simp]
theorem toCurve_a (p : ModelParams) : p.toCurve.a = p.effSignal := rfl

end ModelParams

/-- Extended real threshold `t ∈ ℝ ∪ {-∞, +∞}` (`negInf` = reject all, `posInf` = reject none). -/
inductive ExtThreshold where
  | negInf
  | finite (t : ℝ)
  | posInf

noncomputable instance : DecidableEq ExtThreshold := Classical.decEq _

/-- Local false discovery rate `W(y) = [1 + (π₁ / π₀) exp(a y - a² / 2)]⁻¹` (eq. `eq:Wformula`). -/
noncomputable def localFdr (c : CurveParams) (y : ℝ) : ℝ :=
  (1 + (c.pi1 / c.pi0) * Real.exp (c.a * y - c.a ^ 2 / 2))⁻¹

theorem localFdr_eq_bayes_ratio (c : CurveParams) (y : ℝ) :
    localFdr c y =
      (c.pi0 * stdNormalPDF y) /
        (c.pi0 * stdNormalPDF y + c.pi1 * stdNormalPDF (y - c.a)) := by
  unfold localFdr
  rw [stdNormalPDF_shift]
  have hpi0 : c.pi0 ≠ 0 := c.pi0_pos.ne'
  have hpdf : stdNormalPDF y ≠ 0 := (stdNormalPDF_pos y).ne'
  have hden1 : 0 < 1 + (c.pi1 / c.pi0) * Real.exp (c.a * y - c.a ^ 2 / 2) := by
    have h1 := c.hpi1_pos
    have h0 := c.pi0_pos
    positivity
  have hden2 : 0 < c.pi0 * stdNormalPDF y +
      c.pi1 * (stdNormalPDF y * Real.exp (c.a * y - c.a ^ 2 / 2)) := by
    have h1 := c.hpi1_pos
    have h0 := c.pi0_pos
    have hp := stdNormalPDF_pos y
    positivity
  field_simp [hpi0, hpdf, hden1.ne', hden2.ne']

theorem localFdr_pos (c : CurveParams) (y : ℝ) : 0 < localFdr c y := by
  unfold localFdr
  have h1 := c.hpi1_pos
  have h0 := c.pi0_pos
  positivity

theorem localFdr_lt_one (c : CurveParams) (y : ℝ) : localFdr c y < 1 := by
  unfold localFdr
  have hterm : 0 < (c.pi1 / c.pi0) * Real.exp (c.a * y - c.a ^ 2 / 2) := by
    have h1 := c.hpi1_pos
    have h0 := c.pi0_pos
    positivity
  exact inv_lt_one_of_one_lt₀ (by linarith)

theorem localFdr_strictAnti (c : CurveParams) : StrictAnti (localFdr c) := by
  intro y₁ y₂ hlt
  unfold localFdr
  have h1 : 0 < c.pi1 / c.pi0 := div_pos c.hpi1_pos c.pi0_pos
  have hexp : Real.exp (c.a * y₁ - c.a ^ 2 / 2) < Real.exp (c.a * y₂ - c.a ^ 2 / 2) :=
    Real.exp_lt_exp.mpr (by nlinarith [c.ha_pos])
  have hden : 0 < 1 + (c.pi1 / c.pi0) * Real.exp (c.a * y₁ - c.a ^ 2 / 2) := by positivity
  exact inv_strictAnti₀ hden (by nlinarith)

theorem continuous_localFdr (c : CurveParams) : Continuous (localFdr c) := by
  unfold localFdr
  have hden : ∀ y : ℝ, 1 + (c.pi1 / c.pi0) * Real.exp (c.a * y - c.a ^ 2 / 2) ≠ 0 := by
    intro y
    have h1 := c.hpi1_pos
    have h0 := c.pi0_pos
    positivity
  exact (continuous_const.add (continuous_const.mul
    (Real.continuous_exp.comp ((continuous_const.mul continuous_id).sub continuous_const)))).inv₀
    hden

/-- Bijectivity of `y ↦ W(y)` from `ℝ` onto `(0, 1)`. -/
theorem existsUnique_localFdr_eq (c : CurveParams) {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) :
    ∃! y : ℝ, localFdr c y = w := by
  set arg : ℝ := (c.pi0 / c.pi1) * ((1 - w) / w)
  have harg_pos : 0 < arg := by
    have h0 := c.pi0_pos
    have h1 := c.hpi1_pos
    have h1w : 0 < 1 - w := sub_pos.mpr hw1
    positivity
  refine ⟨c.a / 2 + Real.log arg / c.a, ?_, ?_⟩
  · dsimp only
    unfold localFdr
    have ha_ne : c.a ≠ 0 := c.ha_pos.ne'
    have harg_eq : c.a * (c.a / 2 + Real.log arg / c.a) - c.a ^ 2 / 2 = Real.log arg := by
      field_simp [ha_ne]
      ring
    rw [harg_eq, Real.exp_log harg_pos]
    dsimp [arg]
    have h0 := c.pi0_pos.ne'
    have h1 := c.hpi1_pos.ne'
    have hw_ne := hw0.ne'
    have hinv : 1 + c.pi1 / c.pi0 * (c.pi0 / c.pi1 * ((1 - w) / w)) = w⁻¹ := by
      field_simp [h0, h1, hw_ne]
      ring
    rw [hinv, inv_inv]
  · intro y hy
    have heq : localFdr c y = localFdr c (c.a / 2 + Real.log arg / c.a) := by
      rw [hy]
      unfold localFdr
      have ha_ne : c.a ≠ 0 := c.ha_pos.ne'
      have harg_eq : c.a * (c.a / 2 + Real.log arg / c.a) - c.a ^ 2 / 2 = Real.log arg := by
        field_simp [ha_ne]
        ring
      rw [harg_eq, Real.exp_log harg_pos]
      dsimp [arg]
      have h0 := c.pi0_pos.ne'
      have h1 := c.hpi1_pos.ne'
      have hw_ne := hw0.ne'
      have hinv : 1 + c.pi1 / c.pi0 * (c.pi0 / c.pi1 * ((1 - w) / w)) = w⁻¹ := by
        field_simp [h0, h1, hw_ne]
        ring
      rw [hinv, inv_inv]
    exact (localFdr_strictAnti c).injective heq

/-- Marginal rejection probability `p_t = π₀ Φ̄(t) + π₁ Φ̄(t - a)` (eq. `eq:pt`). -/
noncomputable def rejProb (c : CurveParams) (t : ℝ) : ℝ :=
  c.pi0 * stdNormalTail t + c.pi1 * stdNormalTail (t - c.a)

/-- Marginal nonrejection probability `s_t = π₀ Φ(t) + π₁ Φ(t - a)` (eq. `eq:st`). -/
noncomputable def accProb (c : CurveParams) (t : ℝ) : ℝ :=
  c.pi0 * stdNormalCDF t + c.pi1 * stdNormalCDF (t - c.a)

/-- Oracle threshold FDR `q_a(t) = π₀ Φ̄(t) / p_t` (eq. `eq:qt`). -/
noncomputable def oracleFdr (c : CurveParams) (t : ℝ) : ℝ :=
  c.pi0 * stdNormalTail t / rejProb c t

/-- Oracle threshold FNR `r_a(t) = π₁ Φ(t - a) / s_t` (eq. `eq:rt`). -/
noncomputable def oracleFnr (c : CurveParams) (t : ℝ) : ℝ :=
  c.pi1 * stdNormalCDF (t - c.a) / accProb c t

theorem rejProb_add_accProb (c : CurveParams) (t : ℝ) :
    rejProb c t + accProb c t = 1 := by
  unfold rejProb accProb
  have h1 := stdNormalCDF_add_stdNormalTail t
  have h2 := stdNormalCDF_add_stdNormalTail (t - c.a)
  have h3 := c.pi0_add_pi1
  calc c.pi0 * stdNormalTail t + c.pi1 * stdNormalTail (t - c.a) +
        (c.pi0 * stdNormalCDF t + c.pi1 * stdNormalCDF (t - c.a))
      = c.pi0 * (stdNormalCDF t + stdNormalTail t) +
          c.pi1 * (stdNormalCDF (t - c.a) + stdNormalTail (t - c.a)) := by ring
    _ = c.pi0 * 1 + c.pi1 * 1 := by rw [h1, h2]
    _ = 1 := by linarith

theorem accProb_eq_one_sub_rejProb (c : CurveParams) (t : ℝ) :
    accProb c t = 1 - rejProb c t := by
  linarith [rejProb_add_accProb c t]

theorem rejProb_pos (c : CurveParams) (t : ℝ) : 0 < rejProb c t := by
  unfold rejProb
  have h0 := c.pi0_pos
  have h1 := c.hpi1_pos
  have ht1 := stdNormalTail_pos t
  have ht2 := stdNormalTail_pos (t - c.a)
  positivity

theorem accProb_pos (c : CurveParams) (t : ℝ) : 0 < accProb c t := by
  unfold accProb
  have h0 := c.pi0_pos
  have h1 := c.hpi1_pos
  have ht1 := stdNormalCDF_pos t
  have ht2 := stdNormalCDF_pos (t - c.a)
  positivity

theorem rejProb_lt_one (c : CurveParams) (t : ℝ) : rejProb c t < 1 := by
  linarith [rejProb_add_accProb c t, accProb_pos c t]

theorem accProb_lt_one (c : CurveParams) (t : ℝ) : accProb c t < 1 := by
  linarith [rejProb_add_accProb c t, rejProb_pos c t]

theorem rejProb_strictAnti (c : CurveParams) : StrictAnti (rejProb c) := by
  intro t₁ t₂ hlt
  unfold rejProb
  have h1 := stdNormalTail_strictAnti hlt
  have h2 := stdNormalTail_strictAnti (show t₁ - c.a < t₂ - c.a by linarith)
  nlinarith [c.pi0_pos, c.hpi1_pos]

theorem accProb_strictMono (c : CurveParams) : StrictMono (accProb c) := by
  intro t₁ t₂ hlt
  rw [accProb_eq_one_sub_rejProb, accProb_eq_one_sub_rejProb]
  linarith [rejProb_strictAnti c hlt]

theorem continuous_rejProb (c : CurveParams) : Continuous (rejProb c) := by
  unfold rejProb
  exact (continuous_const.mul continuous_stdNormalTail).add
    (continuous_const.mul (continuous_stdNormalTail.comp (continuous_id.sub continuous_const)))

theorem continuous_accProb (c : CurveParams) : Continuous (accProb c) := by
  have heq : accProb c = fun t => 1 - rejProb c t := funext (accProb_eq_one_sub_rejProb c)
  rw [heq]
  exact continuous_const.sub (continuous_rejProb c)

theorem rejProb_tendsto_atTop (c : CurveParams) : Tendsto (rejProb c) atTop (nhds 0) := by
  unfold rejProb
  have hshift : Tendsto (fun t : ℝ => t - c.a) atTop atTop := by
    rw [tendsto_atTop]
    intro b
    exact eventually_atTop.mpr ⟨b + c.a, fun t ht => by linarith⟩
  have h1 : Tendsto (fun t : ℝ => c.pi0 * stdNormalTail t) atTop (nhds (c.pi0 * 0)) :=
    (tendsto_const_nhds : Tendsto (fun _ : ℝ => c.pi0) atTop (nhds c.pi0)).mul
      stdNormalTail_tendsto_atTop
  have h2 : Tendsto (fun t : ℝ => c.pi1 * stdNormalTail (t - c.a)) atTop (nhds (c.pi1 * 0)) :=
    (tendsto_const_nhds : Tendsto (fun _ : ℝ => c.pi1) atTop (nhds c.pi1)).mul
      (stdNormalTail_tendsto_atTop.comp hshift)
  have hsum := h1.add h2
  simpa using hsum

theorem rejProb_tendsto_atBot (c : CurveParams) : Tendsto (rejProb c) atBot (nhds 1) := by
  unfold rejProb
  have hshift : Tendsto (fun t : ℝ => t - c.a) atBot atBot := by
    rw [tendsto_atBot]
    intro b
    exact eventually_atBot.mpr ⟨b + c.a, fun t ht => by linarith⟩
  have h1 : Tendsto (fun t : ℝ => c.pi0 * stdNormalTail t) atBot (nhds (c.pi0 * 1)) :=
    (tendsto_const_nhds : Tendsto (fun _ : ℝ => c.pi0) atBot (nhds c.pi0)).mul
      stdNormalTail_tendsto_atBot
  have h2 : Tendsto (fun t : ℝ => c.pi1 * stdNormalTail (t - c.a)) atBot (nhds (c.pi1 * 1)) :=
    (tendsto_const_nhds : Tendsto (fun _ : ℝ => c.pi1) atBot (nhds c.pi1)).mul
      (stdNormalTail_tendsto_atBot.comp hshift)
  have hsum := h1.add h2
  have hval : c.pi0 * 1 + c.pi1 * 1 = 1 := by linarith [c.pi0_add_pi1]
  rw [hval] at hsum
  exact hsum

theorem accProb_tendsto_atTop (c : CurveParams) : Tendsto (accProb c) atTop (nhds 1) := by
  have h : Tendsto (fun t : ℝ => 1 - rejProb c t) atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub (rejProb_tendsto_atTop c)
  have heq : (fun t : ℝ => 1 - rejProb c t) = accProb c :=
    funext (fun t => (accProb_eq_one_sub_rejProb c t).symm)
  rw [heq, sub_zero] at h
  exact h

theorem accProb_tendsto_atBot (c : CurveParams) : Tendsto (accProb c) atBot (nhds 0) := by
  have h : Tendsto (fun t : ℝ => 1 - rejProb c t) atBot (nhds (1 - 1)) :=
    tendsto_const_nhds.sub (rejProb_tendsto_atBot c)
  have heq : (fun t : ℝ => 1 - rejProb c t) = accProb c :=
    funext (fun t => (accProb_eq_one_sub_rejProb c t).symm)
  rw [heq, sub_self] at h
  exact h

/-- For every `m ∈ (0, 1)`, there is a unique threshold `t ∈ ℝ` with `p_t = m`. -/
theorem existsUnique_rejProb_eq (c : CurveParams) {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) :
    ∃! t : ℝ, rejProb c t = m := by
  have h1m_pos : 0 < 1 - m := sub_pos.mpr hm1
  obtain ⟨T₁, hT₁⟩ := (tendsto_atBot_nhds_iff.mp (accProb_tendsto_atBot c)) (1 - m) h1m_pos
  obtain ⟨T₂, hT₂⟩ := (Metric.tendsto_atTop.mp (accProb_tendsto_atTop c)) m hm0
  set lo : ℝ := min T₁ T₂
  set hi : ℝ := max T₁ T₂
  have hlohi : lo ≤ hi := le_trans (min_le_left _ _) (le_max_left _ _)
  have hlo : accProb c lo ≤ 1 - m := by
    have hd := hT₁ lo (min_le_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (accProb_pos c lo).le] at hd
    exact hd.le
  have hhi : 1 - m ≤ accProb c hi := by
    have hd := hT₂ hi (le_max_right _ _)
    rw [Real.dist_eq, abs_lt] at hd
    linarith
  have hmem : 1 - m ∈ Set.Icc (accProb c lo) (accProb c hi) := ⟨hlo, hhi⟩
  have hivt := intermediate_value_Icc hlohi (continuous_accProb c).continuousOn hmem
  obtain ⟨t, _, ht⟩ := hivt
  refine ⟨t, by linarith [rejProb_add_accProb c t], fun t' ht' => ?_⟩
  exact (rejProb_strictAnti c).injective (by linarith [rejProb_add_accProb c t])

theorem oracleFdr_eq_inv_one_add (c : CurveParams) (t : ℝ) :
    oracleFdr c t =
      (1 + (c.pi1 / c.pi0) * (stdNormalTail (t - c.a) / stdNormalTail t))⁻¹ := by
  unfold oracleFdr rejProb
  have hpi0 : c.pi0 ≠ 0 := c.pi0_pos.ne'
  have ht : stdNormalTail t ≠ 0 := (stdNormalTail_pos t).ne'
  have hp : c.pi0 * stdNormalTail t + c.pi1 * stdNormalTail (t - c.a) ≠ 0 :=
    (rejProb_pos c t).ne'
  have hden : 1 + c.pi1 / c.pi0 * (stdNormalTail (t - c.a) / stdNormalTail t) ≠ 0 := by
    have h0 := c.pi0_pos
    have h1 := c.hpi1_pos
    have ht1 := stdNormalTail_pos t
    have ht2 := stdNormalTail_pos (t - c.a)
    positivity
  field_simp [hpi0, ht, hp, hden]

theorem oracleFnr_eq_inv_one_add (c : CurveParams) (t : ℝ) :
    oracleFnr c t =
      (1 + (c.pi0 / c.pi1) * (stdNormalCDF t / stdNormalCDF (t - c.a)))⁻¹ := by
  unfold oracleFnr accProb
  have hpi1 : c.pi1 ≠ 0 := c.hpi1_pos.ne'
  have ht : stdNormalCDF (t - c.a) ≠ 0 := (stdNormalCDF_pos (t - c.a)).ne'
  have h1 : 1 + c.pi0 / c.pi1 * (stdNormalCDF t / stdNormalCDF (t - c.a)) =
      (c.pi0 * stdNormalCDF t + c.pi1 * stdNormalCDF (t - c.a)) /
        (c.pi1 * stdNormalCDF (t - c.a)) := by
    rw [eq_div_iff (mul_ne_zero hpi1 ht)]
    calc (1 + c.pi0 / c.pi1 * (stdNormalCDF t / stdNormalCDF (t - c.a))) *
          (c.pi1 * stdNormalCDF (t - c.a))
        = c.pi1 * stdNormalCDF (t - c.a) +
            (c.pi0 / c.pi1 * c.pi1) *
              (stdNormalCDF t / stdNormalCDF (t - c.a) * stdNormalCDF (t - c.a)) := by ring
      _ = c.pi1 * stdNormalCDF (t - c.a) + c.pi0 * stdNormalCDF t := by
            rw [div_mul_cancel₀ _ hpi1, div_mul_cancel₀ _ ht]
      _ = c.pi0 * stdNormalCDF t + c.pi1 * stdNormalCDF (t - c.a) := by ring
  rw [h1, inv_div]

theorem oracleFdr_pos (c : CurveParams) (t : ℝ) : 0 < oracleFdr c t :=
  div_pos (mul_pos c.pi0_pos (stdNormalTail_pos t)) (rejProb_pos c t)

theorem oracleFdr_lt_pi0 (c : CurveParams) (t : ℝ) : oracleFdr c t < c.pi0 := by
  unfold oracleFdr
  rw [div_lt_iff₀ (rejProb_pos c t)]
  unfold rejProb
  have hgt : stdNormalTail t < stdNormalTail (t - c.a) :=
    stdNormalTail_strictAnti (by linarith [c.ha_pos])
  have hsum := c.pi0_add_pi1
  have hstep : stdNormalTail t < c.pi0 * stdNormalTail t + c.pi1 * stdNormalTail (t - c.a) := by
    have h0 : stdNormalTail t = c.pi0 * stdNormalTail t + c.pi1 * stdNormalTail t := by
      calc stdNormalTail t = (c.pi0 + c.pi1) * stdNormalTail t := by rw [hsum, one_mul]
        _ = c.pi0 * stdNormalTail t + c.pi1 * stdNormalTail t := by ring
    nlinarith [c.hpi1_pos]
  exact mul_lt_mul_of_pos_left hstep c.pi0_pos

theorem oracleFnr_pos (c : CurveParams) (t : ℝ) : 0 < oracleFnr c t :=
  div_pos (mul_pos c.hpi1_pos (stdNormalCDF_pos (t - c.a))) (accProb_pos c t)

theorem oracleFnr_lt_pi1 (c : CurveParams) (t : ℝ) : oracleFnr c t < c.pi1 := by
  unfold oracleFnr
  rw [div_lt_iff₀ (accProb_pos c t)]
  unfold accProb
  have hgt : stdNormalCDF (t - c.a) < stdNormalCDF t :=
    stdNormalCDF_strictMono (by linarith [c.ha_pos])
  have hsum := c.pi0_add_pi1
  have hstep : stdNormalCDF (t - c.a) <
      c.pi0 * stdNormalCDF t + c.pi1 * stdNormalCDF (t - c.a) := by
    have h0 : stdNormalCDF (t - c.a) =
        c.pi0 * stdNormalCDF (t - c.a) + c.pi1 * stdNormalCDF (t - c.a) := by
      calc stdNormalCDF (t - c.a) = (c.pi0 + c.pi1) * stdNormalCDF (t - c.a) := by
            rw [hsum, one_mul]
        _ = c.pi0 * stdNormalCDF (t - c.a) + c.pi1 * stdNormalCDF (t - c.a) := by ring
    nlinarith [c.pi0_pos]
  exact mul_lt_mul_of_pos_left hstep c.hpi1_pos

/-- Proposition 8.2: `t ↦ q_a(t)` is strictly decreasing on `ℝ`. -/
theorem oracleFdr_strictAnti (c : CurveParams) : StrictAnti (oracleFdr c) := by
  intro t₁ t₂ hlt
  rw [oracleFdr_eq_inv_one_add, oracleFdr_eq_inv_one_add]
  have hratio := stdNormalTail_ratio_strictMono c.ha_pos hlt
  have hcoeff : 0 < c.pi1 / c.pi0 := div_pos c.hpi1_pos c.pi0_pos
  have hden : 0 < 1 + (c.pi1 / c.pi0) * (stdNormalTail (t₁ - c.a) / stdNormalTail t₁) := by
    have ht1 := stdNormalTail_pos t₁
    have ht2 := stdNormalTail_pos (t₁ - c.a)
    positivity
  exact inv_strictAnti₀ hden (by nlinarith)

/-- Proposition 8.2: `t ↦ r_a(t)` is strictly increasing on `ℝ`. -/
theorem oracleFnr_strictMono (c : CurveParams) : StrictMono (oracleFnr c) := by
  intro t₁ t₂ hlt
  rw [oracleFnr_eq_inv_one_add, oracleFnr_eq_inv_one_add]
  have hratio := stdNormalCDF_ratio_strictAnti c.ha_pos hlt
  have hcoeff : 0 < c.pi0 / c.pi1 := div_pos c.pi0_pos c.hpi1_pos
  have hden : 0 < 1 + (c.pi0 / c.pi1) * (stdNormalCDF t₂ / stdNormalCDF (t₂ - c.a)) := by
    have ht1 := stdNormalCDF_pos t₂
    have ht2 := stdNormalCDF_pos (t₂ - c.a)
    positivity
  exact inv_strictAnti₀ hden (by nlinarith)

theorem continuous_oracleFdr (c : CurveParams) : Continuous (oracleFdr c) := by
  unfold oracleFdr
  exact (continuous_const.mul continuous_stdNormalTail).div (continuous_rejProb c)
    (fun t => (rejProb_pos c t).ne')

theorem continuous_oracleFnr (c : CurveParams) : Continuous (oracleFnr c) := by
  unfold oracleFnr
  exact (continuous_const.mul
    (continuous_stdNormalCDF.comp (continuous_id.sub continuous_const))).div
    (continuous_accProb c) (fun t => (accProb_pos c t).ne')

theorem oracleFdr_tendsto_atTop (c : CurveParams) : Tendsto (oracleFdr c) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hcoeff : 0 < c.pi1 / c.pi0 := div_pos c.hpi1_pos c.pi0_pos
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    ((tendsto_atTop.mp (stdNormalTail_ratio_tendsto_atTop c.ha_pos)) ((1 / ε + 1) / (c.pi1 / c.pi0)))
  refine ⟨T, fun t ht => ?_⟩
  have hrat := hT t ht
  have hmul : 1 / ε + 1 ≤ (c.pi1 / c.pi0) * (stdNormalTail (t - c.a) / stdNormalTail t) := by
    have := (div_le_iff₀ hcoeff).mp hrat
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (oracleFdr_pos c t).le, oracleFdr_eq_inv_one_add]
  have hden : 1 / ε < 1 + (c.pi1 / c.pi0) * (stdNormalTail (t - c.a) / stdNormalTail t) := by
    linarith
  have hinv_pos : 0 < 1 / ε := one_div_pos.mpr hε
  calc (1 + (c.pi1 / c.pi0) * (stdNormalTail (t - c.a) / stdNormalTail t))⁻¹
      < (1 / ε)⁻¹ := inv_strictAnti₀ hinv_pos hden
    _ = ε := by field_simp [hε.ne']

theorem oracleFdr_tendsto_atBot (c : CurveParams) : Tendsto (oracleFdr c) atBot (nhds c.pi0) := by
  unfold oracleFdr
  have hnum : Tendsto (fun t : ℝ => c.pi0 * stdNormalTail t) atBot (nhds (c.pi0 * 1)) :=
    tendsto_const_nhds.mul stdNormalTail_tendsto_atBot
  have hdiv : Tendsto (fun t : ℝ => c.pi0 * stdNormalTail t / rejProb c t)
      atBot (nhds (c.pi0 * 1 / 1)) :=
    hnum.div (rejProb_tendsto_atBot c) one_ne_zero
  simpa using hdiv

theorem oracleFnr_tendsto_atTop (c : CurveParams) : Tendsto (oracleFnr c) atTop (nhds c.pi1) := by
  unfold oracleFnr
  have hshift : Tendsto (fun t : ℝ => t - c.a) atTop atTop := by
    rw [tendsto_atTop]
    intro b
    exact eventually_atTop.mpr ⟨b + c.a, fun t ht => by linarith⟩
  have hnum : Tendsto (fun t : ℝ => c.pi1 * stdNormalCDF (t - c.a)) atTop (nhds (c.pi1 * 1)) :=
    tendsto_const_nhds.mul (stdNormalCDF_tendsto_atTop.comp hshift)
  have hdiv : Tendsto (fun t : ℝ => c.pi1 * stdNormalCDF (t - c.a) / accProb c t)
      atTop (nhds (c.pi1 * 1 / 1)) :=
    hnum.div (accProb_tendsto_atTop c) one_ne_zero
  simpa using hdiv

theorem oracleFnr_tendsto_atBot (c : CurveParams) : Tendsto (oracleFnr c) atBot (nhds 0) := by
  rw [tendsto_atBot_nhds_iff]
  intro ε hε
  have hcoeff : 0 < c.pi0 / c.pi1 := div_pos c.pi0_pos c.hpi1_pos
  obtain ⟨T, hT⟩ := eventually_atBot.mp
    ((tendsto_atTop.mp (stdNormalCDF_ratio_tendsto_atBot c.ha_pos)) ((1 / ε + 1) / (c.pi0 / c.pi1)))
  refine ⟨T, fun t ht => ?_⟩
  have hrat := hT t ht
  have hmul : 1 / ε + 1 ≤ (c.pi0 / c.pi1) * (stdNormalCDF t / stdNormalCDF (t - c.a)) := by
    have := (div_le_iff₀ hcoeff).mp hrat
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (oracleFnr_pos c t).le, oracleFnr_eq_inv_one_add]
  have hden : 1 / ε < 1 + (c.pi0 / c.pi1) * (stdNormalCDF t / stdNormalCDF (t - c.a)) := by
    linarith
  have hinv_pos : 0 < 1 / ε := one_div_pos.mpr hε
  calc (1 + (c.pi0 / c.pi1) * (stdNormalCDF t / stdNormalCDF (t - c.a)))⁻¹
      < (1 / ε)⁻¹ := inv_strictAnti₀ hinv_pos hden
    _ = ε := by field_simp [hε.ne']

/-- Extended marginal rejection probability `p_t` on `ℝ ∪ {-∞, +∞}`. -/
noncomputable def extRejProb (c : CurveParams) : ExtThreshold → ℝ
  | .negInf => 1
  | .finite t => rejProb c t
  | .posInf => 0

/-- Extended marginal nonrejection probability `s_t` on `ℝ ∪ {-∞, +∞}`. -/
noncomputable def extAccProb (c : CurveParams) : ExtThreshold → ℝ
  | .negInf => 0
  | .finite t => accProb c t
  | .posInf => 1

/-- Extended oracle FDR `q_a(t)` on `ℝ ∪ {-∞, +∞}` (eq. `eq:endpoints`). -/
noncomputable def extOracleFdr (c : CurveParams) : ExtThreshold → ℝ
  | .negInf => c.pi0
  | .finite t => oracleFdr c t
  | .posInf => 0

/-- Extended oracle FNR `r_a(t)` on `ℝ ∪ {-∞, +∞}` (eq. `eq:endpoints`). -/
noncomputable def extOracleFnr (c : CurveParams) : ExtThreshold → ℝ
  | .negInf => 0
  | .finite t => oracleFnr c t
  | .posInf => c.pi1

/-- A point `(q_a(t), r_a(t))` on the extended threshold curve `Γ_a`. -/
noncomputable def thresholdPoint (c : CurveParams) (t : ExtThreshold) : ℝ × ℝ :=
  (extOracleFdr c t, extOracleFnr c t)

/-- The extended threshold curve `Γ_a = {(q_a(t), r_a(t)) : t ∈ ℝ ∪ {-∞, +∞}}` (Definition 2.1). -/
def thresholdCurve (c : CurveParams) : Set (ℝ × ℝ) :=
  Set.range (thresholdPoint c)

theorem extOracleFdr_bounds (c : CurveParams) (t : ExtThreshold) :
    0 ≤ extOracleFdr c t ∧ extOracleFdr c t ≤ c.pi0 := by
  cases t with
  | negInf => exact ⟨c.pi0_pos.le, le_rfl⟩
  | finite x => exact ⟨(oracleFdr_pos c x).le, (oracleFdr_lt_pi0 c x).le⟩
  | posInf => exact ⟨le_rfl, c.pi0_pos.le⟩

theorem extOracleFnr_bounds (c : CurveParams) (t : ExtThreshold) :
    0 ≤ extOracleFnr c t ∧ extOracleFnr c t ≤ c.pi1 := by
  cases t with
  | negInf => exact ⟨le_rfl, c.hpi1_pos.le⟩
  | finite x => exact ⟨(oracleFnr_pos c x).le, (oracleFnr_lt_pi1 c x).le⟩
  | posInf => exact ⟨c.hpi1_pos.le, le_rfl⟩

theorem extOracleFdr_eq_zero_iff (c : CurveParams) (t : ExtThreshold) :
    extOracleFdr c t = 0 ↔ t = .posInf := by
  cases t with
  | negInf => simp [extOracleFdr, c.pi0_pos.ne']
  | finite x => simp [extOracleFdr, (oracleFdr_pos c x).ne']
  | posInf => simp [extOracleFdr]

theorem extOracleFnr_eq_zero_iff (c : CurveParams) (t : ExtThreshold) :
    extOracleFnr c t = 0 ↔ t = .negInf := by
  cases t with
  | negInf => simp [extOracleFnr]
  | finite x => simp [extOracleFnr, (oracleFnr_pos c x).ne']
  | posInf => simp [extOracleFnr, c.hpi1_pos.ne']

/-- Continuous parameterization of `Γ_a` over `[-1, 1]` via `t(s) = s / (1 - s²)`. -/
noncomputable def curveParam (c : CurveParams) (s : ℝ) : ℝ × ℝ :=
  if s ≤ -1 then (c.pi0, 0)
  else if 1 ≤ s then (0, c.pi1)
  else (oracleFdr c (s / (1 - s ^ 2)), oracleFnr c (s / (1 - s ^ 2)))

theorem curveParam_image_eq (c : CurveParams) :
    curveParam c '' Set.Icc (-1 : ℝ) 1 = thresholdCurve c := by
  ext z
  simp only [Set.mem_image, Set.mem_Icc, thresholdCurve, Set.mem_range]
  constructor
  · rintro ⟨s, ⟨hs1, hs2⟩, rfl⟩
    unfold curveParam
    by_cases hle : s ≤ -1
    · refine ⟨.negInf, ?_⟩
      simp [hle, thresholdPoint, extOracleFdr, extOracleFnr]
    · by_cases hge : 1 ≤ s
      · refine ⟨.posInf, ?_⟩
        simp [hle, hge, thresholdPoint, extOracleFdr, extOracleFnr]
      · refine ⟨.finite (s / (1 - s ^ 2)), ?_⟩
        simp [hle, hge, thresholdPoint, extOracleFdr, extOracleFnr]
  · rintro ⟨t, rfl⟩
    cases t with
    | negInf =>
      refine ⟨-1, ⟨le_rfl, by norm_num⟩, ?_⟩
      simp [curveParam, thresholdPoint, extOracleFdr, extOracleFnr]
    | posInf =>
      refine ⟨1, ⟨by norm_num, le_rfl⟩, ?_⟩
      simp [curveParam, thresholdPoint, extOracleFdr, extOracleFnr]
    | finite x =>
      set D : ℝ := 1 + Real.sqrt (1 + 4 * x ^ 2)
      set s : ℝ := 2 * x / D
      have hrad : 0 ≤ 1 + 4 * x ^ 2 := by positivity
      have hsqrt_ge : 1 ≤ Real.sqrt (1 + 4 * x ^ 2) :=
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (1 + 4 * x ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x])
      have hD_pos : 0 < D := by dsimp [D]; linarith
      have hD_sq : D ^ 2 = 2 * D + 4 * x ^ 2 := by
        dsimp [D]
        have hsq := Real.sq_sqrt hrad
        nlinarith
      have h1ms2 : 1 - s ^ 2 = 2 / D := by
        dsimp [s]
        have hD_ne : D ≠ 0 := hD_pos.ne'
        field_simp [hD_ne]
        linarith
      have h1ms2_pos : 0 < 1 - s ^ 2 := by rw [h1ms2]; positivity
      have hs_sq_lt : s ^ 2 < 1 := by linarith
      have hs_abs : |s| < 1 := by
        have h1 : |s| ^ 2 < 1 ^ 2 := by simpa [sq_abs] using hs_sq_lt
        nlinarith [abs_nonneg s]
      have hs_bounds := abs_lt.mp hs_abs
      have hdiv_eq : s / (1 - s ^ 2) = x := by
        rw [h1ms2]
        dsimp [s]
        have hD_ne : D ≠ 0 := hD_pos.ne'
        field_simp [hD_ne]
      refine ⟨s, ⟨hs_bounds.1.le, hs_bounds.2.le⟩, ?_⟩
      unfold curveParam
      have h1 : ¬ (s ≤ -1) := not_le.mpr hs_bounds.1
      have h2 : ¬ (1 ≤ s) := not_le.mpr hs_bounds.2
      simp only [h1, h2, ↓reduceIte, hdiv_eq, thresholdPoint, extOracleFdr, extOracleFnr]

theorem continuousOn_curveParam (c : CurveParams) :
    ContinuousOn (curveParam c) (Set.Icc (-1 : ℝ) 1) := by
  rw [Metric.continuousOn_iff]
  intro s₀ hs₀ ε hε
  by_cases hneg : s₀ = -1
  · subst hneg
    obtain ⟨T₁, hT₁⟩ := (tendsto_atBot_nhds_iff.mp (oracleFdr_tendsto_atBot c)) ε hε
    obtain ⟨T₂, hT₂⟩ := (tendsto_atBot_nhds_iff.mp (oracleFnr_tendsto_atBot c)) ε hε
    set T : ℝ := min (min T₁ T₂) (-1)
    have hT_neg : T < 0 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    set δ : ℝ := min (1 / 2 : ℝ) (1 / (4 * (-T) + 2))
    have hδ_pos : 0 < δ := by
      have : 0 < 4 * (-T) + 2 := by linarith
      exact lt_min (by norm_num) (one_div_pos.mpr this)
    refine ⟨δ, hδ_pos, fun s hs hdist => ?_⟩
    have hcurve_neg : curveParam c (-1) = (c.pi0, 0) := by simp [curveParam]
    rw [hcurve_neg]
    by_cases hs_eq : s = -1
    · subst hs_eq; simpa [hcurve_neg] using hε
    · have hs_gt : -1 < s := lt_of_le_of_ne hs.1 (Ne.symm hs_eq)
      rw [Real.dist_eq] at hdist
      have hdist' : s + 1 < δ := by
        have hpos : 0 < s - (-1) := by linarith
        rw [abs_of_pos hpos] at hdist
        linarith
      have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
      have hδ2 : δ ≤ 1 / (4 * (-T) + 2) := min_le_right _ _
      have hs_lt_half : s < -(1 / 2 : ℝ) := by linarith
      have hs_lt1 : s < 1 := by linarith
      have h1ms2_pos : 0 < 1 - s ^ 2 := by nlinarith
      have h1ms2_lt : 1 - s ^ 2 < 2 * δ := by nlinarith
      have ht_le : s / (1 - s ^ 2) ≤ T := by
        rw [div_le_iff₀ h1ms2_pos]
        have hprod : 4 * (-T) * δ ≤ 1 := by
          have hden : 0 < 4 * (-T) + 2 := by linarith
          have hmul := (le_div_iff₀ hden).mp hδ2
          nlinarith
        nlinarith
      have hnot1 : ¬ (s ≤ -1) := not_le.mpr hs_gt
      have hnot2 : ¬ (1 ≤ s) := not_le.mpr hs_lt1
      have hval : curveParam c s =
          (oracleFdr c (s / (1 - s ^ 2)), oracleFnr c (s / (1 - s ^ 2))) := by
        simp [curveParam, hnot1, hnot2]
      rw [hval, Prod.dist_eq]
      exact max_lt (hT₁ _ (le_trans ht_le (le_trans (min_le_left _ _) (min_le_left _ _))))
        (hT₂ _ (le_trans ht_le (le_trans (min_le_left _ _) (min_le_right _ _))))
  · by_cases hpos1 : s₀ = 1
    · subst hpos1
      obtain ⟨T₁, hT₁⟩ := (Metric.tendsto_atTop.mp (oracleFdr_tendsto_atTop c)) ε hε
      obtain ⟨T₂, hT₂⟩ := (Metric.tendsto_atTop.mp (oracleFnr_tendsto_atTop c)) ε hε
      set T : ℝ := max (max T₁ T₂) 1
      have hT_pos : 0 < T := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
      set δ : ℝ := min (1 / 2 : ℝ) (1 / (4 * T + 2))
      have hδ_pos : 0 < δ := by
        have : 0 < 4 * T + 2 := by linarith
        exact lt_min (by norm_num) (one_div_pos.mpr this)
      refine ⟨δ, hδ_pos, fun s hs hdist => ?_⟩
      have hcurve_one : curveParam c 1 = (0, c.pi1) := by simp [curveParam]
      rw [hcurve_one]
      by_cases hs_eq : s = 1
      · subst hs_eq; simpa [hcurve_one] using hε
      · have hs_lt : s < 1 := lt_of_le_of_ne hs.2 hs_eq
        rw [Real.dist_eq] at hdist
        have hdist' : 1 - s < δ := by
          have hneg' : s - 1 < 0 := by linarith
          rw [abs_of_neg hneg'] at hdist
          linarith
        have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
        have hδ2 : δ ≤ 1 / (4 * T + 2) := min_le_right _ _
        have hs_gt_half : (1 / 2 : ℝ) < s := by linarith
        have hs_gt_neg1 : -1 < s := by linarith
        have h1ms2_pos : 0 < 1 - s ^ 2 := by nlinarith
        have h1ms2_lt : 1 - s ^ 2 < 2 * δ := by nlinarith
        have ht_ge : T ≤ s / (1 - s ^ 2) := by
          rw [le_div_iff₀ h1ms2_pos]
          have hprod : 4 * T * δ ≤ 1 := by
            have hden : 0 < 4 * T + 2 := by linarith
            have hmul := (le_div_iff₀ hden).mp hδ2
            nlinarith
          nlinarith
        have hnot1 : ¬ (s ≤ -1) := not_le.mpr hs_gt_neg1
        have hnot2 : ¬ (1 ≤ s) := not_le.mpr hs_lt
        have hval : curveParam c s =
            (oracleFdr c (s / (1 - s ^ 2)), oracleFnr c (s / (1 - s ^ 2))) := by
          simp [curveParam, hnot1, hnot2]
        rw [hval, Prod.dist_eq]
        exact max_lt (hT₁ _ (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht_ge))
          (hT₂ _ (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht_ge))
    · have hs0_gt : -1 < s₀ := lt_of_le_of_ne hs₀.1 (Ne.symm hneg)
      have hs0_lt : s₀ < 1 := lt_of_le_of_ne hs₀.2 hpos1
      have hcont_inner : ContinuousAt
          (fun s : ℝ => (oracleFdr c (s / (1 - s ^ 2)), oracleFnr c (s / (1 - s ^ 2)))) s₀ := by
        have hden_ne : 1 - s₀ ^ 2 ≠ 0 := by nlinarith
        have hrat : ContinuousAt (fun s : ℝ => s / (1 - s ^ 2)) s₀ :=
          continuousAt_id.div (continuousAt_const.sub (continuousAt_id.pow 2)) hden_ne
        exact ((continuous_oracleFdr c).continuousAt.comp hrat).prodMk
          ((continuous_oracleFnr c).continuousAt.comp hrat)
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hcont_inner ε hε
      set δ : ℝ := min δ₁ (min ((s₀ + 1) / 2) ((1 - s₀) / 2))
      have hδ_pos : 0 < δ :=
        lt_min hδ₁_pos (lt_min (by linarith) (by linarith))
      refine ⟨δ, hδ_pos, fun s _ hdist => ?_⟩
      have hdist1 : dist s s₀ < δ₁ := lt_of_lt_of_le hdist (min_le_left _ _)
      have hdist2 : |s - s₀| < (s₀ + 1) / 2 := by
        rw [← Real.dist_eq]
        exact lt_of_lt_of_le hdist (le_trans (min_le_right _ _) (min_le_left _ _))
      have hdist3 : |s - s₀| < (1 - s₀) / 2 := by
        rw [← Real.dist_eq]
        exact lt_of_lt_of_le hdist (le_trans (min_le_right _ _) (min_le_right _ _))
      have hs_gt : -1 < s := by linarith [(abs_lt.mp hdist2).1]
      have hs_lt : s < 1 := by linarith [(abs_lt.mp hdist3).2]
      have hval_s : curveParam c s =
          (oracleFdr c (s / (1 - s ^ 2)), oracleFnr c (s / (1 - s ^ 2))) := by
        simp [curveParam, not_le.mpr hs_gt, not_le.mpr hs_lt]
      have hval_s0 : curveParam c s₀ =
          (oracleFdr c (s₀ / (1 - s₀ ^ 2)), oracleFnr c (s₀ / (1 - s₀ ^ 2))) := by
        simp [curveParam, not_le.mpr hs0_gt, not_le.mpr hs0_lt]
      rw [hval_s, hval_s0]
      exact hδ₁ hdist1

/-- Proposition 8.2 / Definition 2.1: the extended threshold curve `Γ_a ⊂ ℝ²` is compact. -/
theorem isCompact_thresholdCurve (c : CurveParams) : IsCompact (thresholdCurve c) := by
  rw [← curveParam_image_eq]
  exact isCompact_Icc.image_of_continuousOn (continuousOn_curveParam c)

/-! ### Uniform parameter-box tail bounds (Lemma 7.5(i), `lem:param-continuity`) -/

/-- Lemma 7.5(i), upper-tail uniform bounds for `t ≥ 0` on a parameter box
`[ϖ₋, ϖ₊] × [b₋, b₊] ⊂ (0, 1) × (0, ∞)`. -/
theorem param_continuity_upper_bounds (c : CurveParams)
    {ϖ_min b_min b_max : ℝ} (hϖ_min_pos : 0 < ϖ_min) (hϖ_min : ϖ_min ≤ c.pi1)
    (hb_min : b_min ≤ c.a) (hb_max : c.a ≤ b_max) (t : ℝ) :
    (0 ≤ oracleFdr c t ∧
      oracleFdr c t ≤ stdNormalTail t / (ϖ_min * stdNormalTail (t - b_min))) ∧
    (0 ≤ c.pi1 - oracleFnr c t ∧
      c.pi1 - oracleFnr c t ≤ stdNormalTail (t - b_max) / stdNormalCDF t) := by
  constructor
  · refine ⟨(oracleFdr_pos c t).le, ?_⟩
    unfold oracleFdr rejProb
    have hnum : c.pi0 * stdNormalTail t ≤ stdNormalTail t := by
      nlinarith [c.pi0_lt_one, stdNormalTail_nonneg t]
    have hden_pos : 0 < ϖ_min * stdNormalTail (t - b_min) :=
      mul_pos hϖ_min_pos (stdNormalTail_pos _)
    have htail_le : stdNormalTail (t - b_min) ≤ stdNormalTail (t - c.a) :=
      stdNormalTail_strictAnti.antitone (by linarith)
    have hden_le : ϖ_min * stdNormalTail (t - b_min) ≤
        c.pi0 * stdNormalTail t + c.pi1 * stdNormalTail (t - c.a) := by
      have h0 : 0 ≤ c.pi0 * stdNormalTail t := mul_nonneg c.pi0_pos.le (stdNormalTail_nonneg t)
      have h1 : ϖ_min * stdNormalTail (t - b_min) ≤ c.pi1 * stdNormalTail (t - c.a) :=
        mul_le_mul hϖ_min htail_le (stdNormalTail_nonneg _) c.hpi1_pos.le
      linarith
    rw [div_le_div_iff₀ (show 0 < c.pi0 * stdNormalTail t + c.pi1 * stdNormalTail (t - c.a) from
      rejProb_pos c t) hden_pos]
    nlinarith [stdNormalTail_nonneg t]
  · refine ⟨sub_nonneg.mpr (oracleFnr_lt_pi1 c t).le, ?_⟩
    have hid : c.pi1 - oracleFnr c t =
        c.pi0 * c.pi1 * (stdNormalCDF t - stdNormalCDF (t - c.a)) / accProb c t := by
      unfold oracleFnr accProb
      have hs : (c.pi0 * stdNormalCDF t + c.pi1 * stdNormalCDF (t - c.a)) ≠ 0 :=
        (accProb_pos c t).ne'
      field_simp [hs]
      unfold CurveParams.pi0
      ring
    rw [hid]
    have hdiff_le : stdNormalCDF t - stdNormalCDF (t - c.a) ≤ stdNormalTail (t - b_max) := by
      have h1 : stdNormalCDF t ≤ 1 := (stdNormalCDF_lt_one t).le
      have h2 : stdNormalTail (t - c.a) ≤ stdNormalTail (t - b_max) :=
        stdNormalTail_strictAnti.antitone (by linarith)
      linarith [stdNormalCDF_add_stdNormalTail (t - c.a)]
    have hnum_le : c.pi0 * c.pi1 * (stdNormalCDF t - stdNormalCDF (t - c.a)) ≤
        c.pi0 * stdNormalTail (t - b_max) := by
      have hdiff_nonneg : 0 ≤ stdNormalCDF t - stdNormalCDF (t - c.a) :=
        sub_nonneg.mpr (stdNormalCDF_strictMono.monotone (by linarith [c.ha_pos]))
      have hstep1 : c.pi0 * c.pi1 * (stdNormalCDF t - stdNormalCDF (t - c.a)) ≤
          c.pi0 * 1 * (stdNormalCDF t - stdNormalCDF (t - c.a)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left c.hpi1_lt_one.le c.pi0_pos.le) hdiff_nonneg
      have hstep2 : c.pi0 * (stdNormalCDF t - stdNormalCDF (t - c.a)) ≤
          c.pi0 * stdNormalTail (t - b_max) :=
        mul_le_mul_of_nonneg_left hdiff_le c.pi0_pos.le
      linarith
    have hden_le : c.pi0 * stdNormalCDF t ≤ accProb c t := by
      unfold accProb
      linarith [mul_nonneg c.hpi1_pos.le (stdNormalCDF_nonneg (t - c.a))]
    have hden_pos : 0 < c.pi0 * stdNormalCDF t := mul_pos c.pi0_pos (stdNormalCDF_pos t)
    calc c.pi0 * c.pi1 * (stdNormalCDF t - stdNormalCDF (t - c.a)) / accProb c t
        ≤ (c.pi0 * stdNormalTail (t - b_max)) / (c.pi0 * stdNormalCDF t) := by
          rw [div_le_div_iff₀ (accProb_pos c t) hden_pos]
          nlinarith [mul_nonneg c.pi0_pos.le (stdNormalTail_nonneg (t - b_max))]
      _ = stdNormalTail (t - b_max) / stdNormalCDF t := by
          field_simp [c.pi0_pos.ne', (stdNormalCDF_pos t).ne']

/-- Lemma 7.5(i), lower-tail uniform bounds for `t ≤ 0` on a parameter box
`[ϖ₋, ϖ₊] × [b₋, b₊] ⊂ (0, 1) × (0, ∞)`. -/
theorem param_continuity_lower_bounds (c : CurveParams)
    {ϖ_max b_min : ℝ} (hϖ_max_lt : ϖ_max < 1) (hϖ_max : c.pi1 ≤ ϖ_max)
    (hb_min : b_min ≤ c.a) {t : ℝ} (ht : t ≤ 0) :
    (0 ≤ c.pi0 - oracleFdr c t ∧
      c.pi0 - oracleFdr c t ≤ 2 * stdNormalCDF t / (1 - ϖ_max)) ∧
    (0 ≤ oracleFnr c t ∧
      oracleFnr c t ≤ stdNormalCDF (t - b_min) / ((1 - ϖ_max) * stdNormalCDF t)) := by
  have h1m_pos : 0 < 1 - ϖ_max := sub_pos.mpr hϖ_max_lt
  have h1m_le_pi0 : 1 - ϖ_max ≤ c.pi0 := by unfold CurveParams.pi0; linarith
  constructor
  · refine ⟨sub_nonneg.mpr (oracleFdr_lt_pi0 c t).le, ?_⟩
    have hid : c.pi0 - oracleFdr c t =
        c.pi0 * c.pi1 * (stdNormalCDF t - stdNormalCDF (t - c.a)) / rejProb c t := by
      unfold oracleFdr rejProb
      have hp : (c.pi0 * stdNormalTail t + c.pi1 * stdNormalTail (t - c.a)) ≠ 0 :=
        (rejProb_pos c t).ne'
      field_simp [hp]
      rw [stdNormalTail_eq_one_sub_cdf t, stdNormalTail_eq_one_sub_cdf (t - c.a)]
      unfold CurveParams.pi0
      ring
    rw [hid]
    have htail_ge : (1 / 2 : ℝ) ≤ stdNormalTail t := by
      rw [← stdNormalTail_zero]
      exact stdNormalTail_strictAnti.antitone ht
    have hden_ge : (1 - ϖ_max) / 2 ≤ rejProb c t := by
      unfold rejProb
      have h1 : (1 - ϖ_max) * (1 / 2 : ℝ) ≤ c.pi0 * stdNormalTail t :=
        mul_le_mul h1m_le_pi0 htail_ge (by norm_num) c.pi0_pos.le
      have h2 : 0 ≤ c.pi1 * stdNormalTail (t - c.a) :=
        mul_nonneg c.hpi1_pos.le (stdNormalTail_nonneg _)
      linarith
    have hnum_le : c.pi0 * c.pi1 * (stdNormalCDF t - stdNormalCDF (t - c.a)) ≤ stdNormalCDF t := by
      have hdiff_le : stdNormalCDF t - stdNormalCDF (t - c.a) ≤ stdNormalCDF t := by
        linarith [stdNormalCDF_nonneg (t - c.a)]
      have hdiff_nonneg : 0 ≤ stdNormalCDF t - stdNormalCDF (t - c.a) :=
        sub_nonneg.mpr (stdNormalCDF_strictMono.monotone (by linarith [c.ha_pos]))
      have hprod_le : c.pi0 * c.pi1 ≤ 1 := by nlinarith [c.pi0_lt_one, c.hpi1_lt_one, c.pi0_pos]
      nlinarith
    have hden_pos : 0 < (1 - ϖ_max) / 2 := by positivity
    calc c.pi0 * c.pi1 * (stdNormalCDF t - stdNormalCDF (t - c.a)) / rejProb c t
        ≤ stdNormalCDF t / ((1 - ϖ_max) / 2) := by
          rw [div_le_div_iff₀ (rejProb_pos c t) hden_pos]
          nlinarith [stdNormalCDF_nonneg t]
      _ = 2 * stdNormalCDF t / (1 - ϖ_max) := by
          field_simp [h1m_pos.ne']
  · refine ⟨(oracleFnr_pos c t).le, ?_⟩
    unfold oracleFnr accProb
    have hnum_le : c.pi1 * stdNormalCDF (t - c.a) ≤ stdNormalCDF (t - b_min) := by
      have hcdf_le : stdNormalCDF (t - c.a) ≤ stdNormalCDF (t - b_min) :=
        stdNormalCDF_strictMono.monotone (by linarith)
      nlinarith [c.hpi1_lt_one, stdNormalCDF_nonneg (t - c.a)]
    have hden_ge : (1 - ϖ_max) * stdNormalCDF t ≤
        c.pi0 * stdNormalCDF t + c.pi1 * stdNormalCDF (t - c.a) := by
      have h1 : (1 - ϖ_max) * stdNormalCDF t ≤ c.pi0 * stdNormalCDF t :=
        mul_le_mul_of_nonneg_right h1m_le_pi0 (stdNormalCDF_nonneg t)
      have h2 : 0 ≤ c.pi1 * stdNormalCDF (t - c.a) :=
        mul_nonneg c.hpi1_pos.le (stdNormalCDF_nonneg _)
      linarith
    rw [div_le_div_iff₀ (show 0 < c.pi0 * stdNormalCDF t + c.pi1 * stdNormalCDF (t - c.a) from
      accProb_pos c t) (mul_pos h1m_pos (stdNormalCDF_pos t))]
    exact mul_le_mul hnum_le hden_ge (mul_nonneg h1m_pos.le (stdNormalCDF_nonneg t))
      (stdNormalCDF_nonneg (t - b_min))

end GaussianFdrFnr
