import GaussianFdrFnr.Frontier
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conditional Neyman--Pearson Comparison and the Separable Translation Obstruction

This module formalizes the core analytic and variational engine of Section 9 of *The exact
FDR--FNR frontier and a separable gap under one-factor Gaussian dependence* (Hexagon
`2611.00659v1`):
- **Lemma 9.3 (`lem:conditional-np-separable`)**: exact conditional Neyman--Pearson identities
  `q(g) - q_a(t) = π₁ (v_t - v) / m`, `r(g) - r_a(t) = π₁ (v_t - v) / (1 - m)`,
  `r(g) + κ q(g) ≥ r_a(t) + κ q_a(t) ≥ H_κ`, and the exact almost-everywhere equality
  characterization `g =ᵐ 1_{[t, ∞)}`;
- **Gaussian factor-averaged separable risk functionals** `u_d(z)`, `v_d(z)`, `p_d(z)`,
  `q_d(z)`, `r_d(z)`, `Q(d)`, `R(d)` (eqs. `eq:uv-d`--`eq:QR-d`), their continuity in `z`,
  and strict interiority `0 < p_d(z) < 1` for nontrivial responses;
- **Theorem 9.4 (`thm:strict-separable-weighted-gap`, variational & obstruction core)**:
  `R(d) + κ Q(d) ≥ H_κ` for every response (`J_κ ≥ H_κ`), endpoint equality when
  `H_κ = min {π₁, κ π₀}`, and the exact translation obstruction: every nontrivial response `d`
  satisfies the strict inequality `R(d) + κ Q(d) > H_κ` for every `κ > 0`, and under the
  endpoint-strict condition `H_κ < min {π₁, κ π₀}` every response `d ∈ D` satisfies
  `R(d) + κ Q(d) > H_κ`;
- **Theorem 9.8(b) (response-level strict domination)**: in the strict case, for every
  `α ∈ (0, π₀)` and every response `d ∈ D` with `Q(d) ≤ α`, one has `R(d) > B_a(α)`.
-/

namespace GaussianFdrFnr

open MeasureTheory Filter

/-! ### Admissible one-coordinate responses `D = {d : ℝ → [0, 1] measurable}` -/

/-- A measurable one-coordinate response function `d : ℝ → [0, 1]`. -/
def IsResponse (d : ℝ → ℝ) : Prop :=
  Measurable d ∧ ∀ x : ℝ, 0 ≤ d x ∧ d x ≤ 1

/-- A response function that is neither almost everywhere `0` nor almost everywhere `1`. -/
def IsNontrivialResponse (d : ℝ → ℝ) : Prop :=
  IsResponse d ∧ ¬ (d =ᵐ[volume] (0 : ℝ → ℝ)) ∧ ¬ (d =ᵐ[volume] fun _ => (1 : ℝ))

theorem isResponse_zero : IsResponse (0 : ℝ → ℝ) :=
  ⟨measurable_const, fun _ => ⟨le_rfl, by norm_num⟩⟩

theorem isResponse_one : IsResponse (fun _ => (1 : ℝ)) :=
  ⟨measurable_const, fun _ => ⟨by norm_num, le_rfl⟩⟩

theorem IsResponse.shift {d : ℝ → ℝ} (hd : IsResponse d) (z : ℝ) :
    IsResponse (fun y => d (z + y)) :=
  ⟨hd.1.comp (measurable_const.add measurable_id), fun y => hd.2 (z + y)⟩

theorem IsResponse.integrable_mul_pdf {d : ℝ → ℝ} (hd : IsResponse d) :
    Integrable (fun x : ℝ => d x * stdNormalPDF x) := by
  refine Integrable.mono' integrable_stdNormalPDF
    (hd.1.mul continuous_stdNormalPDF.measurable).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (hd.2 x).1 (stdNormalPDF_nonneg x))]
  nlinarith [(hd.2 x).2, stdNormalPDF_nonneg x]

theorem IsResponse.integrable_mul_pdf_shift {d : ℝ → ℝ} (hd : IsResponse d) (a : ℝ) :
    Integrable (fun x : ℝ => d x * stdNormalPDF (x - a)) := by
  refine Integrable.mono' (integrable_stdNormalPDF_shift a)
    (hd.1.mul (continuous_stdNormalPDF.comp (continuous_id.sub continuous_const)).measurable).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (hd.2 x).1 (stdNormalPDF_nonneg _))]
  nlinarith [(hd.2 x).2, stdNormalPDF_nonneg (x - a)]

/-! ### Conditional Neyman--Pearson comparison (Lemma 9.3, `lem:conditional-np-separable`) -/

/-- Null rejection probability `u(g) = ∫ g(x) φ(x) dx`. -/
noncomputable def respNullRej (g : ℝ → ℝ) : ℝ :=
  ∫ x : ℝ, g x * stdNormalPDF x

/-- Alternative rejection probability `v(g) = ∫ g(x) φ(x - a) dx`. -/
noncomputable def respAltRej (c : CurveParams) (g : ℝ → ℝ) : ℝ :=
  ∫ x : ℝ, g x * stdNormalPDF (x - c.a)

/-- Mixture rejection probability `m(g) = π₀ u(g) + π₁ v(g)`. -/
noncomputable def respMixRej (c : CurveParams) (g : ℝ → ℝ) : ℝ :=
  c.pi0 * respNullRej g + c.pi1 * respAltRej c g

/-- Conditional FDR `q(g) = π₀ u(g) / m(g)`. -/
noncomputable def respFdr (c : CurveParams) (g : ℝ → ℝ) : ℝ :=
  c.pi0 * respNullRej g / respMixRej c g

/-- Conditional FNR `r(g) = π₁ (1 - v(g)) / (1 - m(g))`. -/
noncomputable def respFnr (c : CurveParams) (g : ℝ → ℝ) : ℝ :=
  c.pi1 * (1 - respAltRej c g) / (1 - respMixRej c g)

theorem respNullRej_bounds {g : ℝ → ℝ} (hg : IsResponse g) :
    0 ≤ respNullRej g ∧ respNullRej g ≤ 1 := by
  unfold respNullRej
  constructor
  · exact integral_nonneg fun x => mul_nonneg (hg.2 x).1 (stdNormalPDF_nonneg x)
  · rw [← integral_stdNormalPDF]
    exact integral_mono hg.integrable_mul_pdf integrable_stdNormalPDF
      fun x => by nlinarith [(hg.2 x).2, stdNormalPDF_nonneg x]

theorem respAltRej_bounds (c : CurveParams) {g : ℝ → ℝ} (hg : IsResponse g) :
    0 ≤ respAltRej c g ∧ respAltRej c g ≤ 1 := by
  unfold respAltRej
  constructor
  · exact integral_nonneg fun x => mul_nonneg (hg.2 x).1 (stdNormalPDF_nonneg _)
  · rw [← integral_stdNormalPDF_shift c.a]
    exact integral_mono (hg.integrable_mul_pdf_shift c.a) (integrable_stdNormalPDF_shift c.a)
      fun x => by nlinarith [(hg.2 x).2, stdNormalPDF_nonneg (x - c.a)]

theorem respMixRej_bounds (c : CurveParams) {g : ℝ → ℝ} (hg : IsResponse g) :
    0 ≤ respMixRej c g ∧ respMixRej c g ≤ 1 := by
  unfold respMixRej
  have hu := respNullRej_bounds hg
  have hv := respAltRej_bounds c hg
  have hsum := c.pi0_add_pi1
  constructor <;> nlinarith [c.pi0_pos, c.hpi1_pos]

/-- Helper: `Ici t` and `Ioi t` indicators agree almost everywhere with respect to Lebesgue
measure on `ℝ`. -/
theorem indicator_Ioi_ae_eq_Ici (t : ℝ) :
    Set.indicator (Set.Ioi t) (fun _ : ℝ => (1 : ℝ)) =ᵐ[volume]
      Set.indicator (Set.Ici t) (fun _ : ℝ => (1 : ℝ)) := by
  have hne : ∀ᵐ x : ℝ ∂volume, x ≠ t := by
    rw [ae_iff]
    have hset : {x : ℝ | ¬ x ≠ t} = {t} := by ext x; simp
    rw [hset]
    exact MeasureTheory.measure_singleton t
  filter_upwards [hne] with x hx
  by_cases hgt : t < x
  · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hgt), Set.indicator_of_mem (Set.mem_Ici.mpr hgt.le)]
  · have hlt : x < t := lt_of_le_of_ne (not_lt.mp hgt) hx
    rw [Set.indicator_of_notMem (show x ∉ Set.Ioi t from hgt),
      Set.indicator_of_notMem (show x ∉ Set.Ici t from not_le.mpr hlt)]

/-- **Lemma 9.3 (`lem:conditional-np-separable`)**:
Let `g : ℝ → [0, 1]` be measurable with `0 < m(g) < 1`, and let `t ∈ ℝ` satisfy `p_t = m(g)`.
Then:
1. `v(g) ≤ Φ̄(t - a)`;
2. `q(g) - q_a(t) = π₁ (Φ̄(t - a) - v(g)) / m(g)` (eq. `eq:np-q-difference`);
3. `r(g) - r_a(t) = π₁ (Φ̄(t - a) - v(g)) / (1 - m(g))` (eq. `eq:np-r-difference`);
4. for every `κ > 0`, `r(g) + κ q(g) ≥ r_a(t) + κ q_a(t) ≥ H_κ` (eq. `eq:conditional-cost-np`);
5. equality `r(g) + κ q(g) = r_a(t) + κ q_a(t)` holds if and only if
   `g =ᵐ[volume] Set.indicator (Set.Ici t) 1`. -/
theorem conditional_np_comparison (c : CurveParams) {g : ℝ → ℝ} (hg : IsResponse g)
    {t : ℝ} (ht : rejProb c t = respMixRej c g) {κ : ℝ} (hκ : 0 < κ) :
    let m := respMixRej c g
    let vt := stdNormalTail (t - c.a)
    respAltRej c g ≤ vt ∧
    respFdr c g - oracleFdr c t = c.pi1 * (vt - respAltRej c g) / m ∧
    respFnr c g - oracleFnr c t = c.pi1 * (vt - respAltRej c g) / (1 - m) ∧
    (oracleWeightedVal c κ ≤ oracleFnr c t + κ * oracleFdr c t ∧
      oracleFnr c t + κ * oracleFdr c t ≤ respFnr c g + κ * respFdr c g) ∧
    (respFnr c g + κ * respFdr c g = oracleFnr c t + κ * oracleFdr c t ↔
      g =ᵐ[volume] Set.indicator (Set.Ici t) (fun _ : ℝ => (1 : ℝ))) := by
  intro m vt
  have hm_pos : 0 < m := by dsimp [m]; rw [← ht]; exact rejProb_pos c t
  have hm_lt1 : m < 1 := by dsimp [m]; rw [← ht]; exact rejProb_lt_one c t
  have h1m_pos : 0 < 1 - m := sub_pos.mpr hm_lt1
  let ind : ℝ → ℝ := Set.indicator (Set.Ioi t) (fun _ => (1 : ℝ))
  set E_t : ℝ := Real.exp (c.a * t - c.a ^ 2 / 2)
  have hEt_pos : 0 < E_t := Real.exp_pos _
  set D_t : ℝ := c.pi0 + c.pi1 * E_t
  have hDt_pos : 0 < D_t := by
    have h0 := c.pi0_pos; have h1 := c.hpi1_pos; positivity
  set lam : ℝ := E_t / D_t
  let diffDens : ℝ → ℝ := fun x =>
    stdNormalPDF (x - c.a) - lam * (c.pi0 * stdNormalPDF x + c.pi1 * stdNormalPDF (x - c.a))
  let F : ℝ → ℝ := fun x => (ind x - g x) * diffDens x
  -- Exact factorization of the likelihood-ratio difference
  have hdiff_factor : ∀ x : ℝ,
      diffDens x = (c.pi0 * stdNormalPDF x / D_t) * (Real.exp (c.a * x - c.a ^ 2 / 2) - E_t) := by
    intro x
    dsimp [diffDens, lam]
    rw [stdNormalPDF_shift]
    have hDt_ne : D_t ≠ 0 := hDt_pos.ne'
    field_simp [hDt_ne]
    dsimp [D_t]
    ring
  have hF_nonneg : ∀ x : ℝ, 0 ≤ F x := by
    intro x
    dsimp [F]
    rw [hdiff_factor x]
    have hpref : 0 < c.pi0 * stdNormalPDF x / D_t :=
      div_pos (mul_pos c.pi0_pos (stdNormalPDF_pos x)) hDt_pos
    rcases lt_trichotomy t x with hgt | rfl | hlt
    · have hind : ind x = 1 := Set.indicator_of_mem hgt _
      have hexp : 0 < Real.exp (c.a * x - c.a ^ 2 / 2) - E_t :=
        sub_pos.mpr (Real.exp_lt_exp.mpr (by nlinarith [c.ha_pos]))
      rw [hind]
      exact mul_nonneg (sub_nonneg.mpr (hg.2 x).2) (mul_nonneg hpref.le hexp.le)
    · have hexp : Real.exp (c.a * t - c.a ^ 2 / 2) - E_t = 0 := sub_self _
      rw [hexp, mul_zero, mul_zero]
    · have hind : ind x = 0 := Set.indicator_of_notMem (not_lt.mpr hlt.le) _
      have hexp : Real.exp (c.a * x - c.a ^ 2 / 2) - E_t < 0 :=
        sub_neg.mpr (Real.exp_lt_exp.mpr (by nlinarith [c.ha_pos]))
      rw [hind, zero_sub]
      have hfac2 : (c.pi0 * stdNormalPDF x / D_t) * (Real.exp (c.a * x - c.a ^ 2 / 2) - E_t) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hpref.le hexp.le
      exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (hg.2 x).1) hfac2
  -- Integrability of indicator and g against φ(x) and φ(x - a)
  have hind_pdf0 : Integrable (fun x => ind x * stdNormalPDF x) := by
    have heq : (fun x => ind x * stdNormalPDF x) = (Set.Ioi t).indicator stdNormalPDF := by
      funext x; dsimp [ind]
      by_cases hx : x ∈ Set.Ioi t <;> simp [hx]
    rw [heq]
    exact integrable_stdNormalPDF.indicator measurableSet_Ioi
  have hind_pdf1 : Integrable (fun x => ind x * stdNormalPDF (x - c.a)) := by
    have heq : (fun x => ind x * stdNormalPDF (x - c.a)) =
        (Set.Ioi t).indicator (fun x => stdNormalPDF (x - c.a)) := by
      funext x; dsimp [ind]
      by_cases hx : x ∈ Set.Ioi t <;> simp [hx]
    rw [heq]
    exact (integrable_stdNormalPDF_shift c.a).indicator measurableSet_Ioi
  have hind_int0 : ∫ x, ind x * stdNormalPDF x = stdNormalTail t := by
    have heq : (fun x => ind x * stdNormalPDF x) = (Set.Ioi t).indicator stdNormalPDF := by
      funext x; dsimp [ind]
      by_cases hx : x ∈ Set.Ioi t <;> simp [hx]
    rw [heq, integral_indicator measurableSet_Ioi]
    rfl
  have hind_int1 : ∫ x, ind x * stdNormalPDF (x - c.a) = vt := by
    have heq : (fun x => ind x * stdNormalPDF (x - c.a)) =
        (Set.Ioi t).indicator (fun x => stdNormalPDF (x - c.a)) := by
      funext x; dsimp [ind]
      by_cases hx : x ∈ Set.Ioi t <;> simp [hx]
    rw [heq, integral_indicator measurableSet_Ioi, ← stdNormalTail_sub_eq_shift]
  have hF_eq : F = fun x =>
      ((ind x * stdNormalPDF (x - c.a) - g x * stdNormalPDF (x - c.a)) -
        lam * (c.pi0 * (ind x * stdNormalPDF x - g x * stdNormalPDF x) +
          c.pi1 * (ind x * stdNormalPDF (x - c.a) - g x * stdNormalPDF (x - c.a)))) := by
    funext x; dsimp [F, diffDens]; ring
  have hInt1 : Integrable (fun x => ind x * stdNormalPDF (x - c.a) - g x * stdNormalPDF (x - c.a)) :=
    hind_pdf1.sub (hg.integrable_mul_pdf_shift c.a)
  have hInt0 : Integrable (fun x => ind x * stdNormalPDF x - g x * stdNormalPDF x) :=
    hind_pdf0.sub hg.integrable_mul_pdf
  have hInt0_mul : Integrable (fun x => c.pi0 * (ind x * stdNormalPDF x - g x * stdNormalPDF x)) :=
    hInt0.const_mul c.pi0
  have hInt1_mul :
      Integrable (fun x => c.pi1 * (ind x * stdNormalPDF (x - c.a) - g x * stdNormalPDF (x - c.a))) :=
    hInt1.const_mul c.pi1
  have hInt_sum : Integrable (fun x =>
      c.pi0 * (ind x * stdNormalPDF x - g x * stdNormalPDF x) +
        c.pi1 * (ind x * stdNormalPDF (x - c.a) - g x * stdNormalPDF (x - c.a))) :=
    hInt0_mul.add hInt1_mul
  have hInt_lam : Integrable (fun x =>
      lam * (c.pi0 * (ind x * stdNormalPDF x - g x * stdNormalPDF x) +
        c.pi1 * (ind x * stdNormalPDF (x - c.a) - g x * stdNormalPDF (x - c.a)))) :=
    hInt_sum.const_mul lam
  have hF_int : Integrable F := by
    rw [hF_eq]
    exact hInt1.sub hInt_lam
  have hF_integral : ∫ x, F x = vt - respAltRej c g := by
    rw [hF_eq]
    dsimp only
    rw [integral_sub hInt1 hInt_lam, integral_const_mul, integral_add hInt0_mul hInt1_mul,
      integral_const_mul, integral_const_mul,
      integral_sub hind_pdf1 (hg.integrable_mul_pdf_shift c.a),
      integral_sub hind_pdf0 hg.integrable_mul_pdf,
      hind_int0, hind_int1]
    have hmix_eq : c.pi0 * (stdNormalTail t - respNullRej g) +
        c.pi1 * (vt - respAltRej c g) = 0 := by
      have : c.pi0 * stdNormalTail t + c.pi1 * vt = rejProb c t := rfl
      have : c.pi0 * respNullRej g + c.pi1 * respAltRej c g = respMixRej c g := rfl
      linarith
    change (vt - respAltRej c g) -
      lam * (c.pi0 * (stdNormalTail t - respNullRej g) + c.pi1 * (vt - respAltRej c g)) =
      vt - respAltRej c g
    rw [hmix_eq, mul_zero, sub_zero]
  have hv_le : respAltRej c g ≤ vt := by
    have hnn : 0 ≤ ∫ x, F x := integral_nonneg hF_nonneg
    linarith
  -- Exact q and r difference identities (eqs. eq:np-q-difference, eq:np-r-difference)
  have hq_diff : respFdr c g - oracleFdr c t = c.pi1 * (vt - respAltRej c g) / m := by
    unfold respFdr oracleFdr
    rw [ht]
    have hu_g : c.pi0 * respNullRej g = m - c.pi1 * respAltRej c g := by
      dsimp [m]; unfold respMixRej; linarith
    have hu_t : c.pi0 * stdNormalTail t = m - c.pi1 * vt := by
      have hp : rejProb c t = c.pi0 * stdNormalTail t + c.pi1 * vt := rfl
      linarith
    change c.pi0 * respNullRej g / m - c.pi0 * stdNormalTail t / m =
      c.pi1 * (vt - respAltRej c g) / m
    rw [hu_g, hu_t]
    field_simp [hm_pos.ne']
    ring
  have hr_diff : respFnr c g - oracleFnr c t = c.pi1 * (vt - respAltRej c g) / (1 - m) := by
    unfold respFnr oracleFnr
    have hs_eq : accProb c t = 1 - m := by
      rw [accProb_eq_one_sub_rejProb, ht]
    have hcdf_eq : stdNormalCDF (t - c.a) = 1 - vt := stdNormalCDF_eq_one_sub_tail (t - c.a)
    rw [hs_eq, hcdf_eq]
    change c.pi1 * (1 - respAltRej c g) / (1 - m) - c.pi1 * (1 - vt) / (1 - m) =
      c.pi1 * (vt - respAltRej c g) / (1 - m)
    field_simp [h1m_pos.ne']
    ring
  have hcomb_diff : (respFnr c g + κ * respFdr c g) - (oracleFnr c t + κ * oracleFdr c t) =
      c.pi1 * (vt - respAltRej c g) * (1 / (1 - m) + κ / m) := by
    have h1 : (respFnr c g + κ * respFdr c g) - (oracleFnr c t + κ * oracleFdr c t) =
        (respFnr c g - oracleFnr c t) + κ * (respFdr c g - oracleFdr c t) := by ring
    rw [h1, hr_diff, hq_diff]
    ring
  have hfac_pos : 0 < c.pi1 * (1 / (1 - m) + κ / m) := by
    have h1 := c.hpi1_pos; positivity
  have hcost_ge : oracleFnr c t + κ * oracleFdr c t ≤ respFnr c g + κ * respFdr c g := by
    have hnn : 0 ≤ c.pi1 * (vt - respAltRej c g) * (1 / (1 - m) + κ / m) := by
      have : c.pi1 * (vt - respAltRej c g) * (1 / (1 - m) + κ / m) =
          (vt - respAltRej c g) * (c.pi1 * (1 / (1 - m) + κ / m)) := by ring
      rw [this]
      exact mul_nonneg (sub_nonneg.mpr hv_le) hfac_pos.le
    linarith
  have hH_le : oracleWeightedVal c κ ≤ oracleFnr c t + κ * oracleFdr c t :=
    oracleWeightedVal_le_threshold c κ (.finite t)
  -- Exact equality iff characterization
  have hiff : respFnr c g + κ * respFdr c g = oracleFnr c t + κ * oracleFdr c t ↔
      g =ᵐ[volume] Set.indicator (Set.Ici t) (fun _ : ℝ => (1 : ℝ)) := by
    constructor
    · intro heq
      have hv_eq : vt - respAltRej c g = 0 := by
        have hzero : (vt - respAltRej c g) * (c.pi1 * (1 / (1 - m) + κ / m)) = 0 := by
          linarith
        exact (mul_eq_zero.mp hzero).resolve_right hfac_pos.ne'
      have hF_zero_int : ∫ x, F x = 0 := by rw [hF_integral, hv_eq]
      have hF_ae_zero : F =ᵐ[volume] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hF_nonneg) hF_int).mp hF_zero_int
      have hne_t : ∀ᵐ x : ℝ ∂volume, x ≠ t := by
        rw [ae_iff]
        have hset : {x : ℝ | ¬ x ≠ t} = {t} := by ext x; simp
        rw [hset]
        exact MeasureTheory.measure_singleton t
      have hae_oi : g =ᵐ[volume] ind := by
        filter_upwards [hF_ae_zero, hne_t] with x hxF hxt
        simp only [Pi.zero_apply] at hxF
        dsimp [F] at hxF
        rw [hdiff_factor x] at hxF
        have hpref_ne : c.pi0 * stdNormalPDF x / D_t ≠ 0 :=
          (div_pos (mul_pos c.pi0_pos (stdNormalPDF_pos x)) hDt_pos).ne'
        have hexp_ne : Real.exp (c.a * x - c.a ^ 2 / 2) - E_t ≠ 0 := by
          rcases lt_or_gt_of_ne hxt with hlt | hgt
          · exact ne_of_lt (sub_neg.mpr (Real.exp_lt_exp.mpr (by nlinarith [c.ha_pos])))
          · exact ne_of_gt (sub_pos.mpr (Real.exp_lt_exp.mpr (by nlinarith [c.ha_pos])))
        have hfac_ne : (c.pi0 * stdNormalPDF x / D_t) *
            (Real.exp (c.a * x - c.a ^ 2 / 2) - E_t) ≠ 0 := mul_ne_zero hpref_ne hexp_ne
        have hsub0 : ind x - g x = 0 := (mul_eq_zero.mp hxF).resolve_right hfac_ne
        linarith
      exact hae_oi.trans (indicator_Ioi_ae_eq_Ici t)
    · intro hae
      have hae_oi : g =ᵐ[volume] ind := hae.trans (indicator_Ioi_ae_eq_Ici t).symm
      have hv_eq : respAltRej c g = vt := by
        unfold respAltRej
        rw [← hind_int1]
        refine integral_congr_ae ?_
        filter_upwards [hae_oi] with x hx
        rw [hx]
      rw [hv_eq, sub_self, mul_zero, zero_mul] at hcomb_diff
      linarith
  exact ⟨hv_le, hq_diff, hr_diff, ⟨hH_le, hcost_ge⟩, hiff⟩

/-! ### Factor-averaged separable functionals and continuity (eqs. `eq:uv-d`--`eq:QR-d`) -/

/-- Variance `ρ / (1 - ρ)` of the scaled common factor `G = √(ρ / (1 - ρ)) Z₀`. -/
noncomputable def factorVar (p : ModelParams) : ℝ :=
  p.rho / (1 - p.rho)

theorem factorVar_pos (p : ModelParams) : 0 < factorVar p :=
  div_pos p.hrho_pos p.one_sub_rho_pos

/-- Gaussian density of the scaled common factor `G ~ N(0, ρ / (1 - ρ))`. -/
noncomputable def factorPDF (p : ModelParams) (z : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * factorVar p))⁻¹ * Real.exp (-(z ^ 2) / (2 * factorVar p))

theorem factorPDF_pos (p : ModelParams) (z : ℝ) : 0 < factorPDF p z := by
  unfold factorPDF
  have hpi := Real.pi_pos
  have hv := factorVar_pos p
  positivity

theorem factorPDF_nonneg (p : ModelParams) (z : ℝ) : 0 ≤ factorPDF p z :=
  (factorPDF_pos p z).le

theorem continuous_factorPDF (p : ModelParams) : Continuous (factorPDF p) := by
  unfold factorPDF
  exact continuous_const.mul
    (Real.continuous_exp.comp ((continuous_pow 2).neg.div_const (2 * factorVar p)))

theorem integrable_factorPDF (p : ModelParams) : Integrable (factorPDF p) := by
  have hb : 0 < (2 * factorVar p)⁻¹ := inv_pos.mpr (mul_pos (by norm_num) (factorVar_pos p))
  have h0 := (integrable_exp_neg_mul_sq hb).const_mul (Real.sqrt (2 * Real.pi * factorVar p))⁻¹
  have heq : factorPDF p =
      fun z : ℝ => (Real.sqrt (2 * Real.pi * factorVar p))⁻¹ *
        Real.exp (-(2 * factorVar p)⁻¹ * z ^ 2) := by
    funext z; unfold factorPDF; congr 2; ring
  rw [heq]
  exact h0

theorem integral_factorPDF (p : ModelParams) : ∫ z : ℝ, factorPDF p z = 1 := by
  have hv_ne : factorVar p ≠ 0 := (factorVar_pos p).ne'
  have heq : (fun z : ℝ => factorPDF p z) =
      fun z : ℝ => (Real.sqrt (2 * Real.pi * factorVar p))⁻¹ *
        Real.exp (-(2 * factorVar p)⁻¹ * z ^ 2) := by
    funext z; unfold factorPDF; congr 2; ring
  rw [heq, integral_const_mul, integral_gaussian (2 * factorVar p)⁻¹]
  have hdiv : Real.pi / (2 * factorVar p)⁻¹ = 2 * Real.pi * factorVar p := by
    field_simp [hv_ne]
  rw [hdiv]
  have hne : Real.sqrt (2 * Real.pi * factorVar p) ≠ 0 := by
    have hpi := Real.pi_pos; have hv := factorVar_pos p; positivity
  exact inv_mul_cancel₀ hne

/-- Null Gaussian convolution `u_d(z) = ∫ d(z + y) φ(y) dy` (eq. `eq:uv-d`). -/
noncomputable def convNull (d : ℝ → ℝ) (z : ℝ) : ℝ :=
  respNullRej (fun y => d (z + y))

/-- Alternative Gaussian convolution `v_d(z) = ∫ d(z + a + y) φ(y) dy` (eq. `eq:uv-d`). -/
noncomputable def convAlt (c : CurveParams) (d : ℝ → ℝ) (z : ℝ) : ℝ :=
  respAltRej c (fun y => d (z + y))

/-- Mixture Gaussian convolution `p_d(z) = π₀ u_d(z) + π₁ v_d(z)` (eq. `eq:p-d`). -/
noncomputable def convMix (c : CurveParams) (d : ℝ → ℝ) (z : ℝ) : ℝ :=
  respMixRej c (fun y => d (z + y))

theorem convNull_eq_shift {d : ℝ → ℝ} (hd : IsResponse d) (z : ℝ) :
    convNull d z = ∫ x : ℝ, d x * stdNormalPDF (x - z) := by
  unfold convNull respNullRej
  have hf : Integrable (fun x : ℝ => d x * stdNormalPDF (x - z)) := hd.integrable_mul_pdf_shift z
  have heq : (fun y : ℝ => d (y + z) * stdNormalPDF ((y + z) - z)) =
      fun y => d (z + y) * stdNormalPDF y := by
    funext y
    have h1 : y + z = z + y := add_comm y z
    have h2 : y + z - z = y := by ring
    rw [h2, h1]
  have hfz : Integrable (fun y : ℝ => d (y + z) * stdNormalPDF ((y + z) - z)) := by
    rw [heq]
    exact (hd.shift z).integrable_mul_pdf
  have htr := integral_add_right_eq_self_of_integrable z hf hfz
  rw [heq] at htr
  exact htr

theorem convAlt_eq_shift (c : CurveParams) {d : ℝ → ℝ} (hd : IsResponse d) (z : ℝ) :
    convAlt c d z = ∫ x : ℝ, d x * stdNormalPDF (x - (z + c.a)) := by
  unfold convAlt respAltRej
  have hf : Integrable (fun x : ℝ => d x * stdNormalPDF (x - (z + c.a))) :=
    hd.integrable_mul_pdf_shift (z + c.a)
  have hfz : Integrable (fun y : ℝ => d (y + z) * stdNormalPDF ((y + z) - (z + c.a))) := by
    have heq : (fun y : ℝ => d (y + z) * stdNormalPDF ((y + z) - (z + c.a))) =
        fun y => d (z + y) * stdNormalPDF (y - c.a) := by
      funext y; rw [add_comm y z]; congr 2; ring
    rw [heq]
    exact (hd.shift z).integrable_mul_pdf_shift c.a
  have htr := integral_add_right_eq_self_of_integrable z hf hfz
  have heq : (fun y : ℝ => d (y + z) * stdNormalPDF (y + z - (z + c.a))) =
      fun y => d (z + y) * stdNormalPDF (y - c.a) := by
    funext y; rw [add_comm y z]; congr 2; ring
  rw [heq] at htr
  exact htr

/-- Uniform `2 M`-Lipschitz bound `|u_d(z₁) - u_d(z₂)| ≤ 2 (2π)^{-1/2} |z₁ - z₂|` via
exact Gaussian total-variation integration. -/
theorem convNull_abs_sub_le {d : ℝ → ℝ} (hd : IsResponse d) (z₁ z₂ : ℝ) :
    |convNull d z₁ - convNull d z₂| ≤ 2 * stdNormalPeak * |z₁ - z₂| := by
  have hordered : ∀ a b : ℝ, a ≤ b →
      |convNull d a - convNull d b| ≤ 2 * stdNormalPeak * (b - a) := by
    intro a b hab
    rw [convNull_eq_shift hd a, convNull_eq_shift hd b,
      ← integral_sub (hd.integrable_mul_pdf_shift a) (hd.integrable_mul_pdf_shift b)]
    have hdiff_int : Integrable (fun x : ℝ => stdNormalPDF (x - a) - stdNormalPDF (x - b)) :=
      (integrable_stdNormalPDF_shift a).sub (integrable_stdNormalPDF_shift b)
    have hdiff_abs_int : Integrable (fun x : ℝ => |stdNormalPDF (x - a) - stdNormalPDF (x - b)|) := by
      simpa only [Real.norm_eq_abs] using hdiff_int.norm
    have hstep1 : |∫ x : ℝ, (d x * stdNormalPDF (x - a) - d x * stdNormalPDF (x - b))| ≤
        ∫ x : ℝ, |stdNormalPDF (x - a) - stdNormalPDF (x - b)| := by
      have hd_diff_int :
          Integrable (fun x : ℝ => d x * stdNormalPDF (x - a) - d x * stdNormalPDF (x - b)) :=
        (hd.integrable_mul_pdf_shift a).sub (hd.integrable_mul_pdf_shift b)
      have hd_diff_abs_int :
          Integrable (fun x : ℝ => |d x * stdNormalPDF (x - a) - d x * stdNormalPDF (x - b)|) := by
        simpa only [Real.norm_eq_abs] using hd_diff_int.norm
      calc |∫ x : ℝ, (d x * stdNormalPDF (x - a) - d x * stdNormalPDF (x - b))|
          ≤ ∫ x : ℝ, |d x * stdNormalPDF (x - a) - d x * stdNormalPDF (x - b)| := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm
                (fun x : ℝ => d x * stdNormalPDF (x - a) - d x * stdNormalPDF (x - b))
        _ ≤ ∫ x : ℝ, |stdNormalPDF (x - a) - stdNormalPDF (x - b)| := by
            refine integral_mono hd_diff_abs_int hdiff_abs_int fun x => ?_
            have hfac : d x * stdNormalPDF (x - a) - d x * stdNormalPDF (x - b) =
                d x * (stdNormalPDF (x - a) - stdNormalPDF (x - b)) := by ring
            rw [hfac, abs_mul, abs_of_nonneg (hd.2 x).1]
            nlinarith [(hd.2 x).2, abs_nonneg (stdNormalPDF (x - a) - stdNormalPDF (x - b))]
    set m : ℝ := (a + b) / 2
    have hdisj : Disjoint (Set.Iic m) (Set.Ioi m) :=
      Set.disjoint_left.mpr (fun _ hx1 hx2 => not_lt_of_ge (Set.mem_Iic.mp hx1) (Set.mem_Ioi.mp hx2))
    have hunion : Set.Iic m ∪ Set.Ioi m = Set.univ := by
      ext x
      simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ioi, Set.mem_univ, iff_true]
      exact le_or_gt x m
    have hsplit : ∫ x : ℝ, |stdNormalPDF (x - a) - stdNormalPDF (x - b)| =
        (∫ x in Set.Iic m, |stdNormalPDF (x - a) - stdNormalPDF (x - b)|) +
        (∫ x in Set.Ioi m, |stdNormalPDF (x - a) - stdNormalPDF (x - b)|) := by
      rw [← setIntegral_univ, ← hunion]
      exact setIntegral_union hdisj measurableSet_Ioi
        hdiff_abs_int.integrableOn hdiff_abs_int.integrableOn
    have hleft : ∫ x in Set.Iic m, |stdNormalPDF (x - a) - stdNormalPDF (x - b)| =
        (∫ x in Set.Iic m, stdNormalPDF (x - a)) - (∫ x in Set.Iic m, stdNormalPDF (x - b)) := by
      have hcongr : ∫ x in Set.Iic m, |stdNormalPDF (x - a) - stdNormalPDF (x - b)| =
          ∫ x in Set.Iic m, (stdNormalPDF (x - a) - stdNormalPDF (x - b)) := by
        refine setIntegral_congr_fun measurableSet_Iic fun x hx => ?_
        have hsq : (x - a) ^ 2 ≤ (x - b) ^ 2 := by
          have hx' : x ≤ m := Set.mem_Iic.mp hx
          dsimp [m] at hx'
          nlinarith
        have hpdf : stdNormalPDF (x - b) ≤ stdNormalPDF (x - a) := by
          unfold stdNormalPDF
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) stdNormalPeak_pos.le
        exact abs_of_nonneg (sub_nonneg.mpr hpdf)
      rw [hcongr, integral_sub (integrable_stdNormalPDF_shift a).integrableOn
        (integrable_stdNormalPDF_shift b).integrableOn]
    have hright : ∫ x in Set.Ioi m, |stdNormalPDF (x - a) - stdNormalPDF (x - b)| =
        (∫ x in Set.Ioi m, stdNormalPDF (x - b)) - (∫ x in Set.Ioi m, stdNormalPDF (x - a)) := by
      have hcongr : ∫ x in Set.Ioi m, |stdNormalPDF (x - a) - stdNormalPDF (x - b)| =
          ∫ x in Set.Ioi m, (stdNormalPDF (x - b) - stdNormalPDF (x - a)) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
        have hsq : (x - b) ^ 2 ≤ (x - a) ^ 2 := by
          have hx' : m < x := Set.mem_Ioi.mp hx
          dsimp [m] at hx'
          nlinarith
        have hpdf : stdNormalPDF (x - a) ≤ stdNormalPDF (x - b) := by
          unfold stdNormalPDF
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) stdNormalPeak_pos.le
        rw [abs_sub_comm]
        exact abs_of_nonneg (sub_nonneg.mpr hpdf)
      rw [hcongr, integral_sub (integrable_stdNormalPDF_shift b).integrableOn
        (integrable_stdNormalPDF_shift a).integrableOn]
    have hIic_eval : ∀ z : ℝ, ∫ x in Set.Iic m, stdNormalPDF (x - z) = 1 - stdNormalTail (m - z) := by
      intro z
      have htot : ∫ x : ℝ, stdNormalPDF (x - z) =
          (∫ x in Set.Iic m, stdNormalPDF (x - z)) + (∫ x in Set.Ioi m, stdNormalPDF (x - z)) := by
        rw [← setIntegral_univ, ← hunion]
        exact setIntegral_union hdisj measurableSet_Ioi
          (integrable_stdNormalPDF_shift z).integrableOn
          (integrable_stdNormalPDF_shift z).integrableOn
      rw [integral_stdNormalPDF_shift z, ← stdNormalTail_sub_eq_shift m z] at htot
      linarith
    have htv : ∫ x : ℝ, |stdNormalPDF (x - a) - stdNormalPDF (x - b)| =
        2 * (stdNormalTail (m - b) - stdNormalTail (m - a)) := by
      rw [hsplit, hleft, hright, hIic_eval a, hIic_eval b,
        ← stdNormalTail_sub_eq_shift m a, ← stdNormalTail_sub_eq_shift m b]
      ring
    have htail_lip := stdNormalTail_abs_sub_le (m - b) (m - a)
    have hnonneg_tail : 0 ≤ stdNormalTail (m - b) - stdNormalTail (m - a) :=
      sub_nonneg.mpr (stdNormalTail_strictAnti.antitone (by linarith))
    rw [abs_of_nonneg hnonneg_tail] at htail_lip
    have habs_diff : |(m - b) - (m - a)| = b - a := by
      have : (m - b) - (m - a) = -(b - a) := by ring
      rw [this, abs_neg, abs_of_nonneg (sub_nonneg.mpr hab)]
    rw [habs_diff] at htail_lip
    linarith
  rcases le_total z₁ z₂ with h | h
  · have := hordered z₁ z₂ h
    rw [abs_sub_comm z₁ z₂, abs_of_nonneg (sub_nonneg.mpr h)]
    exact this
  · have := hordered z₂ z₁ h
    rw [abs_sub_comm (convNull d z₁), abs_of_nonneg (sub_nonneg.mpr h)]
    exact this

theorem continuous_convNull {d : ℝ → ℝ} (hd : IsResponse d) : Continuous (convNull d) := by
  rw [Metric.continuous_iff]
  intro z₀ ε hε
  set L : ℝ := 2 * stdNormalPeak + 1
  have hL_pos : 0 < L := by dsimp [L]; linarith [stdNormalPeak_pos]
  refine ⟨ε / L, div_pos hε hL_pos, fun z hz => ?_⟩
  rw [Real.dist_eq] at hz ⊢
  calc |convNull d z - convNull d z₀|
      ≤ 2 * stdNormalPeak * |z - z₀| := convNull_abs_sub_le hd z z₀
    _ ≤ L * |z - z₀| := by dsimp [L]; nlinarith [abs_nonneg (z - z₀)]
    _ < L * (ε / L) := mul_lt_mul_of_pos_left hz hL_pos
    _ = ε := by field_simp [hL_pos.ne']

theorem continuous_convAlt (c : CurveParams) {d : ℝ → ℝ} (hd : IsResponse d) :
    Continuous (convAlt c d) := by
  have heq : convAlt c d = fun z => convNull d (z + c.a) := by
    funext z
    rw [convAlt_eq_shift c hd, convNull_eq_shift hd]
  rw [heq]
  exact (continuous_convNull hd).comp (continuous_id.add continuous_const)

theorem continuous_convMix (c : CurveParams) {d : ℝ → ℝ} (hd : IsResponse d) :
    Continuous (convMix c d) := by
  have heq : convMix c d = fun z => c.pi0 * convNull d z + c.pi1 * convAlt c d z := rfl
  rw [heq]
  exact (continuous_const.mul (continuous_convNull hd)).add
    (continuous_const.mul (continuous_convAlt c hd))

theorem convNull_pos_of_nontrivial {d : ℝ → ℝ} (hd : IsNontrivialResponse d) (z : ℝ) :
    0 < convNull d z := by
  have hge := (respNullRej_bounds (hd.1.shift z)).1
  refine lt_of_le_of_ne hge (Ne.symm fun h0 => ?_)
  rw [convNull_eq_shift hd.1] at h0
  have hae : (fun x : ℝ => d x * stdNormalPDF (x - z)) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun x => mul_nonneg (hd.1.2 x).1 (stdNormalPDF_nonneg _))
      (hd.1.integrable_mul_pdf_shift z)).mp h0
  apply hd.2.1
  filter_upwards [hae] with x hx
  simp only [Pi.zero_apply] at hx ⊢
  exact (mul_eq_zero.mp hx).resolve_right (stdNormalPDF_pos _).ne'

theorem convNull_lt_one_of_nontrivial {d : ℝ → ℝ} (hd : IsNontrivialResponse d) (z : ℝ) :
    convNull d z < 1 := by
  have hle := (respNullRej_bounds (hd.1.shift z)).2
  refine lt_of_le_of_ne hle (fun h1 => ?_)
  have hzero : ∫ x : ℝ, (1 - d x) * stdNormalPDF (x - z) = 0 := by
    have hfun : (fun x : ℝ => (1 - d x) * stdNormalPDF (x - z)) =
        fun x => stdNormalPDF (x - z) - d x * stdNormalPDF (x - z) := by
      funext x; ring
    rw [hfun, integral_sub (integrable_stdNormalPDF_shift z) (hd.1.integrable_mul_pdf_shift z),
      integral_stdNormalPDF_shift z, ← convNull_eq_shift hd.1 z, h1, sub_self]
  have hint : Integrable (fun x : ℝ => (1 - d x) * stdNormalPDF (x - z)) := by
    have hfun : (fun x : ℝ => (1 - d x) * stdNormalPDF (x - z)) =
        fun x => stdNormalPDF (x - z) - d x * stdNormalPDF (x - z) := by
      funext x; ring
    rw [hfun]
    exact (integrable_stdNormalPDF_shift z).sub (hd.1.integrable_mul_pdf_shift z)
  have hae : (fun x : ℝ => (1 - d x) * stdNormalPDF (x - z)) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun x => mul_nonneg (sub_nonneg.mpr (hd.1.2 x).2) (stdNormalPDF_nonneg _))
      hint).mp hzero
  apply hd.2.2
  filter_upwards [hae] with x hx
  simp only [Pi.zero_apply] at hx
  have hsub0 : 1 - d x = 0 := (mul_eq_zero.mp hx).resolve_right (stdNormalPDF_pos _).ne'
  linarith

theorem convMix_pos_of_nontrivial (c : CurveParams) {d : ℝ → ℝ}
    (hd : IsNontrivialResponse d) (z : ℝ) :
    0 < convMix c d z := by
  have hu := convNull_pos_of_nontrivial hd z
  have hv : 0 ≤ convAlt c d z := (respAltRej_bounds c (hd.1.shift z)).1
  change 0 < c.pi0 * convNull d z + c.pi1 * convAlt c d z
  nlinarith [c.pi0_pos, c.hpi1_pos]

theorem convMix_lt_one_of_nontrivial (c : CurveParams) {d : ℝ → ℝ}
    (hd : IsNontrivialResponse d) (z : ℝ) :
    convMix c d z < 1 := by
  have hu := convNull_lt_one_of_nontrivial hd z
  have hv : convAlt c d z ≤ 1 := (respAltRej_bounds c (hd.1.shift z)).2
  have hsum := c.pi0_add_pi1
  have h1 : (1 : ℝ) = c.pi0 * 1 + c.pi1 * 1 := by linarith
  change c.pi0 * convNull d z + c.pi1 * convAlt c d z < 1
  nlinarith [c.pi0_pos, c.hpi1_pos]

open Classical in
/-- Factor-conditional FDR `q_d(z)` with endpoint conventions (eq. `eq:q-d`). -/
noncomputable def sepCondFdr (p : ModelParams) (d : ℝ → ℝ) (z : ℝ) : ℝ :=
  if d =ᵐ[volume] (0 : ℝ → ℝ) then 0
  else if d =ᵐ[volume] (fun _ => (1 : ℝ)) then p.pi0
  else respFdr p.toCurve (fun y => d (z + y))

open Classical in
/-- Factor-conditional FNR `r_d(z)` with endpoint conventions (eq. `eq:r-d`). -/
noncomputable def sepCondFnr (p : ModelParams) (d : ℝ → ℝ) (z : ℝ) : ℝ :=
  if d =ᵐ[volume] (0 : ℝ → ℝ) then p.pi1
  else if d =ᵐ[volume] (fun _ => (1 : ℝ)) then 0
  else respFnr p.toCurve (fun y => d (z + y))

/-- Limiting separable FDR `Q(d) = ∫ q_d(z) ν_ρ(dz)` (eq. `eq:QR-d`). -/
noncomputable def sepQ (p : ModelParams) (d : ℝ → ℝ) : ℝ :=
  ∫ z : ℝ, sepCondFdr p d z * factorPDF p z

/-- Limiting separable FNR `R(d) = ∫ r_d(z) ν_ρ(dz)` (eq. `eq:QR-d`). -/
noncomputable def sepR (p : ModelParams) (d : ℝ → ℝ) : ℝ :=
  ∫ z : ℝ, sepCondFnr p d z * factorPDF p z

/-- Limiting separable weighted value `J_κ = inf_{d ∈ D} {R(d) + κ Q(d)}` (eq. `eq:J-kappa`). -/
noncomputable def sepWeightedInf (p : ModelParams) (κ : ℝ) : ℝ :=
  sInf {v : ℝ | ∃ d : ℝ → ℝ, IsResponse d ∧ v = sepR p d + κ * sepQ p d}

theorem zero_not_ae_eq_one : ¬ ((0 : ℝ → ℝ) =ᵐ[volume] fun _ => (1 : ℝ)) := by
  intro hae
  have h1 : ∫ x in Set.Ioc (0 : ℝ) 1, (0 : ℝ) = ∫ x in Set.Ioc (0 : ℝ) 1, (1 : ℝ) := by
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [hae] with x hx _
    exact hx
  have hlhs : ∫ _x in Set.Ioc (0 : ℝ) 1, (0 : ℝ) = 0 := by simp
  have hrhs : ∫ _x in Set.Ioc (0 : ℝ) 1, (1 : ℝ) = 1 := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  linarith

theorem sepQ_zero (p : ModelParams) : sepQ p 0 = 0 := by
  unfold sepQ sepCondFdr
  simp

theorem sepR_zero (p : ModelParams) : sepR p 0 = p.pi1 := by
  unfold sepR sepCondFnr
  simp only [EventuallyEq.refl, ↓reduceIte, integral_const_mul, integral_factorPDF, mul_one]

theorem sepQ_one (p : ModelParams) : sepQ p (fun _ => 1) = p.pi0 := by
  unfold sepQ sepCondFdr
  have hne : ¬ ((fun _ : ℝ => (1 : ℝ)) =ᵐ[volume] (0 : ℝ → ℝ)) :=
    fun h => zero_not_ae_eq_one h.symm
  simp only [hne, ↓reduceIte, EventuallyEq.refl, integral_const_mul, integral_factorPDF, mul_one]

theorem sepR_one (p : ModelParams) : sepR p (fun _ => 1) = 0 := by
  unfold sepR sepCondFnr
  have hne : ¬ ((fun _ : ℝ => (1 : ℝ)) =ᵐ[volume] (0 : ℝ → ℝ)) :=
    fun h => zero_not_ae_eq_one h.symm
  simp [hne]

theorem sepCondFdr_nontrivial_props (p : ModelParams) {d : ℝ → ℝ}
    (hd : IsNontrivialResponse d) :
    Continuous (sepCondFdr p d) ∧ Continuous (sepCondFnr p d) ∧
    (∀ z : ℝ, 0 ≤ sepCondFdr p d z ∧ sepCondFdr p d z ≤ 1) ∧
    (∀ z : ℝ, 0 ≤ sepCondFnr p d z ∧ sepCondFnr p d z ≤ 1) := by
  have heqQ : sepCondFdr p d = fun z => p.pi0 * convNull d z / convMix p.toCurve d z := by
    funext z; unfold sepCondFdr; simp [hd.2.1, hd.2.2, respFdr, convNull, convMix]
  have heqR : sepCondFnr p d =
      fun z => p.pi1 * (1 - convAlt p.toCurve d z) / (1 - convMix p.toCurve d z) := by
    funext z; unfold sepCondFnr; simp [hd.2.1, hd.2.2, respFnr, convAlt, convMix]
  have hcontQ : Continuous (sepCondFdr p d) := by
    rw [heqQ]
    exact (continuous_const.mul (continuous_convNull hd.1)).div
      (continuous_convMix p.toCurve hd.1) (fun z => (convMix_pos_of_nontrivial p.toCurve hd z).ne')
  have hcontR : Continuous (sepCondFnr p d) := by
    rw [heqR]
    exact (continuous_const.mul (continuous_const.sub (continuous_convAlt p.toCurve hd.1))).div
      (continuous_const.sub (continuous_convMix p.toCurve hd.1))
      (fun z => (sub_pos.mpr (convMix_lt_one_of_nontrivial p.toCurve hd z)).ne')
  have hbQ : ∀ z : ℝ, 0 ≤ sepCondFdr p d z ∧ sepCondFdr p d z ≤ 1 := by
    intro z; rw [heqQ]
    have hm := convMix_pos_of_nontrivial p.toCurve hd z
    have hu : 0 ≤ convNull d z := (respNullRej_bounds (hd.1.shift z)).1
    have hv : 0 ≤ convAlt p.toCurve d z := (respAltRej_bounds p.toCurve (hd.1.shift z)).1
    constructor
    · exact div_nonneg (mul_nonneg p.pi0_pos.le hu) hm.le
    · rw [div_le_one hm]
      change p.pi0 * convNull d z ≤ p.pi0 * convNull d z + p.pi1 * convAlt p.toCurve d z
      nlinarith [p.hpi1_pos]
  have hbR : ∀ z : ℝ, 0 ≤ sepCondFnr p d z ∧ sepCondFnr p d z ≤ 1 := by
    intro z; rw [heqR]
    have h1m := sub_pos.mpr (convMix_lt_one_of_nontrivial p.toCurve hd z)
    have hu : convNull d z ≤ 1 := (respNullRej_bounds (hd.1.shift z)).2
    have hv : convAlt p.toCurve d z ≤ 1 := (respAltRej_bounds p.toCurve (hd.1.shift z)).2
    have hsum := p.pi0_add_pi1
    have h1 : (1 : ℝ) = p.pi0 * 1 + p.pi1 * 1 := by linarith
    constructor
    · exact div_nonneg (mul_nonneg p.hpi1_pos.le (sub_nonneg.mpr hv)) h1m.le
    · rw [div_le_one h1m]
      change p.pi1 * (1 - convAlt p.toCurve d z) ≤
        1 - (p.pi0 * convNull d z + p.pi1 * convAlt p.toCurve d z)
      nlinarith [p.pi0_pos]
  exact ⟨hcontQ, hcontR, hbQ, hbR⟩

/-! ### Variational lower bound and translation obstruction (Theorem 9.4 & Theorem 9.8(b)) -/

/-- **Theorem 9.4 (`thm:strict-separable-weighted-gap`, lower bound)**:
For every measurable response `d : ℝ → [0, 1]` and every `κ > 0`,
`R(d) + κ Q(d) ≥ H_κ`. -/
theorem sep_weighted_ge_oracle (p : ModelParams) {d : ℝ → ℝ} (hd : IsResponse d)
    {κ : ℝ} (hκ : 0 < κ) :
    oracleWeightedVal p.toCurve κ ≤ sepR p d + κ * sepQ p d := by
  by_cases h0 : d =ᵐ[volume] (0 : ℝ → ℝ)
  · have hQ : sepQ p d = 0 := by unfold sepQ sepCondFdr; simp [h0]
    have hR : sepR p d = p.pi1 := by
      unfold sepR sepCondFnr
      simp only [h0, ↓reduceIte, integral_const_mul, integral_factorPDF, mul_one]
    rw [hQ, hR, mul_zero, add_zero]
    exact le_trans (oracleWeightedVal_le_endpoints p.toCurve κ) (min_le_left _ _)
  · by_cases h1 : d =ᵐ[volume] (fun _ => (1 : ℝ))
    · have hQ : sepQ p d = p.pi0 := by
        unfold sepQ sepCondFdr
        simp only [h0, h1, ↓reduceIte, integral_const_mul, integral_factorPDF, mul_one]
      have hR : sepR p d = 0 := by unfold sepR sepCondFnr; simp [h0, h1]
      rw [hQ, hR, zero_add]
      exact le_trans (oracleWeightedVal_le_endpoints p.toCurve κ) (min_le_right _ _)
    · have hnt : IsNontrivialResponse d := ⟨hd, h0, h1⟩
      obtain ⟨hcontQ, hcontR, hbQ, hbR⟩ := sepCondFdr_nontrivial_props p hnt
      have hintQ : Integrable (fun z => sepCondFdr p d z * factorPDF p z) := by
        refine Integrable.mono' (integrable_factorPDF p)
          (hcontQ.mul (continuous_factorPDF p)).aestronglyMeasurable (ae_of_all _ fun z => ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (hbQ z).1 (factorPDF_nonneg p z))]
        nlinarith [(hbQ z).2, factorPDF_nonneg p z]
      have hintR : Integrable (fun z => sepCondFnr p d z * factorPDF p z) := by
        refine Integrable.mono' (integrable_factorPDF p)
          (hcontR.mul (continuous_factorPDF p)).aestronglyMeasurable (ae_of_all _ fun z => ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (hbR z).1 (factorPDF_nonneg p z))]
        nlinarith [(hbR z).2, factorPDF_nonneg p z]
      have hcomb : sepR p d + κ * sepQ p d =
          ∫ z : ℝ, (sepCondFnr p d z + κ * sepCondFdr p d z) * factorPDF p z := by
        unfold sepR sepQ
        rw [← integral_const_mul, ← integral_add hintR (hintQ.const_mul κ)]
        congr 1; funext z; ring
      have hH_int : oracleWeightedVal p.toCurve κ =
          ∫ z : ℝ, oracleWeightedVal p.toCurve κ * factorPDF p z := by
        rw [integral_const_mul, integral_factorPDF, mul_one]
      rw [hcomb, hH_int]
      have hint_rhs : Integrable (fun z : ℝ => (sepCondFnr p d z + κ * sepCondFdr p d z) * factorPDF p z) := by
        have hsum_int : Integrable (fun z : ℝ => sepCondFnr p d z * factorPDF p z +
            κ * (sepCondFdr p d z * factorPDF p z)) :=
          hintR.add (hintQ.const_mul κ)
        exact hsum_int.congr (ae_of_all _ fun z => by ring)
      refine integral_mono ((integrable_factorPDF p).const_mul _) hint_rhs fun z => ?_
      have hm0 := convMix_pos_of_nontrivial p.toCurve hnt z
      have hm1 := convMix_lt_one_of_nontrivial p.toCurve hnt z
      obtain ⟨tz, htz, _⟩ := existsUnique_rejProb_eq p.toCurve hm0 hm1
      have hnp := conditional_np_comparison p.toCurve (hd.shift z) htz hκ
      have hc_ge : oracleWeightedVal p.toCurve κ ≤ sepCondFnr p d z + κ * sepCondFdr p d z := by
        unfold sepCondFnr sepCondFdr
        simp only [h0, h1, ↓reduceIte]
        exact le_trans hnp.2.2.2.1.1 hnp.2.2.2.1.2
      exact mul_le_mul_of_nonneg_right hc_ge (factorPDF_nonneg p z)

/-- **Theorem 9.4 (`thm:strict-separable-weighted-gap`)**: `J_κ ≥ H_κ` for every `κ > 0`. -/
theorem sepWeightedInf_ge_oracle (p : ModelParams) {κ : ℝ} (hκ : 0 < κ) :
    oracleWeightedVal p.toCurve κ ≤ sepWeightedInf p κ := by
  unfold sepWeightedInf
  refine le_csInf ⟨sepR p 0 + κ * sepQ p 0, 0, isResponse_zero, rfl⟩ ?_
  rintro _ ⟨d, hd, rfl⟩
  exact sep_weighted_ge_oracle p hd hκ

/-- **Theorem 9.4 (`thm:strict-separable-weighted-gap`, endpoint equality)**:
If `H_κ = min {π₁, κ π₀}`, then `J_κ = H_κ`. -/
theorem sepWeightedInf_eq_of_endpoint (p : ModelParams) {κ : ℝ} (hκ : 0 < κ)
    (hH : oracleWeightedVal p.toCurve κ = min p.pi1 (κ * p.pi0)) :
    sepWeightedInf p κ = oracleWeightedVal p.toCurve κ := by
  apply le_antisymm _ (sepWeightedInf_ge_oracle p hκ)
  have hbdd : BddBelow {v : ℝ | ∃ d : ℝ → ℝ, IsResponse d ∧ v = sepR p d + κ * sepQ p d} :=
    ⟨oracleWeightedVal p.toCurve κ, by rintro _ ⟨d, hd, rfl⟩; exact sep_weighted_ge_oracle p hd hκ⟩
  rw [hH]
  rcases le_total p.pi1 (κ * p.pi0) with hle | hge
  · rw [min_eq_left hle]
    have hmem : p.pi1 ∈ {v : ℝ | ∃ d : ℝ → ℝ, IsResponse d ∧ v = sepR p d + κ * sepQ p d} :=
      ⟨0, isResponse_zero, by rw [sepR_zero, sepQ_zero, mul_zero, add_zero]⟩
    exact csInf_le hbdd hmem
  · rw [min_eq_right hge]
    have hmem : κ * p.pi0 ∈ {v : ℝ | ∃ d : ℝ → ℝ, IsResponse d ∧ v = sepR p d + κ * sepQ p d} :=
      ⟨fun _ => 1, isResponse_one, by rw [sepR_one, sepQ_one, zero_add]⟩
    exact csInf_le hbdd hmem

/-- Helper: a continuous function on `ℝ` that is `0` Lebesgue-almost everywhere vanishes
identically. -/
private theorem continuous_eq_zero_of_ae_zero {f : ℝ → ℝ} (hf : Continuous f)
    (hae : f =ᵐ[volume] 0) (z₀ : ℝ) : f z₀ = 0 := by
  by_contra hne
  have hpos : 0 < |f z₀| := abs_pos.mpr hne
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hf.continuousAt (|f z₀| / 2) (by linarith)
  have hlow : ∀ z ∈ Set.Icc (z₀ - δ / 2) (z₀ + δ / 2), |f z₀| / 2 ≤ |f z| := by
    intro z hz
    have hdist : dist z z₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hz.1, hz.2]
    have hfz := hδ hdist
    rw [Real.dist_eq] at hfz
    have htri := abs_sub_abs_le_abs_sub (f z₀) (f z)
    rw [abs_sub_comm] at htri
    linarith
  have hle : z₀ - δ / 2 ≤ z₀ + δ / 2 := by linarith
  have hint_pos : 0 < ∫ z in Set.Ioc (z₀ - δ / 2) (z₀ + δ / 2), |f z| := by
    rw [← intervalIntegral.integral_of_le hle]
    have hconst : δ * (|f z₀| / 2) = ∫ _z in (z₀ - δ / 2)..(z₀ + δ / 2), (|f z₀| / 2) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hmono := intervalIntegral.integral_mono_on hle
      (continuous_const.intervalIntegrable (μ := volume) _ _)
      ((continuous_abs.comp hf).intervalIntegrable (μ := volume) _ _) hlow
    dsimp only [Function.comp_apply] at hmono
    have hprod_pos : 0 < δ * (|f z₀| / 2) := mul_pos hδ_pos (by linarith)
    linarith
  have hint_zero : ∫ z in Set.Ioc (z₀ - δ / 2) (z₀ + δ / 2), |f z| = 0 := by
    have h0 : ∫ _z in Set.Ioc (z₀ - δ / 2) (z₀ + δ / 2), (0 : ℝ) = 0 := by simp
    rw [← h0]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [hae] with z hz _
    simp only [Pi.zero_apply] at hz
    simp [hz]
  linarith

/-- **Translation Obstruction (Theorem 9.4 & Theorem 9.8(b) core)**:
For EVERY `κ > 0` and EVERY nontrivial measurable response `d`,
`R(d) + κ Q(d) > H_κ`. No non-constant raw-coordinate response can ever match the oracle
supporting line under Gaussian factor shifts. -/
theorem sep_weighted_strict_of_nontrivial (p : ModelParams) {d : ℝ → ℝ}
    (hd : IsNontrivialResponse d) {κ : ℝ} (hκ : 0 < κ) :
    oracleWeightedVal p.toCurve κ < sepR p d + κ * sepQ p d := by
  have hge := sep_weighted_ge_oracle p hd.1 hκ
  refine lt_of_le_of_ne hge (fun heq => ?_)
  obtain ⟨hcontQ, hcontR, hbQ, hbR⟩ := sepCondFdr_nontrivial_props p hd
  let cd : ℝ → ℝ := fun z => sepCondFnr p d z + κ * sepCondFdr p d z
  have hcont_cd : Continuous cd := hcontR.add (continuous_const.mul hcontQ)
  have hcd_ge : ∀ z : ℝ, oracleWeightedVal p.toCurve κ ≤ cd z := by
    intro z
    have hm0 := convMix_pos_of_nontrivial p.toCurve hd z
    have hm1 := convMix_lt_one_of_nontrivial p.toCurve hd z
    obtain ⟨tz, htz, _⟩ := existsUnique_rejProb_eq p.toCurve hm0 hm1
    have hnp := conditional_np_comparison p.toCurve (hd.1.shift z) htz hκ
    dsimp [cd]; unfold sepCondFnr sepCondFdr
    simp only [hd.2.1, hd.2.2, ↓reduceIte]
    exact le_trans hnp.2.2.2.1.1 hnp.2.2.2.1.2
  have hintQ : Integrable (fun z => sepCondFdr p d z * factorPDF p z) := by
    refine Integrable.mono' (integrable_factorPDF p)
      (hcontQ.mul (continuous_factorPDF p)).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hbQ z).1 (factorPDF_nonneg p z))]
    nlinarith [(hbQ z).2, factorPDF_nonneg p z]
  have hintR : Integrable (fun z => sepCondFnr p d z * factorPDF p z) := by
    refine Integrable.mono' (integrable_factorPDF p)
      (hcontR.mul (continuous_factorPDF p)).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hbR z).1 (factorPDF_nonneg p z))]
    nlinarith [(hbR z).2, factorPDF_nonneg p z]
  have hint_diff : Integrable (fun z => (cd z - oracleWeightedVal p.toCurve κ) * factorPDF p z) := by
    have hfun : (fun z => (cd z - oracleWeightedVal p.toCurve κ) * factorPDF p z) =
        fun z => (sepCondFnr p d z * factorPDF p z + κ * (sepCondFdr p d z * factorPDF p z)) -
          oracleWeightedVal p.toCurve κ * factorPDF p z := by
      funext z; dsimp [cd]; ring
    rw [hfun]
    exact (hintR.add (hintQ.const_mul κ)).sub ((integrable_factorPDF p).const_mul _)
  have hint_zero : ∫ z, (cd z - oracleWeightedVal p.toCurve κ) * factorPDF p z = 0 := by
    have hfun : (fun z => (cd z - oracleWeightedVal p.toCurve κ) * factorPDF p z) =
        fun z => (sepCondFnr p d z * factorPDF p z + κ * (sepCondFdr p d z * factorPDF p z)) -
          oracleWeightedVal p.toCurve κ * factorPDF p z := by
      funext z; dsimp [cd]; ring
    have hintQκ : Integrable (fun z : ℝ => κ * (sepCondFdr p d z * factorPDF p z)) :=
      hintQ.const_mul κ
    have hint_sum : Integrable (fun z : ℝ => sepCondFnr p d z * factorPDF p z +
        κ * (sepCondFdr p d z * factorPDF p z)) :=
      hintR.add hintQκ
    have hint_H : Integrable (fun z : ℝ => oracleWeightedVal p.toCurve κ * factorPDF p z) :=
      (integrable_factorPDF p).const_mul _
    rw [hfun, integral_sub hint_sum hint_H,
      integral_add hintR hintQκ, integral_const_mul, integral_const_mul,
      integral_factorPDF, mul_one]
    change (sepR p d + κ * sepQ p d) - oracleWeightedVal p.toCurve κ = 0
    linarith
  have hae_prod : (fun z => (cd z - oracleWeightedVal p.toCurve κ) * factorPDF p z) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun z => mul_nonneg (sub_nonneg.mpr (hcd_ge z)) (factorPDF_nonneg p z))
      hint_diff).mp hint_zero
  have hae_diff : (fun z => cd z - oracleWeightedVal p.toCurve κ) =ᵐ[volume] 0 := by
    filter_upwards [hae_prod] with z hz
    simp only [Pi.zero_apply] at hz ⊢
    exact (mul_eq_zero.mp hz).resolve_right (factorPDF_pos p z).ne'
  have hcd_const : ∀ z : ℝ, cd z = oracleWeightedVal p.toCurve κ := by
    intro z
    have h0 := continuous_eq_zero_of_ae_zero (hcont_cd.sub continuous_const) hae_diff z
    linarith
  -- Evaluate at z = 0: equality in Lemma 9.3 forces d =ᵐ 1_{[T, ∞)}
  have hm0 := convMix_pos_of_nontrivial p.toCurve hd 0
  have hm1 := convMix_lt_one_of_nontrivial p.toCurve hd 0
  obtain ⟨T, hT, _⟩ := existsUnique_rejProb_eq p.toCurve hm0 hm1
  have hnp0 := conditional_np_comparison p.toCurve (hd.1.shift 0) hT hκ
  have hcd0 : respFnr p.toCurve (fun y => d (0 + y)) +
      κ * respFdr p.toCurve (fun y => d (0 + y)) = oracleWeightedVal p.toCurve κ := by
    have := hcd_const 0
    dsimp [cd] at this; unfold sepCondFnr sepCondFdr at this
    simp only [hd.2.1, hd.2.2, ↓reduceIte] at this
    exact this
  have hnp0_eq : respFnr p.toCurve (fun y => d (0 + y)) +
      κ * respFdr p.toCurve (fun y => d (0 + y)) =
      oracleFnr p.toCurve T + κ * oracleFdr p.toCurve T :=
    le_antisymm (by linarith [hnp0.2.2.2.1.1]) hnp0.2.2.2.1.2
  have hd_thresh : d =ᵐ[volume] Set.indicator (Set.Ici T) (fun _ : ℝ => (1 : ℝ)) := by
    have h0' := hnp0.2.2.2.2.mp hnp0_eq
    have hshift0 : (fun y : ℝ => d (0 + y)) = d := by funext y; simp
    rwa [hshift0] at h0'
  -- Compute u_d(z), v_d(z), c_d(z) explicitly at every z ∈ ℝ
  have hthresh_eval : ∀ z : ℝ,
      oracleFnr p.toCurve (T - z) + κ * oracleFdr p.toCurve (T - z) =
        oracleWeightedVal p.toCurve κ := by
    intro z
    have hd_oi : d =ᵐ[volume] Set.indicator (Set.Ioi T) (fun _ : ℝ => (1 : ℝ)) :=
      hd_thresh.trans (indicator_Ioi_ae_eq_Ici T).symm
    have hu_z : convNull d z = stdNormalTail (T - z) := by
      rw [convNull_eq_shift hd.1 z]
      have hcongr : ∫ x : ℝ, d x * stdNormalPDF (x - z) =
          ∫ x : ℝ, (Set.Ioi T).indicator (fun x => stdNormalPDF (x - z)) x := by
        refine integral_congr_ae ?_
        filter_upwards [hd_oi] with x hx
        rw [hx]
        by_cases hmem : x ∈ Set.Ioi T <;> simp [hmem]
      rw [hcongr, integral_indicator measurableSet_Ioi, ← stdNormalTail_sub_eq_shift]
    have hv_z : convAlt p.toCurve d z = stdNormalTail ((T - z) - p.toCurve.a) := by
      rw [convAlt_eq_shift p.toCurve hd.1 z]
      have hcongr : ∫ x : ℝ, d x * stdNormalPDF (x - (z + p.toCurve.a)) =
          ∫ x : ℝ, (Set.Ioi T).indicator (fun x => stdNormalPDF (x - (z + p.toCurve.a))) x := by
        refine integral_congr_ae ?_
        filter_upwards [hd_oi] with x hx
        rw [hx]
        by_cases hmem : x ∈ Set.Ioi T <;> simp [hmem]
      rw [hcongr, integral_indicator measurableSet_Ioi, ← stdNormalTail_sub_eq_shift]
      congr 1; ring
    have hm_z : convMix p.toCurve d z = rejProb p.toCurve (T - z) := by
      change p.pi0 * convNull d z + p.pi1 * convAlt p.toCurve d z = rejProb p.toCurve (T - z)
      rw [hu_z, hv_z]; rfl
    have hq_z : sepCondFdr p d z = oracleFdr p.toCurve (T - z) := by
      unfold sepCondFdr; simp only [hd.2.1, hd.2.2, ↓reduceIte]
      change p.pi0 * convNull d z / convMix p.toCurve d z = _
      rw [hu_z, hm_z]; rfl
    have hr_z : sepCondFnr p d z = oracleFnr p.toCurve (T - z) := by
      unfold sepCondFnr; simp only [hd.2.1, hd.2.2, ↓reduceIte]
      change p.pi1 * (1 - convAlt p.toCurve d z) / (1 - convMix p.toCurve d z) = _
      rw [hv_z, hm_z, ← stdNormalCDF_eq_one_sub_tail, ← accProb_eq_one_sub_rejProb]; rfl
    have := hcd_const z
    dsimp [cd] at this
    rw [hq_z, hr_z] at this
    exact this
  -- Thus t ↦ r_a(t) + κ q_a(t) is constant on ℝ, contradicting Lemma 9.7
  have hconst_all : ∀ t : ℝ,
      oracleFnr p.toCurve t + κ * oracleFdr p.toCurve t = oracleWeightedVal p.toCurve κ := by
    intro t
    have h := hthresh_eval (T - t)
    have heq' : T - (T - t) = t := by ring
    rwa [heq'] at h
  have hlim_top : Tendsto (fun t : ℝ => oracleFnr p.toCurve t + κ * oracleFdr p.toCurve t)
      atTop (nhds p.pi1) := by
    have h1 := oracleFnr_tendsto_atTop p.toCurve
    have h2 : Tendsto (fun t : ℝ => κ * oracleFdr p.toCurve t) atTop (nhds (κ * 0)) :=
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => κ) atTop (nhds κ)).mul
        (oracleFdr_tendsto_atTop p.toCurve)
    simpa using h1.add h2
  have hlim_bot : Tendsto (fun t : ℝ => oracleFnr p.toCurve t + κ * oracleFdr p.toCurve t)
      atBot (nhds (κ * p.pi0)) := by
    have h1 := oracleFnr_tendsto_atBot p.toCurve
    have h2 : Tendsto (fun t : ℝ => κ * oracleFdr p.toCurve t) atBot (nhds (κ * p.pi0)) :=
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => κ) atBot (nhds κ)).mul
        (oracleFdr_tendsto_atBot p.toCurve)
    simpa using h1.add h2
  have hH_pi1 : oracleWeightedVal p.toCurve κ = p.pi1 := by
    have hct : Tendsto (fun t : ℝ => oracleFnr p.toCurve t + κ * oracleFdr p.toCurve t)
        atTop (nhds (oracleWeightedVal p.toCurve κ)) := by
      simp_rw [hconst_all]; exact tendsto_const_nhds
    exact tendsto_nhds_unique hct hlim_top
  have hH_kpi0 : oracleWeightedVal p.toCurve κ = κ * p.pi0 := by
    have hcb : Tendsto (fun t : ℝ => oracleFnr p.toCurve t + κ * oracleFdr p.toCurve t)
        atBot (nhds (oracleWeightedVal p.toCurve κ)) := by
      simp_rw [hconst_all]; exact tendsto_const_nhds
    exact tendsto_nhds_unique hcb hlim_bot
  have hκ_eq : κ = kappa0 p.toCurve := by
    unfold kappa0; simp only [ModelParams.toCurve_pi1, ModelParams.toCurve_pi0]
    field_simp [p.pi0_pos.ne']
    linarith
  obtain ⟨t₀, ht₀⟩ := exists_threshold_above_chord p.toCurve
  have hgt := ht₀ t₀ le_rfl
  simp only [ModelParams.toCurve_pi1] at hgt
  have hEq0 := hconst_all t₀
  rw [hH_pi1, hκ_eq] at hEq0
  linarith

/-- **Theorem 9.4 (endpoint-strict consequence)**: Under the endpoint-strict condition
`H_κ < min {π₁, κ π₀}` (eq. `eq:nonendpoint-support-condition`), EVERY measurable response
`d : ℝ → [0, 1]` has `R(d) + κ Q(d) > H_κ`. -/
theorem sep_weighted_strict_of_endpoint_strict (p : ModelParams) {κ : ℝ} (hκ : 0 < κ)
    (hstrict : oracleWeightedVal p.toCurve κ < min p.pi1 (κ * p.pi0))
    {d : ℝ → ℝ} (hd : IsResponse d) :
    oracleWeightedVal p.toCurve κ < sepR p d + κ * sepQ p d := by
  by_cases h0 : d =ᵐ[volume] (0 : ℝ → ℝ)
  · have hQ : sepQ p d = 0 := by unfold sepQ sepCondFdr; simp [h0]
    have hR : sepR p d = p.pi1 := by
      unfold sepR sepCondFnr
      simp only [h0, ↓reduceIte, integral_const_mul, integral_factorPDF, mul_one]
    rw [hQ, hR, mul_zero, add_zero]
    exact lt_of_lt_of_le hstrict (min_le_left _ _)
  · by_cases h1 : d =ᵐ[volume] (fun _ => (1 : ℝ))
    · have hQ : sepQ p d = p.pi0 := by
        unfold sepQ sepCondFdr
        simp only [h0, h1, ↓reduceIte, integral_const_mul, integral_factorPDF, mul_one]
      have hR : sepR p d = 0 := by unfold sepR sepCondFnr; simp [h0, h1]
      rw [hQ, hR, zero_add]
      exact lt_of_lt_of_le hstrict (min_le_right _ _)
    · exact sep_weighted_strict_of_nontrivial p ⟨hd, h0, h1⟩ hκ

/-- Single-response strict domination at every interior level `α ∈ (0, π₀)`:
for every measurable response `d : ℝ → [0, 1]` with `Q(d) ≤ α`, one has `R(d) > B_a(α)`. -/
theorem sep_constrained_strict_domination (p : ModelParams)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < p.pi0)
    {d : ℝ → ℝ} (hd : IsResponse d) (hfeas : sepQ p d ≤ α) :
    oracleFrontier p.toCurve α < sepR p d := by
  by_cases h0 : d =ᵐ[volume] (0 : ℝ → ℝ)
  · have hR : sepR p d = p.pi1 := by
      unfold sepR sepCondFnr
      simp only [h0, ↓reduceIte, integral_const_mul, integral_factorPDF, mul_one]
    rw [hR, ← ModelParams.toCurve_pi1 p, ← oracleFrontier_zero p.toCurve]
    exact oracleFrontier_strictAntiOn p.toCurve
      ⟨le_rfl, p.pi0_pos.le⟩ ⟨hα0.le, hα1.le⟩ hα0
  · by_cases h1 : d =ᵐ[volume] (fun _ => (1 : ℝ))
    · have hQ : sepQ p d = p.pi0 := by
        unfold sepQ sepCondFdr
        simp only [h0, h1, ↓reduceIte, integral_const_mul, integral_factorPDF, mul_one]
      linarith
    · obtain ⟨κ, hκ_pos, _, hH_eq⟩ := exists_supporting_slope p.toCurve hα0 hα1
      have hstr := sep_weighted_strict_of_nontrivial p ⟨hd, h0, h1⟩ hκ_pos
      nlinarith

/-- Separable limiting risk set `G = {(Q(d), R(d)) : d ∈ D}` (Theorem 9.8 proof). -/
def sepRiskSet (p : ModelParams) : Set (ℝ × ℝ) :=
  {z | ∃ d : ℝ → ℝ, IsResponse d ∧ z = (sepQ p d, sepR p d)}

/-- **Theorem 9.8(b) (convex-hull strict domination over all shared-seed mixtures of `D`)**:
In the strict case (`∃ t, r_a(t) + κ₀ q_a(t) < π₁`), for EVERY interior level `α ∈ (0, π₀)`
and EVERY convex combination `(q, r) ∈ conv(G)` of separable response risks with `q ≤ α`,
one has `r > B_a(α)`. (In contrast, in the chord case (a), mixing `d = 0` and `d = 1` attains
`r = B_a(α) = ℓ(α)` inside `conv(G)`.) -/
theorem sep_hull_strict_domination (p : ModelParams)
    (hstrict_case : ∃ t : ℝ, oracleFnr p.toCurve t + kappa0 p.toCurve * oracleFdr p.toCurve t < p.pi1)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < p.pi0)
    {q r : ℝ} (hmem : (q, r) ∈ convexHull ℝ (sepRiskSet p)) (hfeas : q ≤ α) :
    oracleFrontier p.toCurve α < r := by
  obtain ⟨κ, hκ_pos, _, hH_eq⟩ := exists_supporting_slope p.toCurve hα0 hα1
  have hH_le_pi1 : oracleWeightedVal p.toCurve κ ≤ p.pi1 :=
    le_trans (oracleWeightedVal_le_endpoints p.toCurve κ) (min_le_left _ _)
  have hH_le_kpi0 : oracleWeightedVal p.toCurve κ ≤ κ * p.pi0 :=
    le_trans (oracleWeightedVal_le_endpoints p.toCurve κ) (min_le_right _ _)
  -- In Case (b), both endpoints cannot simultaneously equal H_κ
  have hnot_both : ¬ (oracleWeightedVal p.toCurve κ = p.pi1 ∧
      oracleWeightedVal p.toCurve κ = κ * p.pi0) := by
    rintro ⟨h1, h2⟩
    have hκ0 : κ = kappa0 p.toCurve := by
      unfold kappa0; simp only [ModelParams.toCurve_pi1, ModelParams.toCurve_pi0]
      field_simp [p.pi0_pos.ne']
      linarith
    obtain ⟨tbar, htbar⟩ := hstrict_case
    have hle := oracleWeightedVal_le_threshold p.toCurve κ (.finite tbar)
    rw [h1, hκ0] at hle
    exact not_lt_of_ge hle htbar
  by_contra hle_r
  push Not at hle_r
  have hL_le : r + κ * q ≤ oracleWeightedVal p.toCurve κ := by nlinarith
  -- Factor the convex-set avoidance lemma for a single candidate endpoint `e`
  have h_convex_avoid : ∀ e : ℝ × ℝ,
      oracleWeightedVal p.toCurve κ ≤ e.2 + κ * e.1 →
      (∀ z ∈ sepRiskSet p, oracleWeightedVal p.toCurve κ < z.2 + κ * z.1 ∨ z = e) →
      (q, r) = e := by
    intro e he_ge hdisj
    let C : Set (ℝ × ℝ) := {w | oracleWeightedVal p.toCurve κ < w.2 + κ * w.1 ∨ w = e}
    have hconv : Convex ℝ C := by
      intro u hu v hv a b ha hb hab
      have hu_ge : oracleWeightedVal p.toCurve κ ≤ u.2 + κ * u.1 := by
        rcases hu with hlt | rfl
        · exact hlt.le
        · exact he_ge
      have hv_ge : oracleWeightedVal p.toCurve κ ≤ v.2 + κ * v.1 := by
        rcases hv with hlt | rfl
        · exact hlt.le
        · exact he_ge
      rcases hu with hu_lt | rfl
      · rcases eq_or_lt_of_le ha with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          subst hb1; simpa using hv
        · left
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          have h1 : a * oracleWeightedVal p.toCurve κ < a * (u.2 + κ * u.1) :=
            mul_lt_mul_of_pos_left hu_lt ha_pos
          have h2 : b * oracleWeightedVal p.toCurve κ ≤ b * (v.2 + κ * v.1) :=
            mul_le_mul_of_nonneg_left hv_ge hb
          have h3 : oracleWeightedVal p.toCurve κ =
              a * oracleWeightedVal p.toCurve κ + b * oracleWeightedVal p.toCurve κ := by
            rw [← add_mul, hab, one_mul]
          have h4 : a * (u.2 + κ * u.1) + b * (v.2 + κ * v.1) =
              a * u.2 + b * v.2 + κ * (a * u.1 + b * v.1) := by ring
          linarith
      · rcases hv with hv_lt | rfl
        · rcases eq_or_lt_of_le hb with rfl | hb_pos
          · have ha1 : a = 1 := by linarith
            subst ha1; right; simp
          · left
            simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
            have h1 : a * oracleWeightedVal p.toCurve κ ≤ a * (u.2 + κ * u.1) :=
              mul_le_mul_of_nonneg_left hu_ge ha
            have h2 : b * oracleWeightedVal p.toCurve κ < b * (v.2 + κ * v.1) :=
              mul_lt_mul_of_pos_left hv_lt hb_pos
            have h3 : oracleWeightedVal p.toCurve κ =
                a * oracleWeightedVal p.toCurve κ + b * oracleWeightedVal p.toCurve κ := by
              rw [← add_mul, hab, one_mul]
            have h4 : a * (u.2 + κ * u.1) + b * (v.2 + κ * v.1) =
                a * u.2 + b * v.2 + κ * (a * u.1 + b * v.1) := by ring
            linarith
        · right
          ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
            <;> rw [← add_mul, hab, one_mul]
    have hqr_mem : (q, r) ∈ C := convexHull_min hdisj hconv hmem
    rcases hqr_mem with hlt | heq
    · linarith
    · exact heq
  by_cases hH1 : oracleWeightedVal p.toCurve κ = p.pi1
  · have hH2 : oracleWeightedVal p.toCurve κ < κ * p.pi0 :=
      lt_of_le_of_ne hH_le_kpi0 (fun h => hnot_both ⟨hH1, h⟩)
    have hqr_eq : (q, r) = (0, p.pi1) := by
      refine h_convex_avoid (0, p.pi1) (by simp [hH1]) ?_
      rintro z ⟨d, hd, rfl⟩
      by_cases h0 : d =ᵐ[volume] (0 : ℝ → ℝ)
      · right
        have hQ : sepQ p d = 0 := by unfold sepQ sepCondFdr; simp [h0]
        have hR : sepR p d = p.pi1 := by
          unfold sepR sepCondFnr
          simp only [h0, ↓reduceIte, integral_const_mul, integral_factorPDF, mul_one]
        exact Prod.ext hQ hR
      · by_cases h1 : d =ᵐ[volume] (fun _ => (1 : ℝ))
        · left
          have hQ : sepQ p d = p.pi0 := by
            unfold sepQ sepCondFdr
            simp only [h0, h1, ↓reduceIte, integral_const_mul, integral_factorPDF, mul_one]
          have hR : sepR p d = 0 := by unfold sepR sepCondFnr; simp [h0, h1]
          simpa [hQ, hR] using hH2
        · left
          exact sep_weighted_strict_of_nontrivial p ⟨hd, h0, h1⟩ hκ_pos
    have hr_eq : r = p.pi1 := congrArg Prod.snd hqr_eq
    have hlt_pi1 : oracleFrontier p.toCurve α < p.pi1 := by
      rw [← ModelParams.toCurve_pi1 p, ← oracleFrontier_zero p.toCurve]
      exact oracleFrontier_strictAntiOn p.toCurve
        ⟨le_rfl, p.pi0_pos.le⟩ ⟨hα0.le, hα1.le⟩ hα0
    linarith
  · have hH1_lt : oracleWeightedVal p.toCurve κ < p.pi1 := lt_of_le_of_ne hH_le_pi1 hH1
    have hqr_eq : (q, r) = (p.pi0, 0) := by
      refine h_convex_avoid (p.pi0, 0) (by simp [hH_le_kpi0]) ?_
      rintro z ⟨d, hd, rfl⟩
      by_cases h0 : d =ᵐ[volume] (0 : ℝ → ℝ)
      · left
        have hQ : sepQ p d = 0 := by unfold sepQ sepCondFdr; simp [h0]
        have hR : sepR p d = p.pi1 := by
          unfold sepR sepCondFnr
          simp only [h0, ↓reduceIte, integral_const_mul, integral_factorPDF, mul_one]
        simpa [hQ, hR] using hH1_lt
      · by_cases h1 : d =ᵐ[volume] (fun _ => (1 : ℝ))
        · right
          have hQ : sepQ p d = p.pi0 := by
            unfold sepQ sepCondFdr
            simp only [h0, h1, ↓reduceIte, integral_const_mul, integral_factorPDF, mul_one]
          have hR : sepR p d = 0 := by unfold sepR sepCondFnr; simp [h0, h1]
          exact Prod.ext hQ hR
        · left
          exact sep_weighted_strict_of_nontrivial p ⟨hd, h0, h1⟩ hκ_pos
    have hq_eq : q = p.pi0 := congrArg Prod.fst hqr_eq
    linarith

end GaussianFdrFnr
