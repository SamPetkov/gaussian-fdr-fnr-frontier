import GaussianFdrFnr.OracleCurve
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Hull
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convexified Oracle Frontier, Two-Point Representation, and Chord Dichotomy

This module formalizes:
- **Lemma 4.3 (`lem:two-point`)**: two-point representation of constrained boundary minimizers
  for any compact set `Γ ⊂ ℝ²` (`exists_twoPoint_minimizer`);
- **Definition 2.1 (`def:Ba`)**: convex hull `K_a = conv(Γ_a)` and lower-envelope frontier
  `B_a(α) = min {r : (q, r) ∈ K_a, q ≤ α}`;
- **Proposition 8.1 (`prop:boundaries`, frontier part)**: `B_a(0) = π₁` and `B_a(α) = 0` for
  `α ≥ π₀`;
- **Proposition 8.2 (`prop:geometry`)**: convexity, strict decrease on `[0, π₀]`, continuity on
  `[0, 1]`, active constraint `λ q_a(t₁) + (1 - λ) q_a(t₂) = α` for `0 < α < π₀`, and the
  affine-segment mixing weight `λ = (q₂ - α) / (q₂ - q₁)`;
- **Corollary 9.5 (`cor:supported-separable-gap`, touching-point & supporting-line identities)**
  and existence of a positive supporting slope `κ_* > 0` at every interior `α ∈ (0, π₀)`;
- **Lemma 9.7 (`lem:not-chord`)**: `r_a(t) + κ₀ q_a(t) > π₁` for all sufficiently large `t`, so
  `Γ_a` is not contained in a line;
- **Theorem 9.8 (`thm:gap-dichotomy`, algebraic criterion & oracle frontier dichotomy)**: exact
  identity `(s_t p_t / π₁) [r_a(t) + κ₀ q_a(t) - π₁] = (1 - w) F₁ G₀ + w F₁ G₁ - w F₀ (F₀ - F₁)`
  and exact equivalence between the chord case `B_a = ℓ` and the strict case `B_a < ℓ` on `(0, π₀)`.
-/

namespace GaussianFdrFnr

/-! ### General two-point constrained lower-envelope theorem (Lemma 4.3, `lem:two-point`) -/

/-- Set of two-point convex combinations of elements of `Γ ⊂ ℝ²`. -/
def twoPointHull (Γ : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {z | ∃ l ∈ Set.Icc (0 : ℝ) 1, ∃ p₁ ∈ Γ, ∃ p₂ ∈ Γ,
    z = (l * p₁.1 + (1 - l) * p₂.1, l * p₁.2 + (1 - l) * p₂.2)}

theorem subset_twoPointHull (Γ : Set (ℝ × ℝ)) : Γ ⊆ twoPointHull Γ := by
  intro p hp
  refine ⟨1, ⟨by norm_num, le_rfl⟩, p, hp, p, hp, ?_⟩
  ext <;> simp

theorem twoPointHull_subset_convexHull (Γ : Set (ℝ × ℝ)) :
    twoPointHull Γ ⊆ convexHull ℝ Γ := by
  rintro z ⟨l, hl, p₁, hp₁, p₂, hp₂, rfl⟩
  have hmem := (convex_convexHull ℝ Γ) (subset_convexHull ℝ Γ hp₁)
    (subset_convexHull ℝ Γ hp₂) hl.1 (sub_nonneg.mpr hl.2) (by ring)
  have heq : (l * p₁.1 + (1 - l) * p₂.1, l * p₁.2 + (1 - l) * p₂.2) =
      l • p₁ + (1 - l) • p₂ := by
    ext <;> simp
  rw [heq]
  exact hmem

theorem isCompact_twoPointHull {Γ : Set (ℝ × ℝ)} (hΓ : IsCompact Γ) :
    IsCompact (twoPointHull Γ) := by
  let f : ℝ × (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ := fun t =>
    (t.1 * t.2.1.1 + (1 - t.1) * t.2.2.1, t.1 * t.2.1.2 + (1 - t.1) * t.2.2.2)
  have hf : Continuous f := by
    refine Continuous.prodMk ?_ ?_
    · exact (continuous_fst.mul (continuous_fst.comp (continuous_fst.comp continuous_snd))).add
        ((continuous_const.sub continuous_fst).mul
          (continuous_fst.comp (continuous_snd.comp continuous_snd)))
    · exact (continuous_fst.mul (continuous_snd.comp (continuous_fst.comp continuous_snd))).add
        ((continuous_const.sub continuous_fst).mul
          (continuous_snd.comp (continuous_snd.comp continuous_snd)))
  have himg : f '' (Set.Icc (0 : ℝ) 1 ×ˢ (Γ ×ˢ Γ)) = twoPointHull Γ := by
    ext z
    simp only [Set.mem_image, Set.mem_prod, twoPointHull, Set.mem_setOf_eq]
    constructor
    · rintro ⟨⟨l, p₁, p₂⟩, ⟨hl, hp₁, hp₂⟩, rfl⟩
      exact ⟨l, hl, p₁, hp₁, p₂, hp₂, rfl⟩
    · rintro ⟨l, hl, p₁, hp₁, p₂, hp₂, rfl⟩
      exact ⟨⟨l, p₁, p₂⟩, ⟨hl, hp₁, hp₂⟩, rfl⟩
  rw [← himg]
  exact (isCompact_Icc.prod (hΓ.prod hΓ)).image hf

/-- Elementary 3-to-2 vertical pivot for sorted first coordinates `p₁.1 ≤ p₂.1 ≤ p₃.1`. -/
private theorem reduce_three_to_two_sorted {p₁ p₂ p₃ : ℝ × ℝ}
    (h12 : p₁.1 ≤ p₂.1) (h23 : p₂.1 ≤ p₃.1)
    {w₁ w₂ w₃ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃) (hsum : w₁ + w₂ + w₃ = 1) :
    ∃ l ∈ Set.Icc (0 : ℝ) 1, ∃ u ∈ ({p₁, p₂, p₃} : Set (ℝ × ℝ)),
      ∃ v ∈ ({p₁, p₂, p₃} : Set (ℝ × ℝ)),
        l * u.1 + (1 - l) * v.1 = w₁ * p₁.1 + w₂ * p₂.1 + w₃ * p₃.1 ∧
        l * u.2 + (1 - l) * v.2 ≤ w₁ * p₁.2 + w₂ * p₂.2 + w₃ * p₃.2 := by
  set x : ℝ := w₁ * p₁.1 + w₂ * p₂.1 + w₃ * p₃.1
  set y : ℝ := w₁ * p₁.2 + w₂ * p₂.2 + w₃ * p₃.2
  have hx_ge : p₁.1 ≤ x := by
    dsimp [x]
    have h1 : p₁.1 = w₁ * p₁.1 + w₂ * p₁.1 + w₃ * p₁.1 := by
      calc p₁.1 = (w₁ + w₂ + w₃) * p₁.1 := by rw [hsum, one_mul]
        _ = w₁ * p₁.1 + w₂ * p₁.1 + w₃ * p₁.1 := by ring
    nlinarith
  have hx_le : x ≤ p₃.1 := by
    dsimp [x]
    have h3 : p₃.1 = w₁ * p₃.1 + w₂ * p₃.1 + w₃ * p₃.1 := by
      calc p₃.1 = (w₁ + w₂ + w₃) * p₃.1 := by rw [hsum, one_mul]
        _ = w₁ * p₃.1 + w₂ * p₃.1 + w₃ * p₃.1 := by ring
    nlinarith
  by_cases h13 : p₁.1 = p₃.1
  · have h12eq : p₁.1 = p₂.1 := le_antisymm h12 (by linarith)
    have hx_eq : x = p₁.1 := by dsimp [x]; nlinarith
    have hcomb_y : ∀ m : ℝ, m ≤ p₁.2 → m ≤ p₂.2 → m ≤ p₃.2 → m ≤ y := by
      intro m hm1 hm2 hm3
      dsimp [y]
      have hm : m = w₁ * m + w₂ * m + w₃ * m := by
        calc m = (w₁ + w₂ + w₃) * m := by rw [hsum, one_mul]
          _ = w₁ * m + w₂ * m + w₃ * m := by ring
      nlinarith
    rcases le_total p₁.2 p₂.2 with hy12 | hy21
    · rcases le_total p₁.2 p₃.2 with hy13 | hy31
      · refine ⟨1, ⟨by norm_num, le_rfl⟩, p₁, by simp, p₁, by simp, ?_, ?_⟩
        · simp [hx_eq]
        · simpa using hcomb_y p₁.2 le_rfl hy12 hy13
      · refine ⟨1, ⟨by norm_num, le_rfl⟩, p₃, by simp, p₃, by simp, ?_, ?_⟩
        · simp [hx_eq, h13]
        · simpa using hcomb_y p₃.2 hy31 (le_trans hy31 hy12) le_rfl
    · rcases le_total p₂.2 p₃.2 with hy23 | hy32
      · refine ⟨1, ⟨by norm_num, le_rfl⟩, p₂, by simp, p₂, by simp, ?_, ?_⟩
        · simp [hx_eq, h12eq]
        · simpa using hcomb_y p₂.2 hy21 le_rfl hy23
      · refine ⟨1, ⟨by norm_num, le_rfl⟩, p₃, by simp, p₃, by simp, ?_, ?_⟩
        · simp [hx_eq, h13]
        · simpa using hcomb_y p₃.2 (le_trans hy32 hy21) hy32 le_rfl
  · have h13lt : p₁.1 < p₃.1 := lt_of_le_of_ne (le_trans h12 h23) h13
    have hden13 : 0 < p₃.1 - p₁.1 := sub_pos.mpr h13lt
    by_cases hchord : (p₃.1 - p₂.1) * p₁.2 + (p₂.1 - p₁.1) * p₃.2 ≤ (p₃.1 - p₁.1) * p₂.2
    · set a : ℝ := (p₃.1 - p₂.1) / (p₃.1 - p₁.1)
      have ha0 : 0 ≤ a := div_nonneg (sub_nonneg.mpr h23) hden13.le
      have ha1 : a ≤ 1 := (div_le_one hden13).mpr (by linarith)
      set l : ℝ := w₁ + w₂ * a
      have hl0 : 0 ≤ l := by dsimp [l]; nlinarith
      have hl1 : l ≤ 1 := by dsimp [l]; nlinarith
      refine ⟨l, ⟨hl0, hl1⟩, p₁, by simp, p₃, by simp, ?_, ?_⟩
      · have ha_x : a * p₁.1 + (1 - a) * p₃.1 = p₂.1 := by
          dsimp [a]; field_simp [hden13.ne']; ring
        have h1ml : 1 - l = w₃ + w₂ * (1 - a) := by dsimp [l]; linarith
        rw [h1ml]
        dsimp [l, x]
        nlinarith
      · have ha_y : a * p₁.2 + (1 - a) * p₃.2 ≤ p₂.2 := by
          have hmul : (p₃.1 - p₁.1) * (a * p₁.2 + (1 - a) * p₃.2) =
              (p₃.1 - p₂.1) * p₁.2 + (p₂.1 - p₁.1) * p₃.2 := by
            dsimp [a]; field_simp [hden13.ne']; ring
          nlinarith
        have h1ml : 1 - l = w₃ + w₂ * (1 - a) := by dsimp [l]; linarith
        rw [h1ml]
        dsimp [l, y]
        nlinarith
    · push Not at hchord
      rcases le_or_gt x p₂.1 with hx2 | hx2
      · by_cases h12eq : p₁.1 = p₂.1
        · have hw3 : w₃ = 0 := by
            dsimp [x] at hx2
            have heq : w₁ * p₁.1 + w₂ * p₂.1 + w₃ * p₃.1 - p₂.1 = w₃ * (p₃.1 - p₂.1) := by
              rw [h12eq]
              have hw1 : w₁ = 1 - w₂ - w₃ := by linarith
              rw [hw1]; ring
            nlinarith
          refine ⟨w₁, ⟨hw₁, by linarith⟩, p₁, by simp, p₂, by simp, ?_, ?_⟩
          · dsimp [x]; nlinarith
          · dsimp [y]
            have hw2 : w₂ = 1 - w₁ := by linarith
            rw [hw2, hw3]
            linarith
        · have h12lt : p₁.1 < p₂.1 := lt_of_le_of_ne h12 h12eq
          have hden12 : 0 < p₂.1 - p₁.1 := sub_pos.mpr h12lt
          set l : ℝ := (p₂.1 - x) / (p₂.1 - p₁.1)
          have hl0 : 0 ≤ l := div_nonneg (sub_nonneg.mpr hx2) hden12.le
          have hl1 : l ≤ 1 := (div_le_one hden12).mpr (by linarith)
          refine ⟨l, ⟨hl0, hl1⟩, p₁, by simp, p₂, by simp, ?_, ?_⟩
          · dsimp [l]; field_simp [hden12.ne']; ring
          · have hmul : (p₂.1 - p₁.1) * (l * p₁.2 + (1 - l) * p₂.2) =
                (p₂.1 - x) * p₁.2 + (x - p₁.1) * p₂.2 := by
              dsimp [l]; field_simp [hden12.ne']; ring
            have hstep : (p₂.1 - x) * p₁.2 + (x - p₁.1) * p₂.2 ≤ (p₂.1 - p₁.1) * y := by
              have hdiff : (p₂.1 - p₁.1) * y - ((p₂.1 - x) * p₁.2 + (x - p₁.1) * p₂.2) =
                  w₃ * ((p₂.1 - p₁.1) * p₃.2 + (p₃.1 - p₂.1) * p₁.2 - (p₃.1 - p₁.1) * p₂.2) := by
                dsimp [x, y]
                have h1 : w₁ = 1 - w₂ - w₃ := by linarith
                rw [h1]
                ring
              nlinarith
            nlinarith
      · have h23lt : p₂.1 < p₃.1 := lt_of_lt_of_le hx2 hx_le
        have hden23 : 0 < p₃.1 - p₂.1 := sub_pos.mpr h23lt
        set l : ℝ := (p₃.1 - x) / (p₃.1 - p₂.1)
        have hl0 : 0 ≤ l := div_nonneg (sub_nonneg.mpr hx_le) hden23.le
        have hl1 : l ≤ 1 := (div_le_one hden23).mpr (by linarith)
        refine ⟨l, ⟨hl0, hl1⟩, p₂, by simp, p₃, by simp, ?_, ?_⟩
        · dsimp [l]; field_simp [hden23.ne']; ring
        · have hmul : (p₃.1 - p₂.1) * (l * p₂.2 + (1 - l) * p₃.2) =
              (p₃.1 - x) * p₂.2 + (x - p₂.1) * p₃.2 := by
            dsimp [l]; field_simp [hden23.ne']; ring
          have hstep : (p₃.1 - x) * p₂.2 + (x - p₂.1) * p₃.2 ≤ (p₃.1 - p₂.1) * y := by
            have hdiff : (p₃.1 - p₂.1) * y - ((p₃.1 - x) * p₂.2 + (x - p₂.1) * p₃.2) =
                w₁ * ((p₃.1 - p₂.1) * p₁.2 + (p₂.1 - p₁.1) * p₃.2 - (p₃.1 - p₁.1) * p₂.2) := by
              dsimp [x, y]
              have h3 : w₃ = 1 - w₁ - w₂ := by linarith
              rw [h3]
              ring
            nlinarith
          nlinarith

/-- Unsorted 3-to-2 vertical pivot on any three points of `ℝ²`. -/
theorem reduce_three_to_two (p₁ p₂ p₃ : ℝ × ℝ) {w₁ w₂ w₃ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃) (hsum : w₁ + w₂ + w₃ = 1) :
    ∃ l ∈ Set.Icc (0 : ℝ) 1, ∃ u ∈ ({p₁, p₂, p₃} : Set (ℝ × ℝ)),
      ∃ v ∈ ({p₁, p₂, p₃} : Set (ℝ × ℝ)),
        l * u.1 + (1 - l) * v.1 = w₁ * p₁.1 + w₂ * p₂.1 + w₃ * p₃.1 ∧
        l * u.2 + (1 - l) * v.2 ≤ w₁ * p₁.2 + w₂ * p₂.2 + w₃ * p₃.2 := by
  rcases le_total p₁.1 p₂.1 with h12 | h21
  · rcases le_total p₂.1 p₃.1 with h23 | h32
    · exact reduce_three_to_two_sorted h12 h23 hw₁ hw₂ hw₃ hsum
    · rcases le_total p₁.1 p₃.1 with h13 | h31
      · obtain ⟨l, hl, u, hu, v, hv, hx, hy⟩ :=
          reduce_three_to_two_sorted h13 h32 hw₁ hw₃ hw₂ (by linarith)
        refine ⟨l, hl, u, ?_, v, ?_, by linarith, by linarith⟩
        · rcases hu with rfl | rfl | rfl <;> simp
        · rcases hv with rfl | rfl | rfl <;> simp
      · obtain ⟨l, hl, u, hu, v, hv, hx, hy⟩ :=
          reduce_three_to_two_sorted h31 h12 hw₃ hw₁ hw₂ (by linarith)
        refine ⟨l, hl, u, ?_, v, ?_, by linarith, by linarith⟩
        · rcases hu with rfl | rfl | rfl <;> simp
        · rcases hv with rfl | rfl | rfl <;> simp
  · rcases le_total p₁.1 p₃.1 with h13 | h31
    · obtain ⟨l, hl, u, hu, v, hv, hx, hy⟩ :=
        reduce_three_to_two_sorted h21 h13 hw₂ hw₁ hw₃ (by linarith)
      refine ⟨l, hl, u, ?_, v, ?_, by linarith, by linarith⟩
      · rcases hu with rfl | rfl | rfl <;> simp
      · rcases hv with rfl | rfl | rfl <;> simp
    · rcases le_total p₂.1 p₃.1 with h23 | h32
      · obtain ⟨l, hl, u, hu, v, hv, hx, hy⟩ :=
          reduce_three_to_two_sorted h23 h31 hw₂ hw₃ hw₁ (by linarith)
        refine ⟨l, hl, u, ?_, v, ?_, by linarith, by linarith⟩
        · rcases hu with rfl | rfl | rfl <;> simp
        · rcases hv with rfl | rfl | rfl <;> simp
      · obtain ⟨l, hl, u, hu, v, hv, hx, hy⟩ :=
          reduce_three_to_two_sorted h32 h21 hw₃ hw₂ hw₁ (by linarith)
        refine ⟨l, hl, u, ?_, v, ?_, by linarith, by linarith⟩
        · rcases hu with rfl | rfl | rfl <;> simp
        · rcases hv with rfl | rfl | rfl <;> simp

/-- Every point of `conv(Γ)` lies vertically above a two-point convex combination of `Γ`. -/
theorem convexHull_subset_twoPoint_epigraph (Γ : Set (ℝ × ℝ)) {z : ℝ × ℝ}
    (hz : z ∈ convexHull ℝ Γ) :
    ∃ z' ∈ twoPointHull Γ, z'.1 = z.1 ∧ z'.2 ≤ z.2 := by
  let S : Set (ℝ × ℝ) := {w | ∃ w' ∈ twoPointHull Γ, w'.1 = w.1 ∧ w'.2 ≤ w.2}
  have hsub : Γ ⊆ S := fun p hp => ⟨p, subset_twoPointHull Γ hp, rfl, le_rfl⟩
  have hconv : Convex ℝ S := by
    intro z₁ hz₁ z₂ hz₂ a b ha hb hab
    rcases hz₁ with ⟨z₁', ⟨l₁, hl₁, p₁, hp₁, p₂, hp₂, rfl⟩, hx1, hy1⟩
    rcases hz₂ with ⟨z₂', ⟨l₂, hl₂, p₃, hp₃, p₄, hp₄, rfl⟩, hx2, hy2⟩
    set w₁ : ℝ := a * l₁
    set w₂ : ℝ := a * (1 - l₁)
    set w₃ : ℝ := b * l₂
    set w₄ : ℝ := b * (1 - l₂)
    have hw₁ : 0 ≤ w₁ := mul_nonneg ha hl₁.1
    have hw₂ : 0 ≤ w₂ := mul_nonneg ha (sub_nonneg.mpr hl₁.2)
    have hw₃ : 0 ≤ w₃ := mul_nonneg hb hl₂.1
    have hw₄ : 0 ≤ w₄ := mul_nonneg hb (sub_nonneg.mpr hl₂.2)
    have hsum4 : w₁ + w₂ + w₃ + w₄ = 1 := by dsimp [w₁, w₂, w₃, w₄]; linarith
    have hx_comb : (a • z₁ + b • z₂).1 =
        w₁ * p₁.1 + w₂ * p₂.1 + w₃ * p₃.1 + w₄ * p₄.1 := by
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      dsimp [w₁, w₂, w₃, w₄]
      nlinarith
    have hy_comb : w₁ * p₁.2 + w₂ * p₂.2 + w₃ * p₃.2 + w₄ * p₄.2 ≤
        (a • z₁ + b • z₂).2 := by
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      dsimp [w₁, w₂, w₃, w₄]
      nlinarith
    set s : ℝ := w₁ + w₂ + w₃
    by_cases hs0 : s = 0
    · have hw10 : w₁ = 0 := by dsimp [s] at hs0; linarith
      have hw20 : w₂ = 0 := by dsimp [s] at hs0; linarith
      have hw30 : w₃ = 0 := by dsimp [s] at hs0; linarith
      have hw41 : w₄ = 1 := by dsimp [s] at hs0; linarith
      refine ⟨p₄, subset_twoPointHull Γ hp₄, ?_, ?_⟩
      · rw [hx_comb, hw10, hw20, hw30, hw41]; ring
      · have hle : p₄.2 ≤ (a • z₁ + b • z₂).2 := by
          rw [hw10, hw20, hw30, hw41] at hy_comb; linarith
        exact hle
    · have hs_pos : 0 < s := lt_of_le_of_ne (by dsimp [s]; linarith) (Ne.symm hs0)
      have hsum3 : w₁ / s + w₂ / s + w₃ / s = 1 := by
        rw [← add_div, ← add_div]
        exact div_self hs_pos.ne'
      obtain ⟨μ, hμ, u, hu, v, hv, hux, huy⟩ :=
        reduce_three_to_two p₁ p₂ p₃ (div_nonneg hw₁ hs_pos.le)
          (div_nonneg hw₂ hs_pos.le) (div_nonneg hw₃ hs_pos.le) hsum3
      have huΓ : u ∈ Γ := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
        rcases hu with rfl | rfl | rfl <;> assumption
      have hvΓ : v ∈ Γ := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl <;> assumption
      have hsum_final : s * μ + s * (1 - μ) + w₄ = 1 := by dsimp [s] at hsum4 ⊢; linarith
      obtain ⟨ν, hν, u', hu', v', hv', hfx, hfy⟩ :=
        reduce_three_to_two u v p₄ (mul_nonneg hs_pos.le hμ.1)
          (mul_nonneg hs_pos.le (sub_nonneg.mpr hμ.2)) hw₄ hsum_final
      have hu'Γ : u' ∈ Γ := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu'
        rcases hu' with rfl | rfl | rfl <;> assumption
      have hv'Γ : v' ∈ Γ := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv'
        rcases hv' with rfl | rfl | rfl <;> assumption
      refine ⟨(ν * u'.1 + (1 - ν) * v'.1, ν * u'.2 + (1 - ν) * v'.2),
        ⟨ν, hν, u', hu'Γ, v', hv'Γ, rfl⟩, ?_, ?_⟩
      · have hs_ux : s * (μ * u.1 + (1 - μ) * v.1) = w₁ * p₁.1 + w₂ * p₂.1 + w₃ * p₃.1 := by
          rw [hux]; field_simp [hs_pos.ne']
        rw [hx_comb, hfx]
        linarith
      · have hs_uy : s * (μ * u.2 + (1 - μ) * v.2) ≤ w₁ * p₁.2 + w₂ * p₂.2 + w₃ * p₃.2 := by
          have hmul := mul_le_mul_of_nonneg_left huy hs_pos.le
          have hrhs : s * (w₁ / s * p₁.2 + w₂ / s * p₂.2 + w₃ / s * p₃.2) =
              w₁ * p₁.2 + w₂ * p₂.2 + w₃ * p₃.2 := by field_simp [hs_pos.ne']
          linarith
        have hstep : s * μ * u.2 + s * (1 - μ) * v.2 + w₄ * p₄.2 ≤
            w₁ * p₁.2 + w₂ * p₂.2 + w₃ * p₃.2 + w₄ * p₄.2 := by linarith
        linarith
  exact convexHull_min hsub hconv hz

/-- **Lemma 4.3 (`lem:two-point`)**: For any compact set `Γ ⊂ ℝ²` and `α ∈ ℝ` with nonempty
feasible set `{z ∈ conv(Γ) : z.1 ≤ α}`, there is a minimizer of `z.2` that is a convex
combination of at most two points of `Γ`. -/
theorem exists_twoPoint_minimizer {Γ : Set (ℝ × ℝ)} (hΓ : IsCompact Γ) {α : ℝ}
    (hne : ∃ z ∈ convexHull ℝ Γ, z.1 ≤ α) :
    ∃ l ∈ Set.Icc (0 : ℝ) 1, ∃ p₁ ∈ Γ, ∃ p₂ ∈ Γ,
      let zstar : ℝ × ℝ := (l * p₁.1 + (1 - l) * p₂.1, l * p₁.2 + (1 - l) * p₂.2)
      zstar ∈ convexHull ℝ Γ ∧ zstar.1 ≤ α ∧
        ∀ z ∈ convexHull ℝ Γ, z.1 ≤ α → zstar.2 ≤ z.2 := by
  let F : Set (ℝ × ℝ) := twoPointHull Γ ∩ {z : ℝ × ℝ | z.1 ≤ α}
  have hF_compact : IsCompact F :=
    (isCompact_twoPointHull hΓ).inter_right (isClosed_le continuous_fst continuous_const)
  have hF_nonempty : F.Nonempty := by
    obtain ⟨z, hz, hzx⟩ := hne
    obtain ⟨z', hz', hzx', _⟩ := convexHull_subset_twoPoint_epigraph Γ hz
    exact ⟨z', hz', show z'.1 ≤ α by linarith⟩
  obtain ⟨zstar, hzstar_mem, hzstar_min⟩ :=
    hF_compact.exists_isMinOn hF_nonempty continuous_snd.continuousOn
  rcases hzstar_mem.1 with ⟨l, hl, p₁, hp₁, p₂, hp₂, hzstar_eq⟩
  refine ⟨l, hl, p₁, hp₁, p₂, hp₂, ?_, ?_, ?_⟩
  · rw [← hzstar_eq]
    exact twoPointHull_subset_convexHull Γ hzstar_mem.1
  · rw [← hzstar_eq]
    exact hzstar_mem.2
  · intro z hz hzx
    obtain ⟨z', hz', hzx', hzy'⟩ := convexHull_subset_twoPoint_epigraph Γ hz
    have hz'_mem : z' ∈ F := ⟨hz', show z'.1 ≤ α by linarith⟩
    have hmin := hzstar_min hz'_mem
    rw [← hzstar_eq]
    exact le_trans hmin hzy'

/-! ### Convexified oracle frontier `K_a` and `B_a(α)` (Definition 2.1, Propositions 8.1--8.2) -/

/-- The convex hull `K_a = conv(Γ_a)` of the extended threshold curve (Definition 2.1). -/
def oracleHull (c : CurveParams) : Set (ℝ × ℝ) :=
  convexHull ℝ (thresholdCurve c)

/-- The constrained lower-envelope frontier `B_a(α) = inf {r : (q, r) ∈ K_a, q ≤ α}`
(Definition 2.1, eq. `eq:Ba`). -/
noncomputable def oracleFrontier (c : CurveParams) (α : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ q : ℝ, (q, r) ∈ oracleHull c ∧ q ≤ α}

theorem thresholdPoint_mem_oracleHull (c : CurveParams) (t : ExtThreshold) :
    thresholdPoint c t ∈ oracleHull c :=
  subset_convexHull ℝ (thresholdCurve c) ⟨t, rfl⟩

theorem rejectNone_mem_oracleHull (c : CurveParams) :
    ((0 : ℝ), c.pi1) ∈ oracleHull c :=
  thresholdPoint_mem_oracleHull c .posInf

theorem rejectAll_mem_oracleHull (c : CurveParams) :
    (c.pi0, (0 : ℝ)) ∈ oracleHull c :=
  thresholdPoint_mem_oracleHull c .negInf

/-- Box bounds and endpoint uniqueness on `K_a` (used in Propositions 8.1--8.2). -/
theorem oracleHull_mem_box (c : CurveParams) {z : ℝ × ℝ} (hz : z ∈ oracleHull c) :
    0 ≤ z.1 ∧ z.1 ≤ c.pi0 ∧ 0 ≤ z.2 ∧ z.2 ≤ c.pi1 ∧
      (z.1 = 0 → z.2 = c.pi1) ∧ (z.2 = 0 → z.1 = c.pi0) := by
  let B : Set (ℝ × ℝ) :=
    {w | 0 ≤ w.1 ∧ w.1 ≤ c.pi0 ∧ 0 ≤ w.2 ∧ w.2 ≤ c.pi1 ∧
      (w.1 = 0 → w.2 = c.pi1) ∧ (w.2 = 0 → w.1 = c.pi0)}
  have hsub : thresholdCurve c ⊆ B := by
    rintro _ ⟨t, rfl⟩
    refine ⟨(extOracleFdr_bounds c t).1, (extOracleFdr_bounds c t).2,
      (extOracleFnr_bounds c t).1, (extOracleFnr_bounds c t).2, ?_, ?_⟩
    · intro h0
      have ht := (extOracleFdr_eq_zero_iff c t).mp h0
      subst ht; rfl
    · intro h0
      have ht := (extOracleFnr_eq_zero_iff c t).mp h0
      subst ht; rfl
  have hconv : Convex ℝ B := by
    intro u hu v hv a b ha hb hab
    rcases hu with ⟨hu1, hu2, hu3, hu4, hu0, hu0'⟩
    rcases hv with ⟨hv1, hv2, hv3, hv4, hv0, hv0'⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; nlinarith
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; nlinarith
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; nlinarith
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; nlinarith
    · simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      intro h0
      have ha1 : a * u.1 = 0 := by nlinarith
      have hb1 : b * v.1 = 0 := by nlinarith
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1' : b = 1 := by linarith
        subst hb1'
        have hv10 : v.1 = 0 := by linarith
        rw [hv0 hv10]; ring
      · rcases eq_or_lt_of_le hb with rfl | hb_pos
        · have ha1' : a = 1 := by linarith
          subst ha1'
          have hu10 : u.1 = 0 := by linarith
          rw [hu0 hu10]; ring
        · have hu10 : u.1 = 0 := (mul_eq_zero.mp ha1).resolve_left ha_pos.ne'
          have hv10 : v.1 = 0 := (mul_eq_zero.mp hb1).resolve_left hb_pos.ne'
          rw [hu0 hu10, hv0 hv10, ← add_mul, hab, one_mul]
    · simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      intro h0
      have ha2 : a * u.2 = 0 := by nlinarith
      have hb2 : b * v.2 = 0 := by nlinarith
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1' : b = 1 := by linarith
        subst hb1'
        have hv20 : v.2 = 0 := by linarith
        rw [hv0' hv20]; ring
      · rcases eq_or_lt_of_le hb with rfl | hb_pos
        · have ha1' : a = 1 := by linarith
          subst ha1'
          have hu20 : u.2 = 0 := by linarith
          rw [hu0' hu20]; ring
        · have hu20 : u.2 = 0 := (mul_eq_zero.mp ha2).resolve_left ha_pos.ne'
          have hv20 : v.2 = 0 := (mul_eq_zero.mp hb2).resolve_left hb_pos.ne'
          rw [hu0' hu20, hv0' hv20, ← add_mul, hab, one_mul]
  exact convexHull_min hsub hconv hz

/-- Two-threshold attainment of `B_a(α)` (eq. `eq:Ba-two`) for every `α ≥ 0`. -/
theorem oracleFrontier_attained_twoPoint (c : CurveParams) {α : ℝ} (hα : 0 ≤ α) :
    ∃ l ∈ Set.Icc (0 : ℝ) 1, ∃ t₁ t₂ : ExtThreshold,
      l * extOracleFdr c t₁ + (1 - l) * extOracleFdr c t₂ ≤ α ∧
      l * extOracleFnr c t₁ + (1 - l) * extOracleFnr c t₂ = oracleFrontier c α := by
  have hne : ∃ z ∈ oracleHull c, z.1 ≤ α := ⟨(0, c.pi1), rejectNone_mem_oracleHull c, hα⟩
  obtain ⟨l, hl, p₁, hp₁, p₂, hp₂, hmem, hfst, hmin⟩ :=
    exists_twoPoint_minimizer (isCompact_thresholdCurve c) hne
  dsimp only at hmem hfst hmin
  rcases hp₁ with ⟨t₁, rfl⟩
  rcases hp₂ with ⟨t₂, rfl⟩
  refine ⟨l, hl, t₁, t₂, hfst, ?_⟩
  unfold oracleFrontier
  apply le_antisymm
  · refine le_csInf ⟨_, _, hmem, hfst⟩ ?_
    rintro r ⟨q, hqr, hqα⟩
    exact hmin (q, r) hqr hqα
  · exact csInf_le ⟨0, by rintro r ⟨q, hqr, _⟩; exact (oracleHull_mem_box c hqr).2.2.1⟩
      ⟨_, hmem, hfst⟩

theorem oracleFrontier_le_of_mem (c : CurveParams) {α q r : ℝ}
    (hqr : (q, r) ∈ oracleHull c) (hq : q ≤ α) :
    oracleFrontier c α ≤ r :=
  csInf_le ⟨0, by rintro r' ⟨q', hqr', _⟩; exact (oracleHull_mem_box c hqr').2.2.1⟩ ⟨q, hqr, hq⟩

theorem oracleFrontier_nonneg (c : CurveParams) {α : ℝ} (hα : 0 ≤ α) :
    0 ≤ oracleFrontier c α := by
  obtain ⟨l, hl, t₁, t₂, _, hval⟩ := oracleFrontier_attained_twoPoint c hα
  rw [← hval]
  nlinarith [hl.1, hl.2, (extOracleFnr_bounds c t₁).1, (extOracleFnr_bounds c t₂).1]

theorem oracleFrontier_le_pi1 (c : CurveParams) {α : ℝ} (hα : 0 ≤ α) :
    oracleFrontier c α ≤ c.pi1 :=
  oracleFrontier_le_of_mem c (rejectNone_mem_oracleHull c) hα

/-- **Proposition 8.1 (`prop:boundaries`, frontier part)**: `B_a(0) = π₁`. -/
theorem oracleFrontier_zero (c : CurveParams) : oracleFrontier c 0 = c.pi1 := by
  apply le_antisymm (oracleFrontier_le_pi1 c le_rfl)
  obtain ⟨l, hl, t₁, t₂, hfst, hval⟩ := oracleFrontier_attained_twoPoint c le_rfl
  set z : ℝ × ℝ := (l * extOracleFdr c t₁ + (1 - l) * extOracleFdr c t₂,
    l * extOracleFnr c t₁ + (1 - l) * extOracleFnr c t₂)
  have hz_mem : z ∈ oracleHull c :=
    twoPointHull_subset_convexHull (thresholdCurve c)
      ⟨l, hl, thresholdPoint c t₁, ⟨t₁, rfl⟩, thresholdPoint c t₂, ⟨t₂, rfl⟩, rfl⟩
  have hbox := oracleHull_mem_box c hz_mem
  have hz1 : z.1 = 0 := le_antisymm hfst hbox.1
  have hz2 : z.2 = c.pi1 := hbox.2.2.2.2.1 hz1
  rw [← hval]
  exact hz2.ge

/-- **Proposition 8.1 (`prop:boundaries`, frontier part)**: `B_a(α) = 0` for `α ≥ π₀`. -/
theorem oracleFrontier_eq_zero_of_ge_pi0 (c : CurveParams) {α : ℝ} (hα : c.pi0 ≤ α) :
    oracleFrontier c α = 0 := by
  have hα0 : 0 ≤ α := le_trans c.pi0_pos.le hα
  exact le_antisymm (oracleFrontier_le_of_mem c (rejectAll_mem_oracleHull c) hα)
    (oracleFrontier_nonneg c hα0)

theorem oracleFrontier_pos_of_lt_pi0 (c : CurveParams) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < c.pi0) : 0 < oracleFrontier c α := by
  obtain ⟨l, hl, t₁, t₂, hfst, hval⟩ := oracleFrontier_attained_twoPoint c hα0
  set z : ℝ × ℝ := (l * extOracleFdr c t₁ + (1 - l) * extOracleFdr c t₂,
    l * extOracleFnr c t₁ + (1 - l) * extOracleFnr c t₂)
  have hz_mem : z ∈ oracleHull c :=
    twoPointHull_subset_convexHull (thresholdCurve c)
      ⟨l, hl, thresholdPoint c t₁, ⟨t₁, rfl⟩, thresholdPoint c t₂, ⟨t₂, rfl⟩, rfl⟩
  have hbox := oracleHull_mem_box c hz_mem
  have hne : z.2 ≠ 0 := by
    intro h0
    have hq := hbox.2.2.2.2.2 h0
    linarith
  rw [← hval]
  exact lt_of_le_of_ne hbox.2.2.1 (Ne.symm hne)

/-- Mixing the two endpoints gives the chord upper bound `B_a(α) ≤ π₁ (1 - α / π₀)`
on `[0, π₀]` (Proposition 8.2). -/
theorem oracleFrontier_le_chord (c : CurveParams) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ c.pi0) :
    oracleFrontier c α ≤ c.pi1 * (1 - α / c.pi0) := by
  set w : ℝ := α / c.pi0
  have hw0 : 0 ≤ w := div_nonneg hα0 c.pi0_pos.le
  have hw1 : w ≤ 1 := (div_le_one c.pi0_pos).mpr hα1
  have hmem : ((1 - w) • ((0 : ℝ), c.pi1) + w • (c.pi0, (0 : ℝ))) ∈ oracleHull c :=
    (convex_convexHull ℝ (thresholdCurve c)) (rejectNone_mem_oracleHull c)
      (rejectAll_mem_oracleHull c) (sub_nonneg.mpr hw1) hw0 (by ring)
  have hpt : (1 - w) • ((0 : ℝ), c.pi1) + w • (c.pi0, (0 : ℝ)) =
      (α, c.pi1 * (1 - α / c.pi0)) := by
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, w]
      field_simp [c.pi0_pos.ne']
      ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, w]
      ring
  rw [hpt] at hmem
  exact oracleFrontier_le_of_mem c hmem le_rfl

/-- **Proposition 8.2 (`prop:geometry`, eq. `eq:active`)**: For `0 < α < π₀`, every optimizer
`(q, r) ∈ K_a` attaining `r = B_a(α)` with `q ≤ α` has active constraint `q = α`. -/
theorem oracleFrontier_active (c : CurveParams) {α q : ℝ} (hα0 : 0 < α) (hα1 : α < c.pi0)
    (hmem : (q, oracleFrontier c α) ∈ oracleHull c) (hq : q ≤ α) :
    q = α := by
  by_contra hne
  have hlt : q < α := lt_of_le_of_ne hq hne
  have hden : 0 < c.pi0 - q := by linarith
  set θ : ℝ := (c.pi0 - α) / (c.pi0 - q)
  have hθ0 : 0 < θ := div_pos (sub_pos.mpr hα1) hden
  have hθ1 : θ < 1 := (div_lt_one hden).mpr (by linarith)
  have hmix : (θ • (q, oracleFrontier c α) + (1 - θ) • (c.pi0, (0 : ℝ))) ∈ oracleHull c :=
    (convex_convexHull ℝ (thresholdCurve c)) hmem (rejectAll_mem_oracleHull c)
      hθ0.le (sub_nonneg.mpr hθ1.le) (by ring)
  have hpt : θ • (q, oracleFrontier c α) + (1 - θ) • (c.pi0, (0 : ℝ)) =
      (α, θ * oracleFrontier c α) := by
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, θ]
      field_simp [hden.ne']
      ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      ring
  rw [hpt] at hmix
  have hle := oracleFrontier_le_of_mem c hmix le_rfl
  have hpos := oracleFrontier_pos_of_lt_pi0 c hα0.le hα1
  nlinarith

/-- Two-threshold optimizer with active equality `λ q_a(t₁) + (1 - λ) q_a(t₂) = α` for
`0 < α < π₀` (eq. `eq:active`). -/
theorem oracleFrontier_attained_twoPoint_active (c : CurveParams) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < c.pi0) :
    ∃ l ∈ Set.Icc (0 : ℝ) 1, ∃ t₁ t₂ : ExtThreshold,
      l * extOracleFdr c t₁ + (1 - l) * extOracleFdr c t₂ = α ∧
      l * extOracleFnr c t₁ + (1 - l) * extOracleFnr c t₂ = oracleFrontier c α := by
  obtain ⟨l, hl, t₁, t₂, hfst, hval⟩ := oracleFrontier_attained_twoPoint c hα0.le
  have hmem : (l * extOracleFdr c t₁ + (1 - l) * extOracleFdr c t₂, oracleFrontier c α) ∈
      oracleHull c := by
    rw [← hval]
    exact twoPointHull_subset_convexHull (thresholdCurve c)
      ⟨l, hl, thresholdPoint c t₁, ⟨t₁, rfl⟩, thresholdPoint c t₂, ⟨t₂, rfl⟩, rfl⟩
  exact ⟨l, hl, t₁, t₂, oracleFrontier_active c hα0 hα1 hmem hfst, hval⟩

/-- **Proposition 8.2 (`prop:geometry`, eq. `eq:lambda-segment`)**: Affine-segment weight formula. -/
theorem segment_weight_eq {l q₁ q₂ α : ℝ} (h : l * q₁ + (1 - l) * q₂ = α)
    (h12 : q₁ < q₂) : l = (q₂ - α) / (q₂ - q₁) := by
  have hne : q₂ - q₁ ≠ 0 := (sub_pos.mpr h12).ne'
  field_simp [hne]
  linarith

/-- **Proposition 8.2 (`prop:geometry`)**: `B_a` is convex on `[0, ∞)` (and in particular `[0, 1]`). -/
theorem oracleFrontier_convexOn_Ici (c : CurveParams) :
    ConvexOn ℝ (Set.Ici (0 : ℝ)) (oracleFrontier c) := by
  refine ⟨convex_Ici 0, fun α₁ hα₁ α₂ hα₂ a b ha hb hab => ?_⟩
  obtain ⟨l₁, hl₁, t₁, t₂, hq1, hr1⟩ := oracleFrontier_attained_twoPoint c hα₁
  obtain ⟨l₂, hl₂, s₁, s₂, hq2, hr2⟩ := oracleFrontier_attained_twoPoint c hα₂
  have hm1 : (l₁ * extOracleFdr c t₁ + (1 - l₁) * extOracleFdr c t₂, oracleFrontier c α₁) ∈
      oracleHull c := by
    rw [← hr1]
    exact twoPointHull_subset_convexHull (thresholdCurve c)
      ⟨l₁, hl₁, thresholdPoint c t₁, ⟨t₁, rfl⟩, thresholdPoint c t₂, ⟨t₂, rfl⟩, rfl⟩
  have hm2 : (l₂ * extOracleFdr c s₁ + (1 - l₂) * extOracleFdr c s₂, oracleFrontier c α₂) ∈
      oracleHull c := by
    rw [← hr2]
    exact twoPointHull_subset_convexHull (thresholdCurve c)
      ⟨l₂, hl₂, thresholdPoint c s₁, ⟨s₁, rfl⟩, thresholdPoint c s₂, ⟨s₂, rfl⟩, rfl⟩
  set z : ℝ × ℝ := a • (l₁ * extOracleFdr c t₁ + (1 - l₁) * extOracleFdr c t₂,
      oracleFrontier c α₁) +
      b • (l₂ * extOracleFdr c s₁ + (1 - l₂) * extOracleFdr c s₂, oracleFrontier c α₂)
  have hmix : (z.1, z.2) ∈ oracleHull c := by
    rw [Prod.mk.eta]
    exact (convex_convexHull ℝ (thresholdCurve c)) hm1 hm2 ha hb hab
  have hfst_le : z.1 ≤ a * α₁ + b * α₂ := by
    simp only [z, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    nlinarith
  have hsnd_eq : z.2 = a * oracleFrontier c α₁ + b * oracleFrontier c α₂ := by
    simp only [z, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
  have hle := oracleFrontier_le_of_mem c hmix hfst_le
  simpa only [smul_eq_mul, hsnd_eq] using hle

theorem oracleFrontier_convexOn (c : CurveParams) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (oracleFrontier c) :=
  (oracleFrontier_convexOn_Ici c).subset (fun _ hx => hx.1) (convex_Icc 0 1)

theorem oracleFrontier_antitoneOn (c : CurveParams) :
    AntitoneOn (oracleFrontier c) (Set.Ici (0 : ℝ)) := by
  intro α₁ hα₁ α₂ hα₂ hle
  obtain ⟨l, hl, t₁, t₂, hfst, hval⟩ := oracleFrontier_attained_twoPoint c hα₁
  have hmem : (l * extOracleFdr c t₁ + (1 - l) * extOracleFdr c t₂, oracleFrontier c α₁) ∈
      oracleHull c := by
    rw [← hval]
    exact twoPointHull_subset_convexHull (thresholdCurve c)
      ⟨l, hl, thresholdPoint c t₁, ⟨t₁, rfl⟩, thresholdPoint c t₂, ⟨t₂, rfl⟩, rfl⟩
  exact oracleFrontier_le_of_mem c hmem (le_trans hfst hle)

/-- **Proposition 8.2 (`prop:geometry`)**: `B_a` is strictly decreasing on `[0, π₀]`. -/
theorem oracleFrontier_strictAntiOn (c : CurveParams) :
    StrictAntiOn (oracleFrontier c) (Set.Icc (0 : ℝ) c.pi0) := by
  intro α₁ hα₁ α₂ hα₂ hlt
  by_cases h2 : α₂ = c.pi0
  · subst h2
    rw [oracleFrontier_eq_zero_of_ge_pi0 c le_rfl]
    exact oracleFrontier_pos_of_lt_pi0 c hα₁.1 hlt
  · have hα₂_lt : α₂ < c.pi0 := lt_of_le_of_ne hα₂.2 h2
    obtain ⟨l, hl, t₁, t₂, hfst, hval⟩ := oracleFrontier_attained_twoPoint c hα₁.1
    have hmem : (l * extOracleFdr c t₁ + (1 - l) * extOracleFdr c t₂, oracleFrontier c α₁) ∈
        oracleHull c := by
      rw [← hval]
      exact twoPointHull_subset_convexHull (thresholdCurve c)
        ⟨l, hl, thresholdPoint c t₁, ⟨t₁, rfl⟩, thresholdPoint c t₂, ⟨t₂, rfl⟩, rfl⟩
    set q := l * extOracleFdr c t₁ + (1 - l) * extOracleFdr c t₂
    have hq_lt : q < α₂ := lt_of_le_of_lt hfst hlt
    have hden : 0 < c.pi0 - q := by linarith
    set θ : ℝ := (c.pi0 - α₂) / (c.pi0 - q)
    have hθ0 : 0 < θ := div_pos (sub_pos.mpr hα₂_lt) hden
    have hθ1 : θ < 1 := (div_lt_one hden).mpr (by linarith)
    have hmix := (convex_convexHull ℝ (thresholdCurve c)) hmem (rejectAll_mem_oracleHull c)
      hθ0.le (sub_nonneg.mpr hθ1.le) (by ring)
    have hpt : θ • (q, oracleFrontier c α₁) + (1 - θ) • (c.pi0, (0 : ℝ)) =
        (α₂, θ * oracleFrontier c α₁) := by
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, θ]
        field_simp [hden.ne']
        ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        ring
    rw [hpt] at hmix
    have hle := oracleFrontier_le_of_mem c hmix le_rfl
    have hpos := oracleFrontier_pos_of_lt_pi0 c hα₁.1 (lt_trans hlt hα₂_lt)
    nlinarith

/-- Convex secant inequality for `B_a` on `0 ≤ x < y < z`. -/
private theorem oracleFrontier_secant_le (c : CurveParams) {x y z : ℝ}
    (hx : 0 ≤ x) (hxy : x < y) (hyz : y < z) :
    (oracleFrontier c y - oracleFrontier c x) / (y - x) ≤
      (oracleFrontier c z - oracleFrontier c y) / (z - y) := by
  have hxz : 0 < z - x := by linarith
  set a : ℝ := (z - y) / (z - x)
  set b : ℝ := (y - x) / (z - x)
  have ha : 0 ≤ a := div_nonneg (by linarith) hxz.le
  have hb : 0 ≤ b := div_nonneg (by linarith) hxz.le
  have hab : a + b = 1 := by dsimp [a, b]; field_simp [hxz.ne']; ring
  have hy_eq : a * x + b * z = y := by dsimp [a, b]; field_simp [hxz.ne']; ring
  have hconv := (oracleFrontier_convexOn_Ici c).2 hx (by linarith : (0 : ℝ) ≤ z) ha hb hab
  simp only [smul_eq_mul, hy_eq] at hconv
  have hmul : (z - x) * oracleFrontier c y ≤
      (z - y) * oracleFrontier c x + (y - x) * oracleFrontier c z := by
    have h1 : (z - x) * (a * oracleFrontier c x + b * oracleFrontier c z) =
        (z - y) * oracleFrontier c x + (y - x) * oracleFrontier c z := by
      dsimp [a, b]; field_simp [hxz.ne']
    nlinarith
  rw [div_le_div_iff₀ (sub_pos.mpr hxy) (sub_pos.mpr hyz)]
  nlinarith

/-- **Proposition 8.2 (`prop:geometry`)**: `B_a` is continuous on `[0, 1]`. -/
theorem oracleFrontier_continuousOn (c : CurveParams) :
    ContinuousOn (oracleFrontier c) (Set.Icc (0 : ℝ) 1) := by
  rw [Metric.continuousOn_iff]
  intro α₀ hα₀ ε hε
  by_cases h0 : α₀ = 0
  · subst h0
    let K : Set (ℝ × ℝ) := twoPointHull (thresholdCurve c) ∩ {z : ℝ × ℝ | z.2 ≤ c.pi1 - ε / 2}
    have hK_compact : IsCompact K :=
      (isCompact_twoPointHull (isCompact_thresholdCurve c)).inter_right
        (isClosed_le continuous_snd continuous_const)
    by_cases hKne : K.Nonempty
    · obtain ⟨z₀, hz₀_mem, hz₀_min⟩ :=
        hK_compact.exists_isMinOn hKne continuous_fst.continuousOn
      have hz₀_hull : z₀ ∈ oracleHull c :=
        twoPointHull_subset_convexHull (thresholdCurve c) hz₀_mem.1
      have hbox := oracleHull_mem_box c hz₀_hull
      have hz₀_pos : 0 < z₀.1 := by
        refine lt_of_le_of_ne hbox.1 (Ne.symm fun h => ?_)
        have hpi : z₀.2 = c.pi1 := hbox.2.2.2.2.1 h
        have hle : z₀.2 ≤ c.pi1 - ε / 2 := hz₀_mem.2
        linarith
      refine ⟨z₀.1, hz₀_pos, fun α hα hdist => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hα.1] at hdist
      obtain ⟨l, hl, t₁, t₂, hfst, hval⟩ := oracleFrontier_attained_twoPoint c hα.1
      set z : ℝ × ℝ := (l * extOracleFdr c t₁ + (1 - l) * extOracleFdr c t₂,
        l * extOracleFnr c t₁ + (1 - l) * extOracleFnr c t₂)
      have hz_two : z ∈ twoPointHull (thresholdCurve c) :=
        ⟨l, hl, thresholdPoint c t₁, ⟨t₁, rfl⟩, thresholdPoint c t₂, ⟨t₂, rfl⟩, rfl⟩
      have hz2_gt : c.pi1 - ε / 2 < z.2 := by
        by_contra hle
        push Not at hle
        have hmin : z₀.1 ≤ z.1 := hz₀_min ⟨hz_two, hle⟩
        linarith
      rw [Real.dist_eq, oracleFrontier_zero]
      have hle_pi1 := oracleFrontier_le_pi1 c hα.1
      rw [abs_of_nonpos (by linarith)]
      linarith
    · refine ⟨1, by norm_num, fun α hα _ => ?_⟩
      obtain ⟨l, hl, t₁, t₂, _, hval⟩ := oracleFrontier_attained_twoPoint c hα.1
      set z : ℝ × ℝ := (l * extOracleFdr c t₁ + (1 - l) * extOracleFdr c t₂,
        l * extOracleFnr c t₁ + (1 - l) * extOracleFnr c t₂)
      have hz_two : z ∈ twoPointHull (thresholdCurve c) :=
        ⟨l, hl, thresholdPoint c t₁, ⟨t₁, rfl⟩, thresholdPoint c t₂, ⟨t₂, rfl⟩, rfl⟩
      have hz2_gt : c.pi1 - ε / 2 < z.2 := by
        by_contra hle
        push Not at hle
        exact hKne ⟨z, hz_two, hle⟩
      rw [Real.dist_eq, oracleFrontier_zero]
      have hle_pi1 := oracleFrontier_le_pi1 c hα.1
      rw [abs_of_nonpos (by linarith)]
      linarith
  · have hα₀_pos : 0 < α₀ := lt_of_le_of_ne hα₀.1 (Ne.symm h0)
    by_cases hge : c.pi0 < α₀
    · refine ⟨α₀ - c.pi0, sub_pos.mpr hge, fun α _ hdist => ?_⟩
      rw [Real.dist_eq] at hdist ⊢
      have hα_ge : c.pi0 ≤ α := by linarith [(abs_lt.mp hdist).1]
      rw [oracleFrontier_eq_zero_of_ge_pi0 c hα_ge,
        oracleFrontier_eq_zero_of_ge_pi0 c hge.le, sub_self, abs_zero]
      exact hε
    · push Not at hge
      set lo : ℝ := α₀ / 2
      set hi : ℝ := (α₀ + 2) / 2
      have hlo_pos : 0 < lo := by dsimp [lo]; linarith
      have hlo_lt : lo < α₀ := by dsimp [lo]; linarith
      have hhi_gt : α₀ < hi := by dsimp [hi]; linarith [hα₀.2]
      set s_lo : ℝ := (oracleFrontier c α₀ - oracleFrontier c lo) / (α₀ - lo)
      set s_hi : ℝ := (oracleFrontier c hi - oracleFrontier c α₀) / (hi - α₀)
      set L : ℝ := max |s_lo| |s_hi| + 1
      have hL_pos : 0 < L := by
        have h1 : 0 ≤ max |s_lo| |s_hi| := le_trans (abs_nonneg s_lo) (le_max_left _ _)
        dsimp [L]; linarith
      set δ : ℝ := min (min (α₀ - lo) (hi - α₀)) (ε / L)
      have hδ_pos : 0 < δ :=
        lt_min (lt_min (sub_pos.mpr hlo_lt) (sub_pos.mpr hhi_gt)) (div_pos hε hL_pos)
      refine ⟨δ, hδ_pos, fun α hα hdist => ?_⟩
      rw [Real.dist_eq] at hdist ⊢
      have hd1 : |α - α₀| < α₀ - lo :=
        lt_of_lt_of_le hdist (le_trans (min_le_left _ _) (min_le_left _ _))
      have hd2 : |α - α₀| < hi - α₀ :=
        lt_of_lt_of_le hdist (le_trans (min_le_left _ _) (min_le_right _ _))
      have hd3 : |α - α₀| < ε / L := lt_of_lt_of_le hdist (min_le_right _ _)
      have hα_lo : lo < α := by linarith [(abs_lt.mp hd1).1]
      have hα_hi : α < hi := by linarith [(abs_lt.mp hd2).2]
      have hlip : |oracleFrontier c α - oracleFrontier c α₀| ≤ L * |α - α₀| := by
        rcases lt_trichotomy α α₀ with hlt | rfl | hgt
        · have h2 := oracleFrontier_secant_le c hα.1 hlt hhi_gt
          have hsec_lo : s_lo ≤ (oracleFrontier c α₀ - oracleFrontier c α) / (α₀ - α) := by
            have hconv2 := (oracleFrontier_convexOn_Ici c).2 hlo_pos.le hα₀.1
              (div_nonneg (sub_nonneg.mpr hlt.le) (sub_pos.mpr hlo_lt).le)
              (div_nonneg (sub_nonneg.mpr hα_lo.le) (sub_pos.mpr hlo_lt).le)
              (by field_simp [(sub_pos.mpr hlo_lt).ne']; ring)
            have hcomb : (α₀ - α) / (α₀ - lo) * lo + (α - lo) / (α₀ - lo) * α₀ = α := by
              field_simp [(sub_pos.mpr hlo_lt).ne']; ring
            simp only [smul_eq_mul, hcomb] at hconv2
            rw [div_le_div_iff₀ (sub_pos.mpr hlo_lt) (sub_pos.mpr hlt)]
            have hmul : (α₀ - lo) * oracleFrontier c α ≤
                (α₀ - α) * oracleFrontier c lo + (α - lo) * oracleFrontier c α₀ := by
              have h1' : (α₀ - lo) * ((α₀ - α) / (α₀ - lo) * oracleFrontier c lo +
                  (α - lo) / (α₀ - lo) * oracleFrontier c α₀) =
                  (α₀ - α) * oracleFrontier c lo + (α - lo) * oracleFrontier c α₀ := by
                field_simp [(sub_pos.mpr hlo_lt).ne']
              nlinarith
            nlinarith
          have hsec_hi : (oracleFrontier c α₀ - oracleFrontier c α) / (α₀ - α) ≤ s_hi := h2
          have hbound : |(oracleFrontier c α₀ - oracleFrontier c α) / (α₀ - α)| ≤ L := by
            rw [abs_le]
            constructor
            · linarith [neg_abs_le s_lo, le_max_left |s_lo| |s_hi|]
            · linarith [le_abs_self s_hi, le_max_right |s_lo| |s_hi|]
          rw [abs_div, abs_of_pos (sub_pos.mpr hlt)] at hbound
          have hmul := (div_le_iff₀ (sub_pos.mpr hlt)).mp hbound
          rw [abs_sub_comm] at hmul
          rw [abs_of_neg (sub_neg.mpr hlt)]
          linarith
        · simp
        · have h1 := oracleFrontier_secant_le c hlo_pos.le hlo_lt hgt
          have hsec_hi : (oracleFrontier c α - oracleFrontier c α₀) / (α - α₀) ≤ s_hi := by
            have hconv2 := (oracleFrontier_convexOn_Ici c).2 hα₀.1 (by linarith : (0 : ℝ) ≤ hi)
              (div_nonneg (sub_nonneg.mpr hα_hi.le) (sub_pos.mpr hhi_gt).le)
              (div_nonneg (sub_nonneg.mpr hgt.le) (sub_pos.mpr hhi_gt).le)
              (by field_simp [(sub_pos.mpr hhi_gt).ne']; ring)
            have hcomb : (hi - α) / (hi - α₀) * α₀ + (α - α₀) / (hi - α₀) * hi = α := by
              field_simp [(sub_pos.mpr hhi_gt).ne']; ring
            simp only [smul_eq_mul, hcomb] at hconv2
            rw [div_le_div_iff₀ (sub_pos.mpr hgt) (sub_pos.mpr hhi_gt)]
            have hmul : (hi - α₀) * oracleFrontier c α ≤
                (hi - α) * oracleFrontier c α₀ + (α - α₀) * oracleFrontier c hi := by
              have h1' : (hi - α₀) * ((hi - α) / (hi - α₀) * oracleFrontier c α₀ +
                  (α - α₀) / (hi - α₀) * oracleFrontier c hi) =
                  (hi - α) * oracleFrontier c α₀ + (α - α₀) * oracleFrontier c hi := by
                field_simp [(sub_pos.mpr hhi_gt).ne']
              nlinarith
            nlinarith
          have hbound : |(oracleFrontier c α - oracleFrontier c α₀) / (α - α₀)| ≤ L := by
            rw [abs_le]
            constructor
            · linarith [neg_abs_le s_lo, le_max_left |s_lo| |s_hi|]
            · linarith [le_abs_self s_hi, le_max_right |s_lo| |s_hi|]
          rw [abs_div, abs_of_pos (sub_pos.mpr hgt)] at hbound
          have hmul := (div_le_iff₀ (sub_pos.mpr hgt)).mp hbound
          rw [abs_of_pos (sub_pos.mpr hgt)]
          linarith
      calc |oracleFrontier c α - oracleFrontier c α₀|
          ≤ L * |α - α₀| := hlip
        _ < L * (ε / L) := mul_lt_mul_of_pos_left hd3 hL_pos
        _ = ε := by field_simp [hL_pos.ne']

/-! ### Oracle weighted value `H_κ` and supporting lines (Section 9) -/

/-- Oracle weighted value `H_κ = min_{t ∈ ℝ ∪ {±∞}} {r_a(t) + κ q_a(t)}` (eq. `eq:H-kappa`). -/
noncomputable def oracleWeightedVal (c : CurveParams) (κ : ℝ) : ℝ :=
  sInf {v : ℝ | ∃ t : ExtThreshold, v = extOracleFnr c t + κ * extOracleFdr c t}

theorem oracleWeightedVal_attained (c : CurveParams) (κ : ℝ) :
    ∃ tstar : ExtThreshold,
      extOracleFnr c tstar + κ * extOracleFdr c tstar = oracleWeightedVal c κ := by
  have hcomp := isCompact_thresholdCurve c
  have hne : (thresholdCurve c).Nonempty := ⟨thresholdPoint c .posInf, .posInf, rfl⟩
  have hcont : Continuous (fun z : ℝ × ℝ => z.2 + κ * z.1) :=
    continuous_snd.add (continuous_const.mul continuous_fst)
  obtain ⟨zstar, ⟨tstar, rfl⟩, hzmin⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  refine ⟨tstar, ?_⟩
  unfold oracleWeightedVal
  apply le_antisymm
  · refine le_csInf ⟨_, tstar, rfl⟩ ?_
    rintro _ ⟨t, rfl⟩
    exact hzmin ⟨t, rfl⟩
  · exact csInf_le ⟨extOracleFnr c tstar + κ * extOracleFdr c tstar,
      by rintro _ ⟨t, rfl⟩; exact hzmin ⟨t, rfl⟩⟩ ⟨tstar, rfl⟩

theorem oracleWeightedVal_le_threshold (c : CurveParams) (κ : ℝ) (t : ExtThreshold) :
    oracleWeightedVal c κ ≤ extOracleFnr c t + κ * extOracleFdr c t := by
  obtain ⟨tstar, htstar⟩ := oracleWeightedVal_attained c κ
  rw [← htstar]
  have hmem : extOracleFnr c t + κ * extOracleFdr c t ∈
      {v : ℝ | ∃ s : ExtThreshold, v = extOracleFnr c s + κ * extOracleFdr c s} := ⟨t, rfl⟩
  have hbdd : BddBelow {v : ℝ | ∃ s : ExtThreshold, v = extOracleFnr c s + κ * extOracleFdr c s} := by
    refine ⟨- |κ| * c.pi0, ?_⟩
    rintro _ ⟨s, rfl⟩
    have hq := extOracleFdr_bounds c s
    have hr := extOracleFnr_bounds c s
    nlinarith [neg_abs_le κ, le_abs_self κ]
  rw [htstar]
  exact csInf_le hbdd hmem

/-- Endpoint cost upper bound `H_κ ≤ min {π₁, κ π₀}` (eq. `eq:weighted-endpoints`). -/
theorem oracleWeightedVal_le_endpoints (c : CurveParams) (κ : ℝ) :
    oracleWeightedVal c κ ≤ min c.pi1 (κ * c.pi0) := by
  refine le_min ?_ ?_
  · simpa [extOracleFdr, extOracleFnr] using oracleWeightedVal_le_threshold c κ .posInf
  · simpa [extOracleFdr, extOracleFnr] using oracleWeightedVal_le_threshold c κ .negInf

theorem oracleWeightedVal_le_hull (c : CurveParams) (κ : ℝ) {z : ℝ × ℝ}
    (hz : z ∈ oracleHull c) :
    oracleWeightedVal c κ ≤ z.2 + κ * z.1 := by
  let H : Set (ℝ × ℝ) := {w : ℝ × ℝ | oracleWeightedVal c κ ≤ w.2 + κ * w.1}
  have hsub : thresholdCurve c ⊆ H := by
    rintro _ ⟨t, rfl⟩
    exact oracleWeightedVal_le_threshold c κ t
  have hconv : Convex ℝ H := by
    intro u hu v hv a b ha hb hab
    simp only [H, Set.mem_setOf_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at hu hv ⊢
    have h1 : a * oracleWeightedVal c κ ≤ a * (u.2 + κ * u.1) :=
      mul_le_mul_of_nonneg_left hu ha
    have h2 : b * oracleWeightedVal c κ ≤ b * (v.2 + κ * v.1) :=
      mul_le_mul_of_nonneg_left hv hb
    have h3 : oracleWeightedVal c κ =
        a * oracleWeightedVal c κ + b * oracleWeightedVal c κ := by
      rw [← add_mul, hab, one_mul]
    have h4 : a * (u.2 + κ * u.1) + b * (v.2 + κ * v.1) =
        a * u.2 + b * v.2 + κ * (a * u.1 + b * v.1) := by ring
    linarith
  exact convexHull_min hsub hconv hz

/-- **Corollary 9.5 (`cor:supported-separable-gap`, eq. `eq:touching-point-identity`)**:
If `t_*` attains `H_κ` for `κ > 0` and `α_* = q_a(t_*)`, then `B_a(α_*) = r_a(t_*)` and
`H_κ = B_a(α_*) + κ α_*`. -/
theorem oracleWeightedVal_touching_point (c : CurveParams) {κ : ℝ} (hκ : 0 < κ)
    {tstar : ExtThreshold}
    (hmin : extOracleFnr c tstar + κ * extOracleFdr c tstar = oracleWeightedVal c κ) :
    oracleFrontier c (extOracleFdr c tstar) = extOracleFnr c tstar ∧
      oracleWeightedVal c κ = oracleFrontier c (extOracleFdr c tstar) + κ * extOracleFdr c tstar := by
  set αstar := extOracleFdr c tstar
  have hle : oracleFrontier c αstar ≤ extOracleFnr c tstar :=
    oracleFrontier_le_of_mem c (thresholdPoint_mem_oracleHull c tstar) le_rfl
  have hge : extOracleFnr c tstar ≤ oracleFrontier c αstar := by
    obtain ⟨l, hl, s₁, s₂, hfst, hval⟩ :=
      oracleFrontier_attained_twoPoint c (extOracleFdr_bounds c tstar).1
    have hmem : (l * extOracleFdr c s₁ + (1 - l) * extOracleFdr c s₂, oracleFrontier c αstar) ∈
        oracleHull c := by
      rw [← hval]
      exact twoPointHull_subset_convexHull (thresholdCurve c)
        ⟨l, hl, thresholdPoint c s₁, ⟨s₁, rfl⟩, thresholdPoint c s₂, ⟨s₂, rfl⟩, rfl⟩
    have hhull := oracleWeightedVal_le_hull c κ hmem
    nlinarith
  have heq : oracleFrontier c αstar = extOracleFnr c tstar := le_antisymm hle hge
  exact ⟨heq, by rw [heq, ← hmin]⟩

/-- Existence of a positive supporting slope `κ_* > 0` at every interior level `α ∈ (0, π₀)`
(used in Theorem 9.8 Case (b)). -/
theorem exists_supporting_slope (c : CurveParams) {α : ℝ} (hα0 : 0 < α) (hα1 : α < c.pi0) :
    ∃ κ : ℝ, 0 < κ ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, oracleFrontier c x ≥ oracleFrontier c α - κ * (x - α)) ∧
      oracleWeightedVal c κ = oracleFrontier c α + κ * α := by
  let S : Set ℝ :=
    {s : ℝ | ∃ x : ℝ, α < x ∧ x ≤ c.pi0 ∧ s = (oracleFrontier c α - oracleFrontier c x) / (x - α)}
  have hS_ne : S.Nonempty := ⟨(oracleFrontier c α - oracleFrontier c c.pi0) / (c.pi0 - α),
    c.pi0, hα1, le_rfl, rfl⟩
  have hS_bdd : BddAbove S := by
    refine ⟨(oracleFrontier c 0 - oracleFrontier c α) / α, ?_⟩
    rintro _ ⟨x, hx1, _, rfl⟩
    have hsec := oracleFrontier_secant_le c le_rfl hα0 hx1
    have h1 : (oracleFrontier c α - oracleFrontier c 0) / (α - 0) =
        -((oracleFrontier c 0 - oracleFrontier c α) / α) := by ring
    have h2 : (oracleFrontier c x - oracleFrontier c α) / (x - α) =
        -((oracleFrontier c α - oracleFrontier c x) / (x - α)) := by ring
    linarith
  set κ : ℝ := sSup S
  have hκ_pos : 0 < κ := by
    have hmem : (oracleFrontier c α - oracleFrontier c c.pi0) / (c.pi0 - α) ∈ S :=
      ⟨c.pi0, hα1, le_rfl, rfl⟩
    have hle := le_csSup hS_bdd hmem
    rw [oracleFrontier_eq_zero_of_ge_pi0 c le_rfl, sub_zero] at hle
    exact lt_of_lt_of_le (div_pos (oracleFrontier_pos_of_lt_pi0 c hα0.le hα1) (sub_pos.mpr hα1)) hle
  have hsubgrad : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      oracleFrontier c x ≥ oracleFrontier c α - κ * (x - α) := by
    intro x hx
    rcases lt_trichotomy x α with hlt | rfl | hgt
    · have hκ_le : κ ≤ (oracleFrontier c x - oracleFrontier c α) / (α - x) := by
        refine csSup_le hS_ne ?_
        rintro _ ⟨y, hy1, _, rfl⟩
        have hsec := oracleFrontier_secant_le c hx.1 hlt hy1
        have h1 : (oracleFrontier c α - oracleFrontier c x) / (α - x) =
            -((oracleFrontier c x - oracleFrontier c α) / (α - x)) := by ring
        have h2 : (oracleFrontier c y - oracleFrontier c α) / (y - α) =
            -((oracleFrontier c α - oracleFrontier c y) / (y - α)) := by ring
        linarith
      have hmul := (le_div_iff₀ (sub_pos.mpr hlt)).mp hκ_le
      linarith
    · linarith
    · by_cases hx_pi0 : x ≤ c.pi0
      · have hle : (oracleFrontier c α - oracleFrontier c x) / (x - α) ≤ κ :=
          le_csSup hS_bdd ⟨x, hgt, hx_pi0, rfl⟩
        have hmul := (div_le_iff₀ (sub_pos.mpr hgt)).mp hle
        linarith
      · push Not at hx_pi0
        have hle_pi0 : (oracleFrontier c α - oracleFrontier c c.pi0) / (c.pi0 - α) ≤ κ :=
          le_csSup hS_bdd ⟨c.pi0, hα1, le_rfl, rfl⟩
        have hmul := (div_le_iff₀ (sub_pos.mpr hα1)).mp hle_pi0
        rw [oracleFrontier_eq_zero_of_ge_pi0 c hx_pi0.le]
        rw [oracleFrontier_eq_zero_of_ge_pi0 c le_rfl] at hmul
        nlinarith
  have hH_eq : oracleWeightedVal c κ = oracleFrontier c α + κ * α := by
    apply le_antisymm
    · obtain ⟨l, hl, t₁, t₂, hfst, hval⟩ := oracleFrontier_attained_twoPoint_active c hα0 hα1
      have ht1 := oracleWeightedVal_le_threshold c κ t₁
      have ht2 := oracleWeightedVal_le_threshold c κ t₂
      nlinarith [hl.1, hl.2]
    · obtain ⟨tstar, htstar⟩ := oracleWeightedVal_attained c κ
      rw [← htstar]
      have hq_bounds := extOracleFdr_bounds c tstar
      have hq_mem : extOracleFdr c tstar ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨hq_bounds.1, le_trans hq_bounds.2 c.pi0_lt_one.le⟩
      have hle_front : oracleFrontier c (extOracleFdr c tstar) ≤ extOracleFnr c tstar :=
        oracleFrontier_le_of_mem c (thresholdPoint_mem_oracleHull c tstar) le_rfl
      have hsg := hsubgrad (extOracleFdr c tstar) hq_mem
      linarith
  exact ⟨κ, hκ_pos, hsubgrad, hH_eq⟩

/-! ### Non-collinearity (Lemma 9.7) and chord dichotomy (Theorem 9.8) -/

/-- Endpoint chord slope `κ₀ = π₁ / π₀`. -/
noncomputable def kappa0 (c : CurveParams) : ℝ := c.pi1 / c.pi0

theorem kappa0_pos (c : CurveParams) : 0 < kappa0 c :=
  div_pos c.hpi1_pos c.pi0_pos

/-- Endpoint mixing chord `ℓ(α) = π₁ max {0, 1 - α / π₀}` (Section 9). -/
noncomputable def endpointChord (c : CurveParams) (α : ℝ) : ℝ :=
  c.pi1 * max 0 (1 - α / c.pi0)

theorem endpointChord_eq_of_le_pi0 (c : CurveParams) {α : ℝ} (hα : α ≤ c.pi0) :
    endpointChord c α = c.pi1 * (1 - α / c.pi0) := by
  unfold endpointChord
  have h0 : 0 ≤ 1 - α / c.pi0 := by
    have : α / c.pi0 ≤ 1 := (div_le_one c.pi0_pos).mpr hα
    linarith
  rw [max_eq_right h0]

theorem endpointChord_eq_sub_kappa0 (c : CurveParams) {α : ℝ} (hα : α ≤ c.pi0) :
    endpointChord c α = c.pi1 - kappa0 c * α := by
  rw [endpointChord_eq_of_le_pi0 c hα]
  unfold kappa0
  field_simp [c.pi0_pos.ne']

theorem endpointChord_eq_zero_of_ge_pi0 (c : CurveParams) {α : ℝ} (hα : c.pi0 ≤ α) :
    endpointChord c α = 0 := by
  unfold endpointChord
  have h0 : 1 - α / c.pi0 ≤ 0 := by
    have : 1 ≤ α / c.pi0 := (one_le_div c.pi0_pos).mpr hα
    linarith
  rw [max_eq_left h0, mul_zero]

theorem oracleFrontier_le_endpointChord (c : CurveParams) {α : ℝ} (hα : 0 ≤ α) :
    oracleFrontier c α ≤ endpointChord c α := by
  rcases le_or_gt α c.pi0 with hle | hgt
  · rw [endpointChord_eq_of_le_pi0 c hle]
    exact oracleFrontier_le_chord c hα hle
  · rw [oracleFrontier_eq_zero_of_ge_pi0 c hgt.le, endpointChord_eq_zero_of_ge_pi0 c hgt.le]

/-- **Lemma 9.7 (`lem:not-chord`)**: There exists `t₀ ∈ ℝ` such that
`r_a(t) + κ₀ q_a(t) > π₁` for every `t ≥ t₀`. -/
theorem exists_threshold_above_chord (c : CurveParams) :
    ∃ t₀ : ℝ, ∀ t : ℝ, t₀ ≤ t → c.pi1 < oracleFnr c t + kappa0 c * oracleFdr c t := by
  set C : ℝ := (2 * c.pi1 / c.pi0) * stdNormalPeak * Real.exp (1 / 2)
  have hC_pos : 0 < C := by
    have h1 := c.hpi1_pos
    have h0 := c.pi0_pos
    have hM := stdNormalPeak_pos
    positivity
  set t₀ : ℝ := max (max (c.a + 1) (4 * c.a + 3)) (2 * C / kappa0 c + 1)
  refine ⟨t₀, fun t ht => ?_⟩
  have ht_a1 : c.a + 1 ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht
  have ht_4a : 4 * c.a + 3 ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht
  have ht_C : 2 * C / kappa0 c + 1 ≤ t := le_trans (le_max_right _ _) ht
  have ht_pos : 0 < t := by linarith [c.ha_pos]
  have hta_ge1 : 1 ≤ t - c.a := by linarith
  have hta_pos : 0 < t - c.a := by linarith
  -- Step 1: π₁ - r_a(t) ≤ π₀ π₁ Φ̄(t - a) / s_t
  have h_r_gap : c.pi1 - oracleFnr c t ≤
      c.pi0 * c.pi1 * stdNormalTail (t - c.a) / accProb c t := by
    have hid : c.pi1 - oracleFnr c t =
        c.pi0 * c.pi1 * (stdNormalCDF t - stdNormalCDF (t - c.a)) / accProb c t := by
      unfold oracleFnr accProb
      have hs : (c.pi0 * stdNormalCDF t + c.pi1 * stdNormalCDF (t - c.a)) ≠ 0 :=
        (accProb_pos c t).ne'
      field_simp [hs]
      unfold CurveParams.pi0
      ring
    rw [hid]
    have hdiff : stdNormalCDF t - stdNormalCDF (t - c.a) ≤ stdNormalTail (t - c.a) := by
      linarith [stdNormalCDF_lt_one t, stdNormalCDF_add_stdNormalTail (t - c.a)]
    refine div_le_div_of_nonneg_right ?_ (accProb_pos c t).le
    exact mul_le_mul_of_nonneg_left hdiff (mul_nonneg c.pi0_pos.le c.hpi1_pos.le)
  -- Step 2: q_a(t) ≥ π₀ Φ̄(t) / Φ̄(t - a)
  have h_q_low : c.pi0 * stdNormalTail t / stdNormalTail (t - c.a) ≤ oracleFdr c t := by
    unfold oracleFdr
    have hp_le : rejProb c t ≤ stdNormalTail (t - c.a) := by
      unfold rejProb
      have htail : stdNormalTail t ≤ stdNormalTail (t - c.a) :=
        stdNormalTail_strictAnti.antitone (by linarith [c.ha_pos])
      have hsum := c.pi0_add_pi1
      have hrhs : stdNormalTail (t - c.a) =
          c.pi0 * stdNormalTail (t - c.a) + c.pi1 * stdNormalTail (t - c.a) := by
        rw [← add_mul, hsum, one_mul]
      nlinarith [c.pi0_pos]
    rw [div_le_div_iff₀ (stdNormalTail_pos (t - c.a)) (rejProb_pos c t)]
    exact mul_le_mul_of_nonneg_left hp_le (mul_nonneg c.pi0_pos.le (stdNormalTail_nonneg t))
  -- Step 3: s_t ≥ π₀ / 2, Φ̄(t - a) ≤ φ(t - a), Φ̄(t) ≥ φ(t + 1)
  have hs_ge : c.pi0 / 2 ≤ accProb c t := by
    unfold accProb
    have hcdf : (1 / 2 : ℝ) ≤ stdNormalCDF t := by
      rw [← stdNormalCDF_zero]
      exact stdNormalCDF_strictMono.monotone ht_pos.le
    nlinarith [c.pi0_pos, c.hpi1_pos, stdNormalCDF_nonneg (t - c.a)]
  have hmills : stdNormalTail (t - c.a) ≤ stdNormalPDF (t - c.a) := by
    have hm := (mills_inequality hta_pos).le
    have hdiv : stdNormalPDF (t - c.a) / (t - c.a) ≤ stdNormalPDF (t - c.a) :=
      div_le_self (stdNormalPDF_nonneg _) hta_ge1
    exact le_trans hm hdiv
  have hlow_t : stdNormalPDF (t + 1) ≤ stdNormalTail t :=
    stdNormalTail_ge_pdf_add_one ht_pos.le
  -- Step 4: ratio (π₁ - r_a(t)) / q_a(t) < κ₀
  have hratio_le : (c.pi1 - oracleFnr c t) / oracleFdr c t ≤
      (2 * c.pi1 / c.pi0) * (stdNormalPDF (t - c.a) ^ 2 / stdNormalPDF (t + 1)) := by
    have h1 : (c.pi1 - oracleFnr c t) / oracleFdr c t ≤
        (c.pi0 * c.pi1 * stdNormalTail (t - c.a) / accProb c t) /
          (c.pi0 * stdNormalTail t / stdNormalTail (t - c.a)) := by
      have hq_low_pos : 0 < c.pi0 * stdNormalTail t / stdNormalTail (t - c.a) :=
        div_pos (mul_pos c.pi0_pos (stdNormalTail_pos t)) (stdNormalTail_pos (t - c.a))
      rw [div_le_div_iff₀ (oracleFdr_pos c t) hq_low_pos]
      have hnum_nonneg : 0 ≤ c.pi0 * c.pi1 * stdNormalTail (t - c.a) / accProb c t :=
        div_nonneg (mul_nonneg (mul_nonneg c.pi0_pos.le c.hpi1_pos.le)
          (stdNormalTail_nonneg _)) (accProb_pos c t).le
      calc (c.pi1 - oracleFnr c t) * (c.pi0 * stdNormalTail t / stdNormalTail (t - c.a))
          ≤ (c.pi0 * c.pi1 * stdNormalTail (t - c.a) / accProb c t) *
              (c.pi0 * stdNormalTail t / stdNormalTail (t - c.a)) :=
            mul_le_mul_of_nonneg_right h_r_gap hq_low_pos.le
        _ ≤ (c.pi0 * c.pi1 * stdNormalTail (t - c.a) / accProb c t) * oracleFdr c t :=
            mul_le_mul_of_nonneg_left h_q_low hnum_nonneg
    have hsimp : (c.pi0 * c.pi1 * stdNormalTail (t - c.a) / accProb c t) /
        (c.pi0 * stdNormalTail t / stdNormalTail (t - c.a)) =
        c.pi1 * stdNormalTail (t - c.a) ^ 2 / (accProb c t * stdNormalTail t) := by
      field_simp [c.pi0_pos.ne', (accProb_pos c t).ne', (stdNormalTail_pos t).ne',
        (stdNormalTail_pos (t - c.a)).ne']
    have h2 : c.pi1 * stdNormalTail (t - c.a) ^ 2 / (accProb c t * stdNormalTail t) ≤
        (2 * c.pi1 / c.pi0) * (stdNormalPDF (t - c.a) ^ 2 / stdNormalPDF (t + 1)) := by
      have hnum : c.pi1 * stdNormalTail (t - c.a) ^ 2 ≤ c.pi1 * stdNormalPDF (t - c.a) ^ 2 := by
        have hsq : stdNormalTail (t - c.a) ^ 2 ≤ stdNormalPDF (t - c.a) ^ 2 :=
          pow_le_pow_left₀ (stdNormalTail_nonneg _) hmills 2
        exact mul_le_mul_of_nonneg_left hsq c.hpi1_pos.le
      have hden : (c.pi0 / 2) * stdNormalPDF (t + 1) ≤ accProb c t * stdNormalTail t :=
        mul_le_mul hs_ge hlow_t (stdNormalPDF_nonneg _) (accProb_pos c t).le
      have hden_pos : 0 < (c.pi0 / 2) * stdNormalPDF (t + 1) :=
        mul_pos (by linarith [c.pi0_pos]) (stdNormalPDF_pos _)
      have hstep : c.pi1 * stdNormalTail (t - c.a) ^ 2 / (accProb c t * stdNormalTail t) ≤
          c.pi1 * stdNormalPDF (t - c.a) ^ 2 / ((c.pi0 / 2) * stdNormalPDF (t + 1)) := by
        rw [div_le_div_iff₀ (mul_pos (accProb_pos c t) (stdNormalTail_pos t)) hden_pos]
        have hnum_nonneg : 0 ≤ c.pi1 * stdNormalPDF (t - c.a) ^ 2 := by
          have := c.hpi1_pos; positivity
        calc c.pi1 * stdNormalTail (t - c.a) ^ 2 * (c.pi0 / 2 * stdNormalPDF (t + 1))
            ≤ c.pi1 * stdNormalPDF (t - c.a) ^ 2 * (c.pi0 / 2 * stdNormalPDF (t + 1)) :=
              mul_le_mul_of_nonneg_right hnum hden_pos.le
          _ ≤ c.pi1 * stdNormalPDF (t - c.a) ^ 2 * (accProb c t * stdNormalTail t) :=
              mul_le_mul_of_nonneg_left hden hnum_nonneg
      have hrew : c.pi1 * stdNormalPDF (t - c.a) ^ 2 / ((c.pi0 / 2) * stdNormalPDF (t + 1)) =
          (2 * c.pi1 / c.pi0) * (stdNormalPDF (t - c.a) ^ 2 / stdNormalPDF (t + 1)) := by
        field_simp [c.pi0_pos.ne', (stdNormalPDF_pos (t + 1)).ne']
      linarith
    linarith
  have hpdf_quot : stdNormalPDF (t - c.a) ^ 2 / stdNormalPDF (t + 1) =
      stdNormalPeak * Real.exp (-(t ^ 2) / 2 + (2 * c.a + 1) * t - c.a ^ 2 + 1 / 2) := by
    unfold stdNormalPDF stdNormalPeak
    have hM_ne : (Real.sqrt (2 * Real.pi))⁻¹ ≠ 0 := stdNormalPeak_pos.ne'
    have hexp_sq : (Real.exp (-((t - c.a) ^ 2) / 2)) ^ 2 = Real.exp (-((t - c.a) ^ 2)) := by
      rw [sq, ← Real.exp_add]
      congr 1; ring
    rw [mul_pow, hexp_sq]
    have hdiv_exp : Real.exp (-((t - c.a) ^ 2)) / Real.exp (-((t + 1) ^ 2) / 2) =
        Real.exp (-(t ^ 2) / 2 + (2 * c.a + 1) * t - c.a ^ 2 + 1 / 2) := by
      rw [← Real.exp_sub]
      congr 1; ring
    calc (Real.sqrt (2 * Real.pi))⁻¹ ^ 2 * Real.exp (-((t - c.a) ^ 2)) /
          ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((t + 1) ^ 2) / 2))
        = (Real.sqrt (2 * Real.pi))⁻¹ *
            (Real.exp (-((t - c.a) ^ 2)) / Real.exp (-((t + 1) ^ 2) / 2)) := by
          field_simp [hM_ne, (Real.exp_pos _).ne']
      _ = (Real.sqrt (2 * Real.pi))⁻¹ *
            Real.exp (-(t ^ 2) / 2 + (2 * c.a + 1) * t - c.a ^ 2 + 1 / 2) := by
          rw [hdiv_exp]
  have hexp_le : Real.exp (-(t ^ 2) / 2 + (2 * c.a + 1) * t - c.a ^ 2 + 1 / 2) ≤
      Real.exp (1 / 2) / (t / 2) := by
    have harg : -(t ^ 2) / 2 + (2 * c.a + 1) * t - c.a ^ 2 + 1 / 2 ≤ 1 / 2 - t / 2 := by
      nlinarith [sq_nonneg c.a]
    calc Real.exp (-(t ^ 2) / 2 + (2 * c.a + 1) * t - c.a ^ 2 + 1 / 2)
        ≤ Real.exp (1 / 2 - t / 2) := Real.exp_le_exp.mpr harg
      _ = Real.exp (1 / 2) / Real.exp (t / 2) := Real.exp_sub _ _
      _ ≤ Real.exp (1 / 2) / (t / 2) := by
          have ht2 : 0 < t / 2 := by linarith
          have hlin : t / 2 ≤ Real.exp (t / 2) := by linarith [Real.add_one_le_exp (t / 2)]
          rw [div_le_div_iff₀ (Real.exp_pos _) ht2]
          exact mul_le_mul_of_nonneg_left hlin (Real.exp_pos _).le
  have hfinal_lt : (c.pi1 - oracleFnr c t) / oracleFdr c t < kappa0 c := by
    have hmul_bound : (2 * c.pi1 / c.pi0) * (stdNormalPDF (t - c.a) ^ 2 / stdNormalPDF (t + 1)) ≤
        C / (t / 2) := by
      rw [hpdf_quot]
      have hcoeff : 0 ≤ (2 * c.pi1 / c.pi0) * stdNormalPeak := by
        have h1 := c.hpi1_pos; have h0 := c.pi0_pos; have hM := stdNormalPeak_pos; positivity
      calc (2 * c.pi1 / c.pi0) *
            (stdNormalPeak * Real.exp (-(t ^ 2) / 2 + (2 * c.a + 1) * t - c.a ^ 2 + 1 / 2))
          = ((2 * c.pi1 / c.pi0) * stdNormalPeak) *
              Real.exp (-(t ^ 2) / 2 + (2 * c.a + 1) * t - c.a ^ 2 + 1 / 2) := by ring
        _ ≤ ((2 * c.pi1 / c.pi0) * stdNormalPeak) * (Real.exp (1 / 2) / (t / 2)) :=
            mul_le_mul_of_nonneg_left hexp_le hcoeff
        _ = C / (t / 2) := by dsimp [C]; ring
    have hC_lt : C / (t / 2) < kappa0 c := by
      rw [div_lt_iff₀ (by linarith : (0 : ℝ) < t / 2)]
      have hmul := (div_lt_iff₀ (kappa0_pos c)).mp (show 2 * C / kappa0 c < t by linarith)
      linarith
    linarith
  have hq_pos := oracleFdr_pos c t
  have hmul := (div_lt_iff₀ hq_pos).mp hfinal_lt
  linarith

/-- **Lemma 9.7 (`lem:not-chord`, corollary)**: The threshold curve `Γ_a` is not contained in
any line `A q + B r = D` with `(A, B) ≠ (0, 0)`. -/
theorem thresholdCurve_not_collinear (c : CurveParams) (A B D : ℝ) (hAB : A ≠ 0 ∨ B ≠ 0) :
    ¬ (∀ z ∈ thresholdCurve c, A * z.1 + B * z.2 = D) := by
  intro hline
  have h0 := hline (0, c.pi1) ⟨.posInf, rfl⟩
  have h1 := hline (c.pi0, 0) ⟨.negInf, rfl⟩
  simp only [mul_zero, zero_add, add_zero] at h0 h1
  have hB_ne : B ≠ 0 := by
    intro hB0
    subst hB0
    simp only [zero_mul] at h0
    have hD0 : D = 0 := h0.symm
    subst hD0
    have hA0 : A = 0 := (mul_eq_zero.mp h1).resolve_right c.pi0_pos.ne'
    rcases hAB with h | h <;> contradiction
  obtain ⟨t₀, ht₀⟩ := exists_threshold_above_chord c
  have hgt := ht₀ t₀ le_rfl
  have hpt := hline (oracleFdr c t₀, oracleFnr c t₀) ⟨.finite t₀, rfl⟩
  have hA_eq : A = B * kappa0 c := by
    unfold kappa0
    field_simp [c.pi0_pos.ne']
    linarith
  have hcomb : B * (oracleFnr c t₀ + kappa0 c * oracleFdr c t₀ - c.pi1) = 0 := by
    rw [hA_eq] at hpt
    linarith
  have hzero := (mul_eq_zero.mp hcomb).resolve_left hB_ne
  linarith

/-- **Theorem 9.8 (`thm:gap-dichotomy`, eq. `eq:chord-criterion`)**: Exact algebraic identity
showing the chord/strict case distinction depends on `π₁` only through `w = π₀ π₁`. -/
theorem chord_criterion_identity (c : CurveParams) (t : ℝ) :
    let w := c.pi0 * c.pi1
    let F0 := stdNormalCDF t
    let F1 := stdNormalCDF (t - c.a)
    let G0 := stdNormalTail t
    let G1 := stdNormalTail (t - c.a)
    (accProb c t * rejProb c t / c.pi1) *
      (oracleFnr c t + kappa0 c * oracleFdr c t - c.pi1) =
    (1 - w) * F1 * G0 + w * F1 * G1 - w * F0 * (F0 - F1) := by
  intro w F0 F1 G0 G1
  dsimp only [w, F0, F1, G0, G1]
  unfold oracleFnr oracleFdr kappa0
  have hpi0 : c.pi0 ≠ 0 := c.pi0_pos.ne'
  have hpi1 : c.pi1 ≠ 0 := c.hpi1_pos.ne'
  have hs : accProb c t ≠ 0 := (accProb_pos c t).ne'
  have hp : rejProb c t ≠ 0 := (rejProb_pos c t).ne'
  field_simp [hpi0, hpi1, hs, hp]
  unfold accProb rejProb CurveParams.pi0
  rw [stdNormalTail_eq_one_sub_cdf t, stdNormalTail_eq_one_sub_cdf (t - c.a)]
  ring

/-- **Theorem 9.8(a) (`thm:gap-dichotomy`, chord case)**: `B_a = ℓ` on `[0, 1]` if and only if
`r_a(t) + κ₀ q_a(t) ≥ π₁` for every `t ∈ ℝ`. -/
theorem chord_case_iff (c : CurveParams) :
    (∀ t : ℝ, c.pi1 ≤ oracleFnr c t + kappa0 c * oracleFdr c t) ↔
      (∀ α ∈ Set.Icc (0 : ℝ) 1, oracleFrontier c α = endpointChord c α) := by
  constructor
  · intro hall α hα
    apply le_antisymm (oracleFrontier_le_endpointChord c hα.1)
    rcases le_or_gt α c.pi0 with hle | hgt
    · rw [endpointChord_eq_sub_kappa0 c hle]
      have hH_ge : c.pi1 ≤ oracleWeightedVal c (kappa0 c) := by
        obtain ⟨tstar, htstar⟩ := oracleWeightedVal_attained c (kappa0 c)
        rw [← htstar]
        cases tstar with
        | negInf =>
          simp only [extOracleFdr, extOracleFnr, zero_add, kappa0]
          field_simp [c.pi0_pos.ne']
          rfl
        | posInf =>
          simp [extOracleFdr, extOracleFnr]
        | finite t =>
          exact hall t
      obtain ⟨l, hl, t₁, t₂, hfst, hval⟩ := oracleFrontier_attained_twoPoint c hα.1
      have hmem : (l * extOracleFdr c t₁ + (1 - l) * extOracleFdr c t₂, oracleFrontier c α) ∈
          oracleHull c := by
        rw [← hval]
        exact twoPointHull_subset_convexHull (thresholdCurve c)
          ⟨l, hl, thresholdPoint c t₁, ⟨t₁, rfl⟩, thresholdPoint c t₂, ⟨t₂, rfl⟩, rfl⟩
      have hhull := oracleWeightedVal_le_hull c (kappa0 c) hmem
      nlinarith [kappa0_pos c]
    · rw [endpointChord_eq_zero_of_ge_pi0 c hgt.le, oracleFrontier_eq_zero_of_ge_pi0 c hgt.le]
  · intro hEq t
    have hq_bounds := extOracleFdr_bounds c (.finite t)
    have hq_mem : oracleFdr c t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨hq_bounds.1, le_trans hq_bounds.2 c.pi0_lt_one.le⟩
    have hle : oracleFrontier c (oracleFdr c t) ≤ oracleFnr c t :=
      oracleFrontier_le_of_mem c (thresholdPoint_mem_oracleHull c (.finite t)) le_rfl
    rw [hEq (oracleFdr c t) hq_mem, endpointChord_eq_sub_kappa0 c (oracleFdr_lt_pi0 c t).le] at hle
    linarith

/-- **Theorem 9.8(b) (`thm:gap-dichotomy`, strict case)**: `B_a(α) < ℓ(α)` for every
`α ∈ (0, π₀)` if and only if `r_a(t) + κ₀ q_a(t) < π₁` for some `t ∈ ℝ`. -/
theorem strict_case_iff (c : CurveParams) :
    (∃ t : ℝ, oracleFnr c t + kappa0 c * oracleFdr c t < c.pi1) ↔
      (∀ α ∈ Set.Ioo (0 : ℝ) c.pi0, oracleFrontier c α < endpointChord c α) := by
  constructor
  · rintro ⟨tbar, htbar⟩ α hα
    set qbar := oracleFdr c tbar
    have hqbar0 : 0 < qbar := oracleFdr_pos c tbar
    have hqbar1 : qbar < c.pi0 := oracleFdr_lt_pi0 c tbar
    have hstrict_qbar : oracleFrontier c qbar < endpointChord c qbar := by
      have hle : oracleFrontier c qbar ≤ oracleFnr c tbar :=
        oracleFrontier_le_of_mem c (thresholdPoint_mem_oracleHull c (.finite tbar)) le_rfl
      rw [endpointChord_eq_sub_kappa0 c hqbar1.le]
      linarith
    have hle_α := oracleFrontier_le_endpointChord c hα.1.le
    refine lt_of_le_of_ne hle_α (fun heq => ?_)
    rcases lt_trichotomy qbar α with hlt | rfl | hgt
    · -- Write α as a convex combination of qbar and π₀
      have hden : 0 < c.pi0 - qbar := sub_pos.mpr hqbar1
      set θ : ℝ := (c.pi0 - α) / (c.pi0 - qbar)
      have hθ0 : 0 < θ := div_pos (sub_pos.mpr hα.2) hden
      have hθ1 : θ < 1 := (div_lt_one hden).mpr (by linarith)
      have hcomb : θ * qbar + (1 - θ) * c.pi0 = α := by
        dsimp [θ]; field_simp [hden.ne']; ring
      have hconv := (oracleFrontier_convexOn_Ici c).2 hqbar0.le c.pi0_pos.le
        hθ0.le (sub_nonneg.mpr hθ1.le) (by ring)
      simp only [smul_eq_mul, hcomb] at hconv
      rw [oracleFrontier_eq_zero_of_ge_pi0 c le_rfl, mul_zero, add_zero] at hconv
      rw [heq, endpointChord_eq_sub_kappa0 c hα.2.le] at hconv
      rw [endpointChord_eq_sub_kappa0 c hqbar1.le] at hstrict_qbar
      have haff : c.pi1 - kappa0 c * α = θ * (c.pi1 - kappa0 c * qbar) := by
        unfold kappa0; dsimp [θ]; field_simp [c.pi0_pos.ne', hden.ne']
      nlinarith
    · linarith
    · -- Write α as a convex combination of 0 and qbar
      have hden : 0 < qbar := hqbar0
      set θ : ℝ := α / qbar
      have hθ0 : 0 < θ := div_pos hα.1 hden
      have hθ1 : θ < 1 := (div_lt_one hden).mpr hgt
      have hcomb : (1 - θ) * 0 + θ * qbar = α := by
        dsimp [θ]; field_simp [hden.ne']; ring
      have hconv := (oracleFrontier_convexOn_Ici c).2 (Set.mem_Ici.mpr (le_rfl : (0 : ℝ) ≤ 0))
        hqbar0.le (sub_nonneg.mpr hθ1.le) hθ0.le (by ring)
      simp only [smul_eq_mul, hcomb] at hconv
      rw [oracleFrontier_zero] at hconv
      rw [heq, endpointChord_eq_sub_kappa0 c hα.2.le] at hconv
      rw [endpointChord_eq_sub_kappa0 c hqbar1.le] at hstrict_qbar
      have haff : c.pi1 - kappa0 c * α =
          (1 - θ) * c.pi1 + θ * (c.pi1 - kappa0 c * qbar) := by
        dsimp [θ]; field_simp [hden.ne']; ring
      nlinarith
  · intro hstrict
    by_contra hnot
    push Not at hnot
    have hchord := (chord_case_iff c).mp hnot
    have hmid_mem : c.pi0 / 2 ∈ Set.Ioo (0 : ℝ) c.pi0 :=
      ⟨by linarith [c.pi0_pos], by linarith [c.pi0_pos]⟩
    have hmid_Icc : c.pi0 / 2 ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith [c.pi0_pos], by linarith [c.pi0_lt_one]⟩
    have h1 := hstrict (c.pi0 / 2) hmid_mem
    have h2 := hchord (c.pi0 / 2) hmid_Icc
    linarith

/-- **Theorem 9.8 (`thm:gap-dichotomy`, exact dichotomy)**: Exactly one of the chord case
(`B_a = ℓ` on `[0, 1]`) and the strict case (`B_a < ℓ` on `(0, π₀)`) occurs. -/
theorem frontier_dichotomy (c : CurveParams) :
    ((∀ α ∈ Set.Icc (0 : ℝ) 1, oracleFrontier c α = endpointChord c α) ∧
      ¬ (∀ α ∈ Set.Ioo (0 : ℝ) c.pi0, oracleFrontier c α < endpointChord c α)) ∨
    ((∀ α ∈ Set.Ioo (0 : ℝ) c.pi0, oracleFrontier c α < endpointChord c α) ∧
      ¬ (∀ α ∈ Set.Icc (0 : ℝ) 1, oracleFrontier c α = endpointChord c α)) := by
  by_cases h : ∀ t : ℝ, c.pi1 ≤ oracleFnr c t + kappa0 c * oracleFdr c t
  · left
    refine ⟨(chord_case_iff c).mp h, fun hstrict => ?_⟩
    obtain ⟨t, ht⟩ := (strict_case_iff c).mpr hstrict
    linarith [h t]
  · right
    push Not at h
    refine ⟨(strict_case_iff c).mp h, fun hchord => ?_⟩
    obtain ⟨t, ht⟩ := h
    linarith [(chord_case_iff c).mpr hchord t]

end GaussianFdrFnr
