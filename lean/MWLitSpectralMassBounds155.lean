import MWLitFibreSpectralProjectors149
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Module
/-! Job gm-massrow-1212-501fcf (planner unit gm/155/U155M, card
GmMassRowSpectralBoundsU155M1212).  Lean port of the accepted Written330 P4 coefficient
estimate (y4-shell-330-72d781 PROOF.md:98-105) for the literal 920 mass rows built from the
accepted actual-fibre projectors `MWLitFibreSpectralProjectors149.E149`.

Route (planner, verbatim in spirit): expand the integer sums; every row is a combination
`p • E(-2) + q • E(-1) + r(y) • E 1 + s(y) • E 2`; one coefficient estimate
(`norm_comb_le`: all four coefficients bounded by `t` gives norm `≤ t * Sspec`) is applied
to the value form (`t = 1`) and to the difference form (`t = |y - z| / 2`); the relative
Holder form follows from `|y - z| ≤ delta * y ≤ 4 * delta` and `delta ≤ delta ^ (1/3)` on
`[0,1]` (`Real.rpow_le_rpow_of_exponent_ge'` at exponents `1` and `1/3`, `delta = 0`
included).  Only `‖E a‖ ≥ 0`, the triangle inequality and `norm_smul` are used: no
norm-one, Hilbert or projector-law assumption.  Heights `0, 4` are evaluations of finite
polynomials only.  No `Classical.choose` in any data definition; this module does not
import the skeleton. -/
open scoped BigOperators
set_option autoImplicit false

namespace MWLitSpectralMassBounds155

section Generic

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The literal `Sspec` formula (920), as a reusable top-level definition. -/
noncomputable def sspecOf (E : ℤ → F) : ℝ :=
  ∑ a ∈ ({-2, -1, 1, 2} : Finset ℤ), ‖E a‖

/-- The literal 920 mass-row formula, as a reusable top-level definition. -/
noncomputable def massRow (E : ℤ → F) (j : Fin 5) (y : ℝ) : F :=
  if j = 0 then
    (∑ a ∈ ({-2, -1} : Finset ℤ), (-1 / (a : ℝ)) • E a) -
      ∑ a ∈ ({1, 2} : Finset ℤ),
        ((1 - (y / 4) ^ a.toNat) / (a : ℝ)) • E a
  else if j = 4 then
    (y / 4) • E 1 + (y / 4) ^ 2 • E 2
  else 0

/-- A combination of the four labelled projectors. -/
noncomputable def comb (E : ℤ → F) (p q r s : ℝ) : F :=
  p • E (-2) + q • E (-1) + r • E 1 + s • E 2

theorem sspecOf_eq (E : ℤ → F) :
    sspecOf E = ‖E (-2)‖ + ‖E (-1)‖ + ‖E 1‖ + ‖E 2‖ := by
  unfold sspecOf
  rw [Finset.sum_insert (show (-2 : ℤ) ∉ ({-1, 1, 2} : Finset ℤ) by decide),
    Finset.sum_insert (show (-1 : ℤ) ∉ ({1, 2} : Finset ℤ) by decide),
    Finset.sum_pair (show (1 : ℤ) ≠ 2 by decide)]
  ring

theorem sspecOf_nonneg (E : ℤ → F) : 0 ≤ sspecOf E :=
  Finset.sum_nonneg (fun a _ => norm_nonneg (E a))

theorem comb_sub (E : ℤ → F) (p q r s p' q' r' s' : ℝ) :
    comb E p q r s - comb E p' q' r' s' =
      comb E (p - p') (q - q') (r - r') (s - s') := by
  unfold comb
  module

/-- The one coefficient estimate. -/
theorem norm_comb_le (E : ℤ → F) (p q r s t : ℝ)
    (hp : |p| ≤ t) (hq : |q| ≤ t) (hr : |r| ≤ t) (hs : |s| ≤ t) :
    ‖comb E p q r s‖ ≤ t * sspecOf E := by
  rw [sspecOf_eq]
  unfold comb
  have a1 := norm_add_le (p • E (-2) + q • E (-1) + r • E 1) (s • E 2)
  have a2 := norm_add_le (p • E (-2) + q • E (-1)) (r • E 1)
  have a3 := norm_add_le (p • E (-2)) (q • E (-1))
  have n1 : ‖p • E (-2)‖ = |p| * ‖E (-2)‖ := by rw [norm_smul, Real.norm_eq_abs]
  have n2 : ‖q • E (-1)‖ = |q| * ‖E (-1)‖ := by rw [norm_smul, Real.norm_eq_abs]
  have n3 : ‖r • E 1‖ = |r| * ‖E 1‖ := by rw [norm_smul, Real.norm_eq_abs]
  have n4 : ‖s • E 2‖ = |s| * ‖E 2‖ := by rw [norm_smul, Real.norm_eq_abs]
  have e1 := mul_le_mul_of_nonneg_right hp (norm_nonneg (E (-2)))
  have e2 := mul_le_mul_of_nonneg_right hq (norm_nonneg (E (-1)))
  have e3 := mul_le_mul_of_nonneg_right hr (norm_nonneg (E 1))
  have e4 := mul_le_mul_of_nonneg_right hs (norm_nonneg (E 2))
  rw [mul_add, mul_add, mul_add]
  linarith

theorem massRow_zero (E : ℤ → F) (y : ℝ) :
    massRow E 0 y = comb E (1 / 2) 1 (-(1 - y / 4)) (-((1 - (y / 4) ^ 2) / 2)) := by
  unfold massRow comb
  rw [if_pos rfl, Finset.sum_pair (show (-2 : ℤ) ≠ -1 by decide),
    Finset.sum_pair (show (1 : ℤ) ≠ 2 by decide)]
  have h1 : (1 : ℤ).toNat = 1 := rfl
  have h2 : (2 : ℤ).toNat = 2 := rfl
  rw [h1, h2]
  push_cast
  module

theorem massRow_four (E : ℤ → F) (y : ℝ) :
    massRow E 4 y = comb E 0 0 (y / 4) ((y / 4) ^ 2) := by
  unfold massRow comb
  rw [if_neg (show (4 : Fin 5) ≠ 0 by decide), if_pos rfl]
  module

theorem massRow_other (E : ℤ → F) (j : Fin 5) (y : ℝ) (h0 : j ≠ 0) (h4 : j ≠ 4) :
    massRow E j y = comb E 0 0 0 0 := by
  unfold massRow comb
  rw [if_neg h0, if_neg h4]
  module

theorem abs_quarter_sub (y z : ℝ) : |y / 4 - z / 4| ≤ |y - z| / 2 := by
  rw [show y / 4 - z / 4 = (y - z) / 4 by ring, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  linarith [abs_nonneg (y - z)]

theorem abs_sq_quarter_sub (y z : ℝ) (hy0 : 0 ≤ y) (hy4 : y ≤ 4) (hz0 : 0 ≤ z)
    (hz4 : z ≤ 4) : |(y / 4) ^ 2 - (z / 4) ^ 2| ≤ |y - z| / 2 := by
  rw [show (y / 4) ^ 2 - (z / 4) ^ 2 = (y - z) * ((y + z) / 16) by ring, abs_mul,
    abs_of_nonneg (by linarith : (0 : ℝ) ≤ (y + z) / 16)]
  have hyz : (y + z) / 16 ≤ 1 / 2 := by linarith
  calc |y - z| * ((y + z) / 16) ≤ |y - z| * (1 / 2) :=
        mul_le_mul_of_nonneg_left hyz (abs_nonneg _)
    _ = |y - z| / 2 := by ring

/-- Every row is a four-term combination with value coefficients bounded by `1` and
height-difference coefficients bounded by `|y - z| / 2` on the closed interval `[0,4]`. -/
theorem massRow_cases (E : ℤ → F) (j : Fin 5) :
    ∃ p q : ℝ, ∃ r s : ℝ → ℝ,
      (∀ y, massRow E j y = comb E p q (r y) (s y)) ∧
      (∀ y, 0 ≤ y → y ≤ 4 → |p| ≤ 1 ∧ |q| ≤ 1 ∧ |r y| ≤ 1 ∧ |s y| ≤ 1) ∧
      (∀ y z, 0 ≤ y → y ≤ 4 → 0 ≤ z → z ≤ 4 →
        |r y - r z| ≤ |y - z| / 2 ∧ |s y - s z| ≤ |y - z| / 2) := by
  by_cases h0 : j = 0
  · subst h0
    refine ⟨1 / 2, 1, fun y => -(1 - y / 4), fun y => -((1 - (y / 4) ^ 2) / 2),
      fun y => massRow_zero E y, ?_, ?_⟩
    · intro y hy0 hy4
      dsimp only
      have hx2 : (y / 4) ^ 2 ≤ 1 := by nlinarith
      have hx0 : 0 ≤ (y / 4) ^ 2 := sq_nonneg _
      refine ⟨abs_le.mpr ⟨by norm_num, by norm_num⟩, abs_le.mpr ⟨by norm_num, by norm_num⟩,
        abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · intro y z hy0 hy4 hz0 hz4
      dsimp only
      constructor
      · have := abs_quarter_sub y z
        rw [show -(1 - y / 4) - -(1 - z / 4) = y / 4 - z / 4 by ring]
        exact this
      · have := abs_sq_quarter_sub y z hy0 hy4 hz0 hz4
        rw [show -((1 - (y / 4) ^ 2) / 2) - -((1 - (z / 4) ^ 2) / 2) =
            ((y / 4) ^ 2 - (z / 4) ^ 2) / 2 by ring, abs_div,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith [abs_nonneg ((y / 4) ^ 2 - (z / 4) ^ 2)]
  · by_cases h4 : j = 4
    · subst h4
      refine ⟨0, 0, fun y => y / 4, fun y => (y / 4) ^ 2,
        fun y => massRow_four E y, ?_, ?_⟩
      · intro y hy0 hy4
        dsimp only
        have hx2 : (y / 4) ^ 2 ≤ 1 := by nlinarith
        have hx0 : 0 ≤ (y / 4) ^ 2 := sq_nonneg _
        refine ⟨by norm_num, by norm_num, abs_le.mpr ⟨by linarith, by linarith⟩,
          abs_le.mpr ⟨by linarith, by linarith⟩⟩
      · intro y z hy0 hy4 hz0 hz4
        exact ⟨abs_quarter_sub y z, abs_sq_quarter_sub y z hy0 hy4 hz0 hz4⟩
    · refine ⟨0, 0, fun _ => 0, fun _ => 0,
        fun y => massRow_other E j y h0 h4, ?_, ?_⟩
      · intro y _ _
        dsimp only
        refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
      · intro y z _ _ _ _
        have h : (0 : ℝ) ≤ |y - z| / 2 := by positivity
        dsimp only
        simp only [sub_self, abs_zero]
        exact ⟨h, h⟩

/-- Lipschitz (difference) form at constant `Sspec / 2`. -/
theorem massRow_lip (E : ℤ → F) (j : Fin 5) (y z : ℝ) (hy0 : 0 ≤ y) (hy4 : y ≤ 4)
    (hz0 : 0 ≤ z) (hz4 : z ≤ 4) :
    ‖massRow E j y - massRow E j z‖ ≤ (sspecOf E / 2) * |y - z| := by
  obtain ⟨p, q, r, s, hm, -, hl⟩ := massRow_cases E j
  obtain ⟨hr, hs⟩ := hl y z hy0 hy4 hz0 hz4
  rw [hm, hm, comb_sub]
  have hd : 0 ≤ |y - z| / 2 := by positivity
  have hpp : |p - p| ≤ |y - z| / 2 := by rw [sub_self, abs_zero]; exact hd
  have hqq : |q - q| ≤ |y - z| / 2 := by rw [sub_self, abs_zero]; exact hd
  have h := norm_comb_le E (p - p) (q - q) (r y - r z) (s y - s z) (|y - z| / 2)
    hpp hqq hr hs
  calc _ ≤ |y - z| / 2 * sspecOf E := h
    _ = (sspecOf E / 2) * |y - z| := by ring

/-- The generic four-conjunct bound, for any integer-indexed family in a real normed space. -/
theorem massBounds (E : ℤ → F) :
    0 ≤ sspecOf E ∧
    (∀ (j : Fin 5) (y : ℝ), 0 ≤ y → y ≤ 4 → ‖massRow E j y‖ ≤ sspecOf E) ∧
    (∀ (j : Fin 5) (y z : ℝ), 0 ≤ y → y ≤ 4 → 0 ≤ z → z ≤ 4 →
      ‖massRow E j y - massRow E j z‖ ≤ (sspecOf E / 2) * |y - z|) ∧
    (∀ (j : Fin 5) (y z delta : ℝ),
      0 < y → y ≤ 4 → 0 ≤ z → z ≤ 4 → 0 ≤ delta → delta ≤ 1 →
      |y - z| ≤ delta * y →
      ‖massRow E j y - massRow E j z‖ ≤ 2 * sspecOf E * Real.rpow delta (1 / 3 : ℝ)) := by
  have hS0 := sspecOf_nonneg E
  refine ⟨hS0, ?_, fun j y z hy0 hy4 hz0 hz4 => massRow_lip E j y z hy0 hy4 hz0 hz4, ?_⟩
  · intro j y hy0 hy4
    obtain ⟨p, q, r, s, hm, hv, -⟩ := massRow_cases E j
    obtain ⟨hp, hq, hr, hs⟩ := hv y hy0 hy4
    rw [hm]
    have h := norm_comb_le E p q (r y) (s y) 1 hp hq hr hs
    linarith
  · intro j y z delta hy0 hy4 hz0 hz4 hd0 hd1 hyz
    have h1 := massRow_lip E j y z hy0.le hy4 hz0 hz4
    have hyz4 : |y - z| ≤ delta * 4 := hyz.trans (mul_le_mul_of_nonneg_left hy4 hd0)
    have h2 : (sspecOf E / 2) * |y - z| ≤ (sspecOf E / 2) * (delta * 4) :=
      mul_le_mul_of_nonneg_left hyz4 (div_nonneg hS0 (by norm_num))
    have h3 : delta ≤ Real.rpow delta (1 / 3 : ℝ) := by
      have h := Real.rpow_le_rpow_of_exponent_ge' hd0 hd1 (by norm_num : (0 : ℝ) ≤ 1 / 3)
        (by norm_num : (1 / 3 : ℝ) ≤ 1)
      rw [Real.rpow_one] at h
      exact h
    calc _ ≤ (sspecOf E / 2) * (delta * 4) := h1.trans h2
      _ = 2 * sspecOf E * delta := by ring
      _ ≤ 2 * sspecOf E * Real.rpow delta (1 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_left h3 (by linarith)

end Generic

/-- The planner theorem, verbatim, at the accepted actual-fibre projectors `E149`. -/
theorem spectral_mass_bounds155 :
    let E := MWLitFibreSpectralProjectors149.E149
    let Sspec : ℝ := ∑ a ∈ ({-2, -1, 1, 2} : Finset ℤ), ‖E a‖
    let mass : Fin 5 → ℝ → (KWFmu370.St →L[ℝ] KWFmu370.St) :=
      fun j y =>
        if j = 0 then
          (∑ a ∈ ({-2, -1} : Finset ℤ), (-1 / (a : ℝ)) • E a) -
            ∑ a ∈ ({1, 2} : Finset ℤ),
              ((1 - (y / 4) ^ a.toNat) / (a : ℝ)) • E a
        else if j = 4 then
          (y / 4) • E 1 + (y / 4) ^ 2 • E 2
        else 0
    0 ≤ Sspec ∧
    (∀ (j : Fin 5) (y : ℝ), 0 ≤ y → y ≤ 4 → ‖mass j y‖ ≤ Sspec) ∧
    (∀ (j : Fin 5) (y z : ℝ), 0 ≤ y → y ≤ 4 → 0 ≤ z → z ≤ 4 →
      ‖mass j y - mass j z‖ ≤ (Sspec / 2) * |y - z|) ∧
    (∀ (j : Fin 5) (y z delta : ℝ),
      0 < y → y ≤ 4 → 0 ≤ z → z ≤ 4 → 0 ≤ delta → delta ≤ 1 →
      |y - z| ≤ delta * y →
      ‖mass j y - mass j z‖ ≤ 2 * Sspec * Real.rpow delta (1 / 3 : ℝ)) :=
  massBounds (F := KWFmu370.St →L[ℝ] KWFmu370.St) MWLitFibreSpectralProjectors149.E149

end MWLitSpectralMassBounds155
