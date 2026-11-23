import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
set_option autoImplicit false

/-!
# Literal MW high-frequency radial denominator bounds (planner unit gm/160/U160R0)

Lean port of the zeroth-order part of accepted Written213 P3
(work/parallel-kw/y4-offdiagonal-213-821623/PROOF.md), at the two literal positive radial
columns `a = 1, 2`, evaluated at `v = 4 * l` with `1 ≤ l`.

Exported reusable objects `Rp`, `Vp`, `d`, `q` have exactly the local-`let` bodies of the
planner skeleton; `radial_upper_denominator160` is the planner statement verbatim.
No project import, no choice data, no new analytic premise.
-/

namespace GmOffDiagRadialDenominator160

/-- Positive radial column (literal skeleton body). -/
noncomputable def Rp (a : ℕ) (v : ℝ) : ℝ :=
  if a = 1 then Real.sinh v else Real.cosh v - Real.sinh v / v

/-- Upper-correction numerator (literal skeleton body). -/
noncomputable def Vp (a : ℕ) (v : ℝ) : ℝ :=
  if a = 1 then Real.exp (-v) else (1 + 1 / v) * Real.exp (-v)

/-- Normalized denominator (literal skeleton body). -/
noncomputable def d (a : ℕ) (l : ℝ) : ℝ :=
  if a = 1 then (1 - Real.exp (-8 * l)) / 2
    else (1 - 1 / (4 * l) + Real.exp (-8 * l) * (1 + 1 / (4 * l))) / 2

/-- Scalar upper coefficient `Vp/Rp` at `v = 4 l` (literal skeleton body). -/
noncomputable def q (a : ℕ) (l : ℝ) : ℝ := Vp a (4 * l) / Rp a (4 * l)

theorem Rp_eq : Rp = fun a v => if a = 1 then Real.sinh v else Real.cosh v - Real.sinh v / v :=
  rfl
theorem Vp_eq : Vp = fun a v => if a = 1 then Real.exp (-v) else (1 + 1 / v) * Real.exp (-v) :=
  rfl
theorem d_eq : d = fun a l => if a = 1 then (1 - Real.exp (-8 * l)) / 2
    else (1 - 1 / (4 * l) + Real.exp (-8 * l) * (1 + 1 / (4 * l))) / 2 :=
  rfl
theorem q_eq : q = fun a l => Vp a (4 * l) / Rp a (4 * l) :=
  rfl

/-! ### Column evaluations -/

theorem Rp_one (v : ℝ) : Rp 1 v = Real.sinh v := if_pos rfl
theorem Rp_two (v : ℝ) : Rp 2 v = Real.cosh v - Real.sinh v / v := if_neg (by decide)
theorem Vp_one (v : ℝ) : Vp 1 v = Real.exp (-v) := if_pos rfl
theorem Vp_two (v : ℝ) : Vp 2 v = (1 + 1 / v) * Real.exp (-v) := if_neg (by decide)
theorem d_one (l : ℝ) : d 1 l = (1 - Real.exp (-8 * l)) / 2 := if_pos rfl
theorem d_two (l : ℝ) :
    d 2 l = (1 - 1 / (4 * l) + Real.exp (-8 * l) * (1 + 1 / (4 * l))) / 2 :=
  if_neg (by decide)

/-! ### Scalar facts: `u = exp(-8 l)`, `t = 1/(4 l)` -/

/-- `0 < exp(-8 l) ≤ 1/2` for `1 ≤ l` (via `exp(8 l) ≥ 8 l + 1 ≥ 9`). -/
theorem u_bounds (l : ℝ) (hl : 1 ≤ l) :
    0 < Real.exp (-8 * l) ∧ Real.exp (-8 * l) ≤ 1 / 2 := by
  have hpos : 0 < Real.exp (-8 * l) := Real.exp_pos _
  have h9 : 9 ≤ Real.exp (8 * l) := by
    have := Real.add_one_le_exp (8 * l)
    linarith
  have hprod : Real.exp (-8 * l) * Real.exp (8 * l) = 1 := by
    rw [← Real.exp_add, show -8 * l + 8 * l = 0 by ring, Real.exp_zero]
  refine ⟨hpos, ?_⟩
  nlinarith

/-- `0 < 1/(4 l) ≤ 1/4` for `1 ≤ l`. -/
theorem t_bounds (l : ℝ) (hl : 1 ≤ l) : 0 < 1 / (4 * l) ∧ 1 / (4 * l) ≤ 1 / 4 := by
  have hl0 : 0 < 4 * l := by linarith
  have ht : 1 / (4 * l) * (4 * l) = 1 := one_div_mul_cancel hl0.ne'
  have htpos : 0 < 1 / (4 * l) := by positivity
  refine ⟨htpos, ?_⟩
  nlinarith

/-- `exp(-(4 l)) = exp(4 l) * exp(-8 l)`. -/
theorem exp_neg_four_fac (l : ℝ) :
    Real.exp (-(4 * l)) = Real.exp (4 * l) * Real.exp (-8 * l) := by
  rw [← Real.exp_add]
  congr 1
  ring

/-! ### Exact factorizations (planner first step) -/

theorem factor_one (l : ℝ) : Rp 1 (4 * l) = Real.exp (4 * l) * d 1 l := by
  rw [Rp_one, d_one, Real.sinh_eq, exp_neg_four_fac]
  ring

theorem factor_two (l : ℝ) : Rp 2 (4 * l) = Real.exp (4 * l) * d 2 l := by
  rw [Rp_two, d_two, Real.sinh_eq, Real.cosh_eq, exp_neg_four_fac]
  ring

/-! ### Column-wise six-conjunct statements -/

theorem column_one (l : ℝ) (hl : 1 ≤ l) :
    Rp 1 (4 * l) = Real.exp (4 * l) * d 1 l ∧
      (1 / 4 : ℝ) ≤ d 1 l ∧ d 1 l ≤ 1 ∧ 0 < Rp 1 (4 * l) ∧ 0 < q 1 l ∧
      q 1 l ≤ 4 * Real.exp (-8 * l) := by
  obtain ⟨hu0, hu1⟩ := u_bounds l hl
  have hE : 0 < Real.exp (4 * l) := Real.exp_pos _
  have hfac := factor_one l
  have hdlo : (1 / 4 : ℝ) ≤ d 1 l := by rw [d_one]; linarith
  have hdhi : d 1 l ≤ 1 := by rw [d_one]; linarith
  have hd0 : 0 < d 1 l := by linarith
  have hR : 0 < Rp 1 (4 * l) := by rw [hfac]; exact mul_pos hE hd0
  have hq : q 1 l = Real.exp (-8 * l) / d 1 l := by
    show Vp 1 (4 * l) / Rp 1 (4 * l) = _
    rw [Vp_one, hfac, exp_neg_four_fac, mul_div_mul_left _ _ hE.ne']
  refine ⟨hfac, hdlo, hdhi, hR, ?_, ?_⟩
  · rw [hq]; exact div_pos hu0 hd0
  · rw [hq, div_le_iff₀ hd0]
    nlinarith

theorem column_two (l : ℝ) (hl : 1 ≤ l) :
    Rp 2 (4 * l) = Real.exp (4 * l) * d 2 l ∧
      (3 / 8 : ℝ) ≤ d 2 l ∧ d 2 l ≤ 1 ∧ 0 < Rp 2 (4 * l) ∧ 0 < q 2 l ∧
      q 2 l ≤ 4 * Real.exp (-8 * l) := by
  obtain ⟨hu0, hu1⟩ := u_bounds l hl
  obtain ⟨ht0, ht1⟩ := t_bounds l hl
  have hE : 0 < Real.exp (4 * l) := Real.exp_pos _
  have hfac := factor_two l
  have hut : 0 ≤ Real.exp (-8 * l) * (1 + 1 / (4 * l)) :=
    mul_nonneg hu0.le (by linarith)
  have hut2 : Real.exp (-8 * l) * (1 + 1 / (4 * l)) ≤ 1 / 2 * (1 + 1 / (4 * l)) :=
    mul_le_mul_of_nonneg_right hu1 (by linarith)
  have hdlo : (3 / 8 : ℝ) ≤ d 2 l := by rw [d_two]; linarith
  have hdhi : d 2 l ≤ 1 := by rw [d_two]; linarith
  have hd0 : 0 < d 2 l := by linarith
  have hR : 0 < Rp 2 (4 * l) := by rw [hfac]; exact mul_pos hE hd0
  have hq : q 2 l = (1 + 1 / (4 * l)) * Real.exp (-8 * l) / d 2 l := by
    show Vp 2 (4 * l) / Rp 2 (4 * l) = _
    rw [Vp_two, hfac, exp_neg_four_fac,
      show (1 + 1 / (4 * l)) * (Real.exp (4 * l) * Real.exp (-8 * l))
        = Real.exp (4 * l) * ((1 + 1 / (4 * l)) * Real.exp (-8 * l)) by ring,
      mul_div_mul_left _ _ hE.ne']
  refine ⟨hfac, hdlo, hdhi, hR, ?_, ?_⟩
  · rw [hq]; exact div_pos (mul_pos (by linarith) hu0) hd0
  · rw [hq, div_le_iff₀ hd0]
    have h4d : 1 + 1 / (4 * l) ≤ 4 * d 2 l := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h4d hu0.le]

/-- Planner statement (gm/160/U160R0 lean_skeleton), verbatim. -/
theorem radial_upper_denominator160 :
    let Rp : ℕ → ℝ → ℝ :=
      fun a v => if a = 1 then Real.sinh v else Real.cosh v - Real.sinh v / v
    let Vp : ℕ → ℝ → ℝ :=
      fun a v => if a = 1 then Real.exp (-v) else (1 + 1 / v) * Real.exp (-v)
    let d : ℕ → ℝ → ℝ :=
      fun a l => if a = 1 then (1 - Real.exp (-8 * l)) / 2
        else (1 - 1 / (4 * l) + Real.exp (-8 * l) * (1 + 1 / (4 * l))) / 2
    let q : ℕ → ℝ → ℝ := fun a l => Vp a (4 * l) / Rp a (4 * l)
    ∀ (a : ℕ), (a = 1 ∨ a = 2) → ∀ (l : ℝ), 1 ≤ l →
      Rp a (4 * l) = Real.exp (4 * l) * d a l ∧
      (if a = 1 then (1 / 4 : ℝ) else (3 / 8 : ℝ)) ≤ d a l ∧
      d a l ≤ 1 ∧
      0 < Rp a (4 * l) ∧
      0 < q a l ∧
      q a l ≤ 4 * Real.exp (-8 * l) := by
  intro Rp' Vp' d' q'
  rintro a (rfl | rfl) l hl
  · exact column_one l hl
  · exact column_two l hl

end GmOffDiagRadialDenominator160
