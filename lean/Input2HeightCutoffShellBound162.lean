import Input2HeightCutoffPairing160
import Input2OrdinaryFullRemainder143
import Mathlib.MeasureTheory.Function.L2Space
set_option autoImplicit false
open MeasureTheory Set KWSeamm280 KWSzaHtail258
open scoped ContDiff InnerProductSpace ComplexInnerProductSpace
namespace Input2HeightCutoffShellBound162
theorem height_cutoff_shell_bound
  (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarSmooth d)
  (u : (LinearPMap.adjoint (KWHx644.T_d d hs)).domain)
  (K : Set X3) (hK : IsCompact K)
  (hu : ∀ᵐ x ∂muX, x ∉ K →
    ((u : Carrier muX) : X3 → CValue) x = 0)
  (delta : ℝ) (hdelta : 0 < delta)
  (theta : X3 → ℝ) (htheta : ContDiff ℝ ∞ theta)
  (hbounded : ∃ C : ℝ, ∀ x, |theta x| ≤ C ∧
    ∀ j : Fin 3, |fderiv ℝ theta x (Pi.single j 1)| ≤ C)
  (hzero : ∀ x : X3, x 2 ≤ delta → theta x = 0)
  (htan : ∀ x : X3, ∀ j : Fin 2,
    fderiv ℝ theta x (Pi.single j.castSucc 1) = 0)
  (B : ℝ) (hB : 0 ≤ B)
  (hunit : ∀ x : X3, |theta x| ≤ 1)
  (hderivzero : ∀ x : X3, x 2 ≤ delta ∨ 2 * delta ≤ x 2 →
    fderiv ℝ theta x (Pi.single (2 : Fin 3) 1) = 0)
  (hscale : ∀ x : X3, 0 < x 2 →
    |x 2 * fderiv ℝ theta x (Pi.single (2 : Fin 3) 1)| ≤ B) :
  let f : X3 → CValue := ((u : Carrier muX) : X3 → CValue)
  let shell : Set X3 := {x : X3 | delta < x 2 ∧ x 2 < 2 * delta}
  let mass : X3 → ℝ := fun x => ‖f x‖ ^ 2 / x 2
  let error : X3 → ℂ := fun x =>
    ((theta x * fderiv ℝ theta x (Pi.single (2 : Fin 3) 1) : ℝ) : ℂ) *
      (⟪KWPairPrincipal314.principal 2 (f x), f x⟫_ℂ -
        ⟪f x, KWPairPrincipal314.principal 2 (f x)⟫_ℂ)
  IntegrableOn mass shell muX ∧ Integrable error muX ∧
    (∀ᵐ x ∂muX, ‖error x‖ ≤ (2 * B) * (shell.indicator mass x)) ∧
    ‖∫ x, error x ∂muX‖ ≤ (2 * B) * (∫ x in shell, mass x ∂muX) := by
  intro f shell mass error
  -- the shell is a measurable (open) set
  have hshell : MeasurableSet shell := by
    have h1 : MeasurableSet {x : X3 | delta < x 2} :=
      measurableSet_lt measurable_const (measurable_pi_apply 2)
    have h2 : MeasurableSet {x : X3 | x 2 < 2 * delta} :=
      measurableSet_lt (measurable_pi_apply 2) measurable_const
    exact h1.inter h2
  -- original L2: ‖f‖² is integrable for muX
  have hf2 : Integrable (fun x => ‖f x‖ ^ 2) muX :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp (u : Carrier muX)).1).1
      (Lp.memLp (u : Carrier muX))
  -- measurability of the inverse-height mass density
  have hmeas : AEStronglyMeasurable mass muX := by
    have h1 : AEStronglyMeasurable (fun x => ‖f x‖ ^ 2) muX := hf2.aestronglyMeasurable
    have hm : Measurable (fun x : X3 => x 2) := measurable_pi_apply 2
    have h2 : AEStronglyMeasurable (fun x : X3 => (x 2)⁻¹) muX :=
      hm.inv.aestronglyMeasurable
    refine (h1.mul h2).congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.mul_apply, mass, div_eq_mul_inv]
  -- (1) local shell integrability of ‖f‖²/y, from original L2 alone
  have hmassOn : IntegrableOn mass shell muX := by
    show Integrable mass (muX.restrict shell)
    refine Integrable.mono' (hf2.const_mul delta⁻¹).integrableOn hmeas.restrict ?_
    refine (ae_restrict_iff' hshell).2 (Filter.Eventually.of_forall fun x hx => ?_)
    have hx' : delta < x 2 ∧ x 2 < 2 * delta := hx
    have hy : 0 < x 2 := lt_trans hdelta hx'.1
    have ha : 0 ≤ ‖f x‖ ^ 2 := sq_nonneg _
    show ‖‖f x‖ ^ 2 / x 2‖ ≤ delta⁻¹ * ‖f x‖ ^ 2
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg ha hy.le), div_le_iff₀ hy]
    calc ‖f x‖ ^ 2 = ‖f x‖ ^ 2 * (delta⁻¹ * delta) := by
          rw [inv_mul_cancel₀ hdelta.ne', mul_one]
      _ ≤ ‖f x‖ ^ 2 * (delta⁻¹ * x 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hx'.1.le (inv_nonneg.2 hdelta.le)) ha
      _ = delta⁻¹ * ‖f x‖ ^ 2 * x 2 := by ring
  -- accepted784: the principal symbol is an isometry, hence the defect is ≤ 2‖z‖²
  have hN : ∀ z : CValue,
      ‖⟪KWPairPrincipal314.principal 2 z, z⟫_ℂ - ⟪z, KWPairPrincipal314.principal 2 z⟫_ℂ‖ ≤
        2 * ‖z‖ ^ 2 := by
    intro z
    have h1 := norm_inner_le_norm (𝕜 := ℂ) (KWPairPrincipal314.principal 2 z) z
    have h2 := norm_inner_le_norm (𝕜 := ℂ) z (KWPairPrincipal314.principal 2 z)
    rw [Input2OrdinaryFullRemainder143.principal_norm] at h1 h2
    calc _ ≤ ‖⟪KWPairPrincipal314.principal 2 z, z⟫_ℂ‖ +
            ‖⟪z, KWPairPrincipal314.principal 2 z⟫_ℂ‖ := norm_sub_le _ _
      _ ≤ ‖z‖ * ‖z‖ + ‖z‖ * ‖z‖ := add_le_add h1 h2
      _ = 2 * ‖z‖ ^ 2 := by ring
  -- (3) pointwise (everywhere, hence a.e.) indicator domination with constant 2B
  have hpt : ∀ x, ‖error x‖ ≤ (2 * B) * (shell.indicator mass x) := by
    intro x
    have hnorm : ‖error x‖ = |theta x| * |fderiv ℝ theta x (Pi.single (2 : Fin 3) 1)| *
        ‖⟪KWPairPrincipal314.principal 2 (f x), f x⟫_ℂ -
          ⟪f x, KWPairPrincipal314.principal 2 (f x)⟫_ℂ‖ := by
      simp only [error, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    by_cases hx : x ∈ shell
    · rw [Set.indicator_of_mem hx mass, hnorm]
      have hx' : delta < x 2 ∧ x 2 < 2 * delta := hx
      have hy : 0 < x 2 := lt_trans hdelta hx'.1
      have hD : |fderiv ℝ theta x (Pi.single (2 : Fin 3) 1)| * x 2 ≤ B := by
        have h := hscale x hy
        rw [abs_mul, abs_of_pos hy] at h
        rw [mul_comm]
        exact h
      have hNx := hN (f x)
      show _ ≤ 2 * B * (‖f x‖ ^ 2 / x 2)
      rw [show 2 * B * (‖f x‖ ^ 2 / x 2) = (2 * B * ‖f x‖ ^ 2) / x 2 by ring,
        le_div_iff₀ hy]
      calc |theta x| * |fderiv ℝ theta x (Pi.single (2 : Fin 3) 1)| *
            ‖⟪KWPairPrincipal314.principal 2 (f x), f x⟫_ℂ -
              ⟪f x, KWPairPrincipal314.principal 2 (f x)⟫_ℂ‖ * x 2
          = |theta x| * ((|fderiv ℝ theta x (Pi.single (2 : Fin 3) 1)| * x 2) *
            ‖⟪KWPairPrincipal314.principal 2 (f x), f x⟫_ℂ -
              ⟪f x, KWPairPrincipal314.principal 2 (f x)⟫_ℂ‖) := by ring
        _ ≤ 1 * (B * (2 * ‖f x‖ ^ 2)) :=
            mul_le_mul (hunit x) (mul_le_mul hD hNx (norm_nonneg _) hB)
              (mul_nonneg (mul_nonneg (abs_nonneg _) hy.le) (norm_nonneg _)) zero_le_one
        _ = 2 * B * ‖f x‖ ^ 2 := by ring
    · rw [Set.indicator_of_not_mem hx mass, mul_zero, hnorm]
      have hoff : x 2 ≤ delta ∨ 2 * delta ≤ x 2 := by
        by_contra h
        push_neg at h
        exact hx h
      rw [hderivzero x hoff]
      simp
  -- (2) accepted794: genuine integrability of the literal complex error
  have herror : Integrable error muX := by
    -- restate the let-telescope conclusion with an explicit ascription (L-926d88c7baee)
    have h : Integrable _ muX ∧ Integrable error muX ∧ _ :=
      Input2HeightCutoffPairing160.height_cutoff_pairing d hs u K hK hu delta hdelta
        theta htheta hbounded hzero htan
    exact h.2.1
  -- (4) integrate the actual integrable indicator domination
  have hind : Integrable (shell.indicator mass) muX := hmassOn.integrable_indicator hshell
  refine ⟨hmassOn, herror, Filter.Eventually.of_forall hpt, ?_⟩
  calc ‖∫ x, error x ∂muX‖ ≤ ∫ x, (2 * B) * shell.indicator mass x ∂muX :=
        norm_integral_le_of_norm_le (hind.const_mul (2 * B)) (Filter.Eventually.of_forall hpt)
    _ = (2 * B) * ∫ x, shell.indicator mass x ∂muX := integral_const_mul _ _
    _ = (2 * B) * ∫ x in shell, mass x ∂muX := by rw [integral_indicator hshell]
end Input2HeightCutoffShellBound162
