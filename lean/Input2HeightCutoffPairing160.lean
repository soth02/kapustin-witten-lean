import CommDomain371
import Input2CompactInteriorAdjointPairing067
import Mathlib.MeasureTheory.Function.L2Space
set_option autoImplicit false
open MeasureTheory Set KWSeamm280 KWSzaHtail258
open scoped ContDiff InnerProductSpace ComplexInnerProductSpace
namespace Input2HeightCutoffPairing160
theorem height_cutoff_pairing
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
    fderiv ℝ theta x (Pi.single j.castSucc 1) = 0) :
  let f : X3 → CValue := ((u : Carrier muX) : X3 → CValue)
  let a : X3 → CValue :=
    ((LinearPMap.adjoint (KWHx644.T_d d hs) u : Carrier muX) : X3 → CValue)
  let main : X3 → ℂ := fun x =>
    ((theta x ^ 2 : ℝ) : ℂ) *
      (⟪a x, f x⟫_ℂ - ⟪f x, a x⟫_ℂ)
  let error : X3 → ℂ := fun x =>
    ((theta x * fderiv ℝ theta x (Pi.single (2 : Fin 3) 1) : ℝ) : ℂ) *
      (⟪KWPairPrincipal314.principal 2 (f x), f x⟫_ℂ -
        ⟪f x, KWPairPrincipal314.principal 2 (f x)⟫_ℂ)
  Integrable main muX ∧ Integrable error muX ∧
    (∫ x, main x ∂muX) + (∫ x, error x ∂muX) = 0 := by
  intro f a main error
  obtain ⟨C, hC⟩ := hbounded
  -- accepted371: the cutoff image y = theta • u in the same adjoint domain
  obtain ⟨y, hy, hAy⟩ :=
    KWCommDomain371.comm_domain d hs theta htheta ⟨C, hC⟩ u
  -- its essential support lies in the compact positive-height set L
  have hL : IsCompact (K ∩ {x : X3 | delta ≤ x 2}) :=
    hK.inter_right (isClosed_le continuous_const (continuous_apply 2))
  have hLpos : K ∩ {x : X3 | delta ≤ x 2} ⊆ {x : X3 | 0 < x 2} :=
    fun x hx => lt_of_lt_of_le hdelta hx.2
  have hyL : ∀ᵐ x ∂muX, x ∉ K ∩ {x : X3 | delta ≤ x 2} →
      ((y : Carrier muX) : X3 → CValue) x = 0 := by
    filter_upwards [hy, hu] with x hx hux
    intro hxL
    rw [hx]
    by_cases hxK : x ∈ K
    · have h2 : ¬ delta ≤ x 2 := fun h => hxL ⟨hxK, h⟩
      rw [hzero x (le_of_lt (not_le.mp h2))]
      simp
    · rw [hux hxK, smul_zero]
  -- accepted547: diagonal pairing of the compact-interior vector y
  have hpair :=
    Input2CompactInteriorAdjointPairing067.compact_interior_adjoint_pairing
      d hs y _ hL hLpos hyL y
  rw [L2.inner_def, L2.inner_def] at hpair
  have hi1 := L2.integrable_inner (𝕜 := ℂ)
    (LinearPMap.adjoint (KWHx644.T_d d hs) y : Carrier muX) (y : Carrier muX)
  have hi2 := L2.integrable_inner (𝕜 := ℂ)
    (y : Carrier muX) (LinearPMap.adjoint (KWHx644.T_d d hs) y : Carrier muX)
  have hgint : ∫ x, (⟪((LinearPMap.adjoint (KWHx644.T_d d hs) y : Carrier muX) :
        X3 → CValue) x, ((y : Carrier muX) : X3 → CValue) x⟫_ℂ -
      ⟪((y : Carrier muX) : X3 → CValue) x,
        ((LinearPMap.adjoint (KWHx644.T_d d hs) y : Carrier muX) :
          X3 → CValue) x⟫_ℂ) ∂muX = 0 := by
    rw [integral_sub hi1 hi2, hpair, sub_self]
  -- pointwise expansion of the diagonal defect of y
  have hpt : ∀ᵐ x ∂muX, main x + error x =
      ⟪((LinearPMap.adjoint (KWHx644.T_d d hs) y : Carrier muX) :
        X3 → CValue) x, ((y : Carrier muX) : X3 → CValue) x⟫_ℂ -
      ⟪((y : Carrier muX) : X3 → CValue) x,
        ((LinearPMap.adjoint (KWHx644.T_d d hs) y : Carrier muX) :
          X3 → CValue) x⟫_ℂ := by
    filter_upwards [hy, hAy] with x h1 h2
    rw [h1, h2, Fin.sum_univ_three]
    have h0 : fderiv ℝ theta x (Pi.single 0 1) = 0 := htan x 0
    have h1' : fderiv ℝ theta x (Pi.single 1 1) = 0 := htan x 1
    rw [h0, h1']
    simp only [main, error, f, a, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, Complex.conj_ofReal, Complex.ofReal_zero, zero_smul, zero_add]
    push_cast
    ring
  -- integrability of the main term
  have hu1 := L2.integrable_inner (𝕜 := ℂ)
    (LinearPMap.adjoint (KWHx644.T_d d hs) u : Carrier muX) (u : Carrier muX)
  have hu2 := L2.integrable_inner (𝕜 := ℂ)
    (u : Carrier muX) (LinearPMap.adjoint (KWHx644.T_d d hs) u : Carrier muX)
  have hmain : Integrable main muX := by
    refine Integrable.bdd_mul' (c := C ^ 2) (hu1.sub hu2)
      (Complex.continuous_ofReal.comp (htheta.continuous.pow 2)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    have hx := (hC x).1
    simp only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [abs_nonneg (theta x), sq_abs (theta x)]
  have herror : Integrable error muX := by
    refine ((hi1.sub hi2).sub hmain).congr ?_
    filter_upwards [hpt] with x hx
    simp only [Pi.sub_apply]
    rw [← hx]
    ring
  refine ⟨hmain, herror, ?_⟩
  rw [← integral_add hmain herror, integral_congr_ae hpt]
  exact hgint
end Input2HeightCutoffPairing160
