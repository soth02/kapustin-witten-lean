import CommDomain371
import Mathlib.MeasureTheory.Function.L2Space
set_option autoImplicit false
open MeasureTheory Set KWSeamm280 KWSzaHtail258
open scoped ContDiff InnerProductSpace ComplexInnerProductSpace
namespace Input2AmbientCutoffDiagonal200

theorem pointwise_diagonal_expansion (r : ℝ) (s : Fin 3 → ℝ) (fx ax : CValue) :
    ((r ^ 2 : ℝ) : ℂ) * (⟪ax, fx⟫_ℂ - ⟪fx, ax⟫_ℂ) +
      ∑ j : Fin 3,
        ((r * s j : ℝ) : ℂ) *
          (⟪KWPairPrincipal314.principal j fx, fx⟫_ℂ -
            ⟪fx, KWPairPrincipal314.principal j fx⟫_ℂ) =
      ⟪(r : ℂ) • ax + ∑ j : Fin 3, (s j : ℂ) • KWPairPrincipal314.principal j fx,
        (r : ℂ) • fx⟫_ℂ -
      ⟪(r : ℂ) • fx,
        (r : ℂ) • ax + ∑ j : Fin 3, (s j : ℂ) • KWPairPrincipal314.principal j fx⟫_ℂ := by
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal]
  push_cast
  ring

theorem ambient_cutoff_diagonal_expansion
    (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarSmooth d)
    (u : (LinearPMap.adjoint (KWHx644.T_d d hs)).domain)
    (theta : X3 → ℝ) (htheta : ContDiff ℝ ∞ theta)
    (hbounded : ∃ C : ℝ, ∀ x, |theta x| ≤ C ∧
      ∀ j : Fin 3, |fderiv ℝ theta x (Pi.single j 1)| ≤ C) :
    let f : X3 → CValue := ((u : Carrier muX) : X3 → CValue)
    let a : X3 → CValue :=
      ((LinearPMap.adjoint (KWHx644.T_d d hs) u : Carrier muX) : X3 → CValue)
    let main : X3 → ℂ := fun x =>
      ((theta x ^ 2 : ℝ) : ℂ) *
        (⟪a x, f x⟫_ℂ - ⟪f x, a x⟫_ℂ)
    let error : X3 → ℂ := fun x =>
      ∑ j : Fin 3,
        ((theta x * fderiv ℝ theta x (Pi.single j 1) : ℝ) : ℂ) *
          (⟪KWPairPrincipal314.principal j (f x), f x⟫_ℂ -
            ⟪f x, KWPairPrincipal314.principal j (f x)⟫_ℂ)
    ∃ v : (LinearPMap.adjoint (KWHx644.T_d d hs)).domain,
      ((v : Carrier muX) : X3 → CValue) =ᵐ[muX]
        (fun x => (theta x : ℂ) • f x) ∧
      Integrable main muX ∧ Integrable error muX ∧
      (∫ x, main x ∂muX) + (∫ x, error x ∂muX) =
        ⟪(LinearPMap.adjoint (KWHx644.T_d d hs) v : Carrier muX),
          (v : Carrier muX)⟫_ℂ -
        ⟪(v : Carrier muX),
          (LinearPMap.adjoint (KWHx644.T_d d hs) v : Carrier muX)⟫_ℂ := by
  intro f a main error
  obtain ⟨C, hC⟩ := hbounded
  obtain ⟨v, hv, hAv⟩ :=
    KWCommDomain371.comm_domain d hs theta htheta ⟨C, hC⟩ u
  have hi1 := L2.integrable_inner (𝕜 := ℂ)
    (LinearPMap.adjoint (KWHx644.T_d d hs) v : Carrier muX) (v : Carrier muX)
  have hi2 := L2.integrable_inner (𝕜 := ℂ)
    (v : Carrier muX) (LinearPMap.adjoint (KWHx644.T_d d hs) v : Carrier muX)
  have hpt : ∀ᵐ x ∂muX, main x + error x =
      ⟪((LinearPMap.adjoint (KWHx644.T_d d hs) v : Carrier muX) :
        X3 → CValue) x, ((v : Carrier muX) : X3 → CValue) x⟫_ℂ -
      ⟪((v : Carrier muX) : X3 → CValue) x,
        ((LinearPMap.adjoint (KWHx644.T_d d hs) v : Carrier muX) :
          X3 → CValue) x⟫_ℂ := by
    filter_upwards [hv, hAv] with x h1 h2
    rw [h1, h2]
    exact pointwise_diagonal_expansion (theta x)
      (fun j => fderiv ℝ theta x (Pi.single j 1)) (f x) (a x)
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
  refine ⟨v, hv, hmain, herror, ?_⟩
  rw [← integral_add hmain herror, integral_congr_ae hpt, integral_sub hi1 hi2,
    L2.inner_def, L2.inner_def]

end Input2AmbientCutoffDiagonal200
