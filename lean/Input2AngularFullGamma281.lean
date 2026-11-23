import Input2AngularRadialPullback279
import Input2AngularPrincipalProduct273
import Input2AngularGammaSmoothSupport275
import Input2ChargeOnePotentialClifford269
set_option autoImplicit false
open KWSzaHtail258 Input2PolarTensorCore946
open scoped ContDiff BigOperators
namespace Input2AngularFullGamma281

theorem angular_full_gamma_anticomm
    (f : Euc3 → CValue)
    (hf : ContDiff ℝ ∞ f)
    (omega : Sphere3)
    (hb : 0 < (omega : Euc3) (2 : Fin 3)) :
    let n : Euc3 := (omega : Euc3)
    let g : Euc3 → CValue := fun q =>
      Input2ActualRadialClifford268.radialGamma (fun j => q j) (f q)
    let Gamma : CValue → CValue :=
      Input2ActualRadialClifford268.radialGamma (fun j => n j)
    let Vmodel : CValue → CValue :=
      Input2ChargeOnePotentialClifford269.complexPot (fun j => n j)
        ((n 2)⁻¹ + n 2) ((n 2)⁻¹) (n 0) (n 1)
    let Wmodel : CValue → CValue := fun v => -(Gamma (Vmodel v)) - v
    let L : (Euc3 → CValue) → CValue := fun h =>
      ∑ j : Fin 3,
        Input2ActualAngularPrincipal268.tangentialC n j
          (fderiv ℝ h n
            ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm
              (Pi.single j 1)))
    (L g + Wmodel (g n)) + Gamma (L f + Wmodel (f n)) = 0 := by
  intro n g Gamma Vmodel Wmodel L
  -- genuine differentiability of `f` and of the actual polynomial extension `g` (accepted978)
  have hfd : DifferentiableAt ℝ f n := (hf.differentiable (by simp)) n
  have hg : ContDiff ℝ ∞ g := Input2AngularGammaSmoothSupport275.contDiff_ambient_gamma f hf
  have hgd : DifferentiableAt ℝ g n := (hg.differentiable (by simp)) n
  -- accepted279 at `c = 0`, `R = 1`, for `f` and for `g`
  have h279f := Input2AngularRadialPullback279.angular_principal_radial_pullback 0 1 one_pos
    omega f hfd
  have h279g := Input2AngularRadialPullback279.angular_principal_radial_pullback 0 1 one_pos
    omega g hgd
  obtain ⟨hF, hLF⟩ := h279f
  obtain ⟨-, hLG⟩ := h279g
  have hLF' : (∑ j : Fin 3,
        Input2ActualAngularPrincipal268.tangentialC n j
          (fderiv ℝ (fun y => f (direction 0 y)) (polarMap 0 (1, omega)) (Pi.single j 1))) =
      (((1 : ℝ)⁻¹ : ℝ) : ℂ) • L f := hLF
  have hLG' : (∑ j : Fin 3,
        Input2ActualAngularPrincipal268.tangentialC n j
          (fderiv ℝ (fun y => g (direction 0 y)) (polarMap 0 (1, omega)) (Pi.single j 1))) =
      (((1 : ℝ)⁻¹ : ℝ) : ℂ) • L g := hLG
  -- accepted273 applied to `F = f ∘ direction 0` at the same polar point
  have hP : (∑ j : Fin 3,
        Input2ActualAngularPrincipal268.tangentialC n j
          (fderiv ℝ (fun y => g (direction 0 y)) (polarMap 0 (1, omega)) (Pi.single j 1))) +
      Input2ActualRadialClifford268.radialGamma
        (fun k => direction 0 (polarMap 0 (1, omega)) k)
        (∑ j : Fin 3,
          Input2ActualAngularPrincipal268.tangentialC n j
            (fderiv ℝ (fun y => f (direction 0 y)) (polarMap 0 (1, omega)) (Pi.single j 1))) =
      ((2 : ℂ) * (((1 : ℝ)⁻¹ : ℝ) : ℂ)) •
        Input2ActualRadialClifford268.radialGamma
          (fun k => direction 0 (polarMap 0 (1, omega)) k)
          (f (direction 0 (polarMap 0 (1, omega)))) :=
    Input2AngularPrincipalProduct273.angular_principal_gamma_product 0 1 one_pos omega
      (fun y => f (direction 0 y)) hF
  have hGam : ∀ v : CValue,
      Input2ActualRadialClifford268.radialGamma
        (fun k => direction 0 (polarMap 0 (1, omega)) k) v = Gamma v :=
    fun v => Input2AngularPrincipalProduct273.radialGamma_direction_polar 0 1 one_pos omega v
  have hdir : direction 0 (polarMap 0 (1, omega)) = n :=
    Input2PolarTensorDerivative957.direction_polarMap 0 1 one_pos omega
  -- the principal defect `+2 Gamma (f n)`
  have hprin : L g + Gamma (L f) = (2 : ℂ) • Gamma (f n) := by
    have h := hP
    rw [hLF', hLG', hGam, hGam, hdir] at h
    simpa only [inv_one, Complex.ofReal_one, one_smul, mul_one] using h
  -- the potential defect `-2 Gamma (f n)` (accepted972, second clause)
  have hpot : Wmodel (Gamma (f n)) + Gamma (Wmodel (f n)) = (-2 : ℂ) • Gamma (f n) :=
    (Input2ChargeOnePotentialClifford269.model_potential_clifford omega hb).2 (f n)
  have hgn : g n = Gamma (f n) := rfl
  have hadd : Gamma (L f + Wmodel (f n)) = Gamma (L f) + Gamma (Wmodel (f n)) :=
    Input2ActualAngularPrincipal268.radialGamma_add (fun j => n j) (L f) (Wmodel (f n))
  rw [hgn, hadd]
  calc L g + Wmodel (Gamma (f n)) + (Gamma (L f) + Gamma (Wmodel (f n)))
      = (L g + Gamma (L f)) + (Wmodel (Gamma (f n)) + Gamma (Wmodel (f n))) := by abel
    _ = (2 : ℂ) • Gamma (f n) + (-2 : ℂ) • Gamma (f n) := by rw [hprin, hpot]
    _ = 0 := by rw [← add_smul]; norm_num

end Input2AngularFullGamma281
