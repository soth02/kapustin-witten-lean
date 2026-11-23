import Input2LiteralAlpha400
set_option autoImplicit false
open KWSzaHtail258 Input2PolarTensorCore946
open KWStaticKWAlgebra KWA3TransverseSymmetry KWPairPrincipal314
open Input2ChargeOnePotentialClifford269 Input2ActualRadialClifford268
namespace Input2EquatorAlphaQuartic468
noncomputable def realAlpha (w : Fin 8 → Vec) :=
  realRows 2 (reconstructedPotential ![0, 0, 1] 1 1 0 w)
noncomputable def formula (z : CValue) :=
  radialGamma (![0, 0, 1] : Fin 3 → ℝ) (complexPot ![0, 0, 0] 1 1 1 0 z)
theorem formula_slots (z : CValue) : formula z =
    complexify (realAlpha (reSlots z)) (realAlpha (imSlots z)) := by
  rw [formula, radialGamma_complexify, complexPot, reSlots_complexify, imSlots_complexify]
  have hg (w : Fin 8 → Vec) : realGamma ![0, 0, 1] w = realRows 2 w := by
    funext r k
    simp [realGamma, Fin.sum_univ_three]
  simp only [hg]
  rfl
theorem formula_re (z : CValue) : reSlots (formula z) = realAlpha (reSlots z) := by
  rw [formula_slots, reSlots_complexify]
theorem formula_im (z : CValue) : imSlots (formula z) = realAlpha (imSlots z) := by
  rw [formula_slots, imSlots_complexify]
theorem equator_alpha_quartic (α0 : CValue →L[ℝ] CValue)
    (hα0 : ∀ z : CValue, α0 z =
      Input2ActualRadialClifford268.radialGamma (![0, 0, 1] : Fin 3 → ℝ)
        (Input2ChargeOnePotentialClifford269.complexPot (![0, 0, 0] : Fin 3 → ℝ) 1 1 1 0 z)) :
    ∀ z : CValue, α0 (α0 (α0 (α0 z))) - (5 : ℝ) • α0 (α0 z) + (4 : ℝ) • z = 0 := by
  intro z
  have hr := Input2LiteralAlpha400.literal_alpha_quartic realAlpha (fun _ => rfl) (reSlots z)
  have hi := Input2LiteralAlpha400.literal_alpha_quartic realAlpha (fun _ => rfl) (imSlots z)
  have he (v : CValue) : α0 v = formula v := hα0 v
  apply PiLp.ext
  intro rk
  apply Complex.ext
  · have h := congrFun (congrFun hr rk.1) rk.2
    simp only [he, PiLp.sub_apply, PiLp.add_apply,
      PiLp.smul_apply, PiLp.zero_apply, Complex.sub_re, Complex.add_re,
      Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.zero_re, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    change reSlots (formula (formula (formula (formula z)))) rk.1 rk.2 -
      5 * reSlots (formula (formula z)) rk.1 rk.2 + 4 * reSlots z rk.1 rk.2 = 0
    simp only [formula_re]
    simpa using h
  · have h := congrFun (congrFun hi rk.1) rk.2
    simp only [he, PiLp.sub_apply, PiLp.add_apply,
      PiLp.smul_apply, PiLp.zero_apply, Complex.sub_im, Complex.add_im,
      Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, Complex.zero_im, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    change imSlots (formula (formula (formula (formula z)))) rk.1 rk.2 -
      5 * imSlots (formula (formula z)) rk.1 rk.2 + 4 * imSlots z rk.1 rk.2 = 0
    simp only [formula_im]
    simpa using h
end Input2EquatorAlphaQuartic468
