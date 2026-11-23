import Input2ChargeOnePotentialClifford269

set_option autoImplicit false

open KWSzaHtail258 Input2PolarTensorCore946 KWStaticKWAlgebra Input2ChargeOnePotentialClifford269

namespace Annihilator1432Aux

set_option maxHeartbeats 800000 in
/-- Real slot form: the literal real generator `Ag` satisfies
`Ag^7 + 14 Ag^5 + 49 Ag^3 + 36 Ag = 0` on every real slot array. -/
theorem real_generator_annihilator
    (D' : Vec → Vec) (hD' : ∀ v : Vec, D' v = ![0, -2 * v 2, 2 * v 1])
    (Ag : (Fin 8 → Vec) → (Fin 8 → Vec))
    (hAg : ∀ w : Fin 8 → Vec, Ag w = ![D' (w 0), D' (w 1) - w 2, D' (w 2) + w 1,
      D' (w 3), D' (w 4), D' (w 5) - w 6, D' (w 6) + w 5, D' (w 7)])
    (w : Fin 8 → Vec) :
    Ag (Ag (Ag (Ag (Ag (Ag (Ag w)))))) + (14 : ℝ) • Ag (Ag (Ag (Ag (Ag w)))) +
      (49 : ℝ) • Ag (Ag (Ag w)) + (36 : ℝ) • Ag w = 0 := by
  funext r k
  fin_cases r <;> fin_cases k <;>
    simp [hAg, hD'] <;> ring

end Annihilator1432Aux

namespace Input2CValueGenerator407

theorem cvalue_generator_annihilator
    (D' : Vec → Vec) (hD' : ∀ v : Vec, D' v = ![0, -2 * v 2, 2 * v 1])
    (Ag : (Fin 8 → Vec) → (Fin 8 → Vec))
    (hAg : ∀ w : Fin 8 → Vec, Ag w = ![D' (w 0), D' (w 1) - w 2, D' (w 2) + w 1,
      D' (w 3), D' (w 4), D' (w 5) - w 6, D' (w 6) + w 5, D' (w 7)])
    (gc : CValue → CValue)
    (hgc : ∀ z : CValue, gc z = KWPairPrincipal314.complexify
      (Ag (KWPairPrincipal314.reSlots z)) (Ag (KWPairPrincipal314.imSlots z)))
    (z : CValue) :
    gc (gc (gc (gc (gc (gc (gc z)))))) + (14 : ℂ) • gc (gc (gc (gc (gc z)))) +
      (49 : ℂ) • gc (gc (gc z)) + (36 : ℂ) • gc z = 0 := by
  have hre : ∀ y : CValue,
      KWPairPrincipal314.reSlots (gc y) = Ag (KWPairPrincipal314.reSlots y) := fun y => by
    rw [hgc, KWPairPrincipal314.reSlots_complexify]
  have him : ∀ y : CValue,
      KWPairPrincipal314.imSlots (gc y) = Ag (KWPairPrincipal314.imSlots y) := fun y => by
    rw [hgc, KWPairPrincipal314.imSlots_complexify]
  have hR := Annihilator1432Aux.real_generator_annihilator D' hD' Ag hAg
    (KWPairPrincipal314.reSlots z)
  have hI := Annihilator1432Aux.real_generator_annihilator D' hD' Ag hAg
    (KWPairPrincipal314.imSlots z)
  simp only [← hre] at hR
  simp only [← him] at hI
  apply PiLp.ext
  rintro ⟨r, k⟩
  have hR' := congrFun (congrFun hR r) k
  have hI' := congrFun (congrFun hI r) k
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    KWPairPrincipal314.reSlots] at hR'
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    KWPairPrincipal314.imSlots] at hI'
  apply Complex.ext
  · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
      Complex.add_re, Complex.mul_re, Complex.zero_re]
    norm_num
    linarith
  · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
      Complex.add_im, Complex.mul_im, Complex.zero_im]
    norm_num
    linarith

end Input2CValueGenerator407
