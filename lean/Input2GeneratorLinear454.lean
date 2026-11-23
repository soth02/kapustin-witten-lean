import Input2CValueGenerator407
import Input2AngularFullActionLinearity336

set_option autoImplicit false
set_option relaxedAutoImplicit false

open KWSzaHtail258 Input2PolarTensorCore946 KWStaticKWAlgebra

namespace Input2GeneratorLinear454

theorem d_mix (D' : Vec → Vec)
    (hD' : ∀ v : Vec, D' v = ![0, -2 * v 2, 2 * v 1])
    (a b : ℝ) (u v : Vec) : D' (a • u + b • v) = a • D' u + b • D' v := by
  rw [hD', hD' u, hD' v]
  funext k
  fin_cases k <;> simp <;> ring

set_option maxHeartbeats 800000 in
theorem real_mix
    (D' : Vec → Vec) (hD' : ∀ v : Vec, D' v = ![0, -2 * v 2, 2 * v 1])
    (Ag : (Fin 8 → Vec) → (Fin 8 → Vec))
    (hAg : ∀ w : Fin 8 → Vec, Ag w = ![D' (w 0), D' (w 1) - w 2, D' (w 2) + w 1,
      D' (w 3), D' (w 4), D' (w 5) - w 6, D' (w 6) + w 5, D' (w 7)])
    (a b : ℝ) (u v : Fin 8 → Vec) :
    Ag (a • u + b • v) = a • Ag u + b • Ag v := by
  rw [hAg, hAg u, hAg v]
  funext r k
  fin_cases r <;> fin_cases k <;>
    simp [d_mix D' hD', Matrix.vecHead, Matrix.vecTail,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] <;> ring

theorem generator_add
    (D' : Vec → Vec) (hD' : ∀ v : Vec, D' v = ![0, -2 * v 2, 2 * v 1])
    (Ag : (Fin 8 → Vec) → (Fin 8 → Vec))
    (hAg : ∀ w : Fin 8 → Vec, Ag w = ![D' (w 0), D' (w 1) - w 2, D' (w 2) + w 1,
      D' (w 3), D' (w 4), D' (w 5) - w 6, D' (w 6) + w 5, D' (w 7)])
    (gc : CValue → CValue)
    (hgc : ∀ z : CValue, gc z = KWPairPrincipal314.complexify
      (Ag (KWPairPrincipal314.reSlots z)) (Ag (KWPairPrincipal314.imSlots z)))
    (z w : CValue) :
    gc (z + w) = gc z + gc w  := by
  have ha (u v : Fin 8 → Vec) : Ag (u + v) = Ag u + Ag v := by
    simpa only [one_smul] using real_mix D' hD' Ag hAg 1 1 u v
  rw [hgc, hgc z, hgc w,
    Input2AngularFullActionLinearity336.reSlots_add,
    Input2AngularFullActionLinearity336.imSlots_add, ha, ha,
    Input2ChargeOnePotentialClifford269.model_complexify_add]

theorem generator_smul
    (D' : Vec → Vec) (hD' : ∀ v : Vec, D' v = ![0, -2 * v 2, 2 * v 1])
    (Ag : (Fin 8 → Vec) → (Fin 8 → Vec))
    (hAg : ∀ w : Fin 8 → Vec, Ag w = ![D' (w 0), D' (w 1) - w 2, D' (w 2) + w 1,
      D' (w 3), D' (w 4), D' (w 5) - w 6, D' (w 6) + w 5, D' (w 7)])
    (gc : CValue → CValue)
    (hgc : ∀ z : CValue, gc z = KWPairPrincipal314.complexify
      (Ag (KWPairPrincipal314.reSlots z)) (Ag (KWPairPrincipal314.imSlots z)))
    (c : ℂ) (z : CValue) :
    gc (c • z) = c • gc z  := by
  rw [hgc, hgc z, Input2AngularFullActionLinearity336.reSlots_smul,
    Input2AngularFullActionLinearity336.imSlots_smul,
    real_mix D' hD' Ag hAg, real_mix D' hD' Ag hAg,
    Input2AngularFullActionLinearity336.complexify_smul]

end Input2GeneratorLinear454
