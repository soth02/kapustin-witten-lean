import FibreRotationGroup1445
import Mathlib.Analysis.Normed.Module.FiniteDimension

set_option autoImplicit false

open KWSzaHtail258 Input2PolarTensorCore946 KWStaticKWAlgebra Input2ChargeOnePotentialClifford269

namespace Input2CircleFields445

theorem fibre_rotation_clm_continuous
    (Dt : ℝ → Vec → Vec)
    (hDt : ∀ (t : ℝ) (v : Vec), Dt t v = ![v 0,
      (Real.cos t ^ 2 - Real.sin t ^ 2) * v 1 - (2 * Real.sin t * Real.cos t) * v 2,
      (2 * Real.sin t * Real.cos t) * v 1 + (Real.cos t ^ 2 - Real.sin t ^ 2) * v 2])
    (Gt : ℝ → (Fin 8 → Vec) → (Fin 8 → Vec))
    (hGt : ∀ (t : ℝ) (w : Fin 8 → Vec), Gt t w = ![Dt t (w 0),
      Dt t (Real.cos t • w 1 - Real.sin t • w 2), Dt t (Real.sin t • w 1 + Real.cos t • w 2),
      Dt t (w 3), Dt t (w 4),
      Dt t (Real.cos t • w 5 - Real.sin t • w 6), Dt t (Real.sin t • w 5 + Real.cos t • w 6),
      Dt t (w 7)])
    (W : ℝ → CValue →L[ℂ] CValue)
    (hW : ∀ (t : ℝ) (z : CValue), W t z = KWPairPrincipal314.complexify
      (Gt t (KWPairPrincipal314.reSlots z)) (Gt t (KWPairPrincipal314.imSlots z))) :
    Continuous W := by
  apply continuous_clm_apply.mpr
  intro z
  have hc (w : Fin 8 → Vec) (r : Fin 8) (k : Fin 3) :
      Continuous (fun t : ℝ => Gt t w r k) := by
    simp_rw [hGt]
    fin_cases r <;> fin_cases k <;>
      simp [hDt, Matrix.cons_val_zero', Matrix.cons_val_succ',
        Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul] <;>
      fun_prop
  have hp : Continuous (fun t : ℝ => (fun rk : Fin 8 × Fin 3 =>
      ((Gt t (KWPairPrincipal314.reSlots z) rk.1 rk.2 : ℝ) : ℂ) +
      Complex.I * ((Gt t (KWPairPrincipal314.imSlots z) rk.1 rk.2 : ℝ) : ℂ))) := by
    apply continuous_pi
    intro rk
    exact (Complex.continuous_ofReal.comp (hc _ _ _)).add
      (continuous_const.mul (Complex.continuous_ofReal.comp (hc _ _ _)))
  have hh := (PiLp.continuous_equiv_symm (2 : ENNReal)
    (fun _ : Fin 8 × Fin 3 => ℂ)).comp hp
  convert hh using 1
  funext t
  exact hW t z

end Input2CircleFields445
