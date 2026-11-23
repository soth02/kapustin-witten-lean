import ZerothSquare858
set_option autoImplicit false
noncomputable section
open KWStaticKWAlgebra
namespace KerRealTypeIZeroth858

set_option maxHeartbeats 800000 in
theorem firstOrder_a0 (h p q : ℝ) (g : Vec) (v : RV) (j : Fin 3) :
    principal j (pot (staticA g) (staticPhi h p q g) v) 0 +
      pot (staticA g) (staticPhi h p q g) (principal j v) 0 =
        (-2 : ℝ) • bracket (staticA g j.succ) (v 0) := by
  fin_cases j <;> ext k <;> fin_cases k <;>
    simp [principal_zero,principal_one,principal_two,pot_special,
      staticA,staticPhi,bracket,Fin.coe_ofNat_eq_mod] <;> ring

set_option maxHeartbeats 800000 in
theorem firstOrder_b3 (h p q : ℝ) (g : Vec) (v : RV) (j : Fin 3) :
    principal j (pot (staticA g) (staticPhi h p q g) v) 7 +
      pot (staticA g) (staticPhi h p q g) (principal j v) 7 =
        (-2 : ℝ) • bracket (staticA g j.succ) (v 7) := by
  fin_cases j <;> ext k <;> fin_cases k <;>
    simp [principal_zero,principal_one,principal_two,pot_special,
      staticA,staticPhi,bracket,Fin.coe_ofNat_eq_mod] <;> ring

end KerRealTypeIZeroth858
