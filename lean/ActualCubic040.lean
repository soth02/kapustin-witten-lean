/-
Packet 040, parent second order: the frozen annihilating cubic
`KWCubic038A.CubicTarget` for the LITERAL accepted operator `KWSingular035.M`.

Two steps, both derived from `BlockRelations040` (hence from the accepted
`KWClifford039.m2Structure`), with no new hypothesis:

* `quadRemainder040`  (D1) :  M⁴ - (1+4s) M² + 4s²  =  -2s(1-s) (1 - Θ)
* `thetaFixed040`     (D2) :  M² (1 - Θ) = (1 - Θ)      (Θ = P₀ + N₁N₂ ad(e₀))
* `actualCubic040`    (T)  :  KWCubic038A.CubicTarget

The cubic is D1 composed with D2: applying `M²` to D1 and subtracting D1 gives exactly the
frozen left-hand side, and `M²` fixes the vector `-2s(1-s) (z - Θ z)` by D2.

All three were verified as exact identities over `Z[n₀,n₁]` on the literal 24x24 representation
(`computation/cubic_chain_040.py`, residual 0) before being stated.
-/
import BlockRelations040

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace KWBlock040

open MeasureTheory Measure Set Finset Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWStaticKWAlgebra KWAngularCarrier KWValueCarrier KWAngularClosedGraph
open KWAngularJointAdmission KWRegularityImports KWAngularShellLift KWAngularCoreShell
open KWAngularNullLimit KWRotationShell KWAngularOperator KWAngularFinite KWPotentialSymmetry
open KWShellAngularPairing KWReverseCore KWScalarIBP KWScalarIBP032 KWScalarIBP032B
open KWAngularLift033 KWAngularLift033B KWPrincipal034 KWSingular035 KWSingular035B
open KWSingular035I KWSingular036P KWSingular036B KWSingular037 KWClifford039
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

/-! ## 0. Linearity helpers -/

theorem M_sub (n : E3) (x y : ValueVec) : M n (x - y) = M n x - M n y := by
  rw [show x - y = x + (-1 : ℝ) • y from by module, KWSingular037.M_add,
    KWSingular037.M_smul]
  module

theorem proj_add (a b : ValueVec) : lieProj0 (a + b) = lieProj0 a + lieProj0 b := by
  ext s; obtain ⟨p, q, k⟩ := s
  simp only [lieProj0_apply, PiLp.add_apply]; split <;> simp

theorem proj_sub (a b : ValueVec) : lieProj0 (a - b) = lieProj0 a - lieProj0 b := by
  ext s; obtain ⟨p, q, k⟩ := s
  simp only [lieProj0_apply, PiLp.sub_apply]; split <;> simp

theorem proj_smul (c : ℝ) (a : ValueVec) : lieProj0 (c • a) = c • lieProj0 a := by
  ext s; obtain ⟨p, q, k⟩ := s
  simp only [lieProj0_apply, PiLp.smul_apply, smul_eq_mul]; split <;> simp

theorem Wop_add (n : E3) (a b : ValueVec) : Wop n (a + b) = Wop n a + Wop n b := by
  simp only [Wop, Vop_add, Uop_add, Zop_add, smul_add]; abel

theorem Wop_sub (n : E3) (a b : ValueVec) : Wop n (a - b) = Wop n a - Wop n b := by
  simp only [Wop, Vop_sub, Uop_sub, Zop_sub, smul_sub]; abel

theorem Wop_smul (n : E3) (c : ℝ) (a : ValueVec) : Wop n (c • a) = c • Wop n a := by
  simp only [Wop, Vop_smul, Uop_smul, Zop_smul, smul_sub, smul_add, smul_smul, mul_comm]

/-! ## 1. D1 : the quadratic with its exact remainder -/

/-- **D1.**  `M⁴ - (1+4s) M² + 4s² = -2s(1-s) (1 - Θ)` on the literal accepted `M`. -/
theorem quadRemainder040 (n : E3) (x : ValueVec) :
    M n (M n (M n (M n x))) - (1 + 4 * KWCubic038A.sPar n) • M n (M n x)
      + (4 * KWCubic038A.sPar n ^ 2) • x
    = (-(2 * KWCubic038A.sPar n * (1 - KWCubic038A.sPar n))) • (x - Th x) := by
  have hsp : KWCubic038A.sPar n = n 0 ^ 2 + n 1 ^ 2 := rfl
  have h1 := M2_eq n x
  have h2 := M2_eq n (M n (M n x))
  rw [h2, h1]
  rw [proj_add, proj_sub, proj_smul, proj_smul, proj_proj,
    Wop_add, Wop_sub, Wop_smul, Wop_smul]
  rw [eq_sub_of_add_eq (proj_Wop_add n x), Wop_Wop n x]
  rw [show Zop x = Th x - lieProj0 x from by simp only [Th]; abel]
  rw [hsp]
  module

/-! ## 2. D2 : `M²` fixes the range of `1 - Θ` -/

theorem proj_Th (x : ValueVec) : lieProj0 (Th x) = lieProj0 x := by
  simp only [Th, proj_add, proj_proj, proj_Zop, add_zero]

/-- **D2.**  `M² (x - Θ x) = x - Θ x`. -/
theorem thetaFixed040 (n : E3) (x : ValueVec) : M n (M n (x - Th x)) = x - Th x := by
  rw [M2_eq n (x - Th x), proj_sub, proj_Th, Wop_sub, Wop_Th n x]
  module

/-! ## 3. The frozen cubic -/

/-- **`KWCubic038A.CubicTarget` holds for the literal accepted `KWSingular035.M`.** -/
theorem actualCubic040 : KWCubic038A.CubicTarget := by
  intro n z
  have hq := quadRemainder040 n z
  have hfix : M n (M n ((-(2 * KWCubic038A.sPar n * (1 - KWCubic038A.sPar n))) • (z - Th z)))
      = (-(2 * KWCubic038A.sPar n * (1 - KWCubic038A.sPar n))) • (z - Th z) := by
    rw [KWSingular037.M_smul, KWSingular037.M_smul, thetaFixed040 n z]
  rw [← hq] at hfix
  simp only [M_sub, KWSingular037.M_add, KWSingular037.M_smul] at hfix
  have hz := sub_eq_zero_of_eq hfix
  simp only [KWCubic038A.M2]
  rw [← hz]
  module

end KWBlock040

#print axioms KWBlock040.quadRemainder040
#print axioms KWBlock040.thetaFixed040
#print axioms KWBlock040.actualCubic040
