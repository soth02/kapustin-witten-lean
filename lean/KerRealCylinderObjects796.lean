import KerRealJoinObjects796
import ISpecSourceBind735
import KerRealIBochnerBind729

set_option autoImplicit false
noncomputable section
namespace KWCylinderObjects796
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceMeasure
open KWE3JetCarrier121 MeasureTheory Filter Set
open KWKerRealDomain722 KWKerRealSourceBindCore717
open scoped ContDiff ENNReal Topology

noncomputable def inputSlot (i : Fin 8) : Fin 2 × Fin 4 :=
  ![(0,1),(0,2),(0,0),(0,3),(1,1),(1,2),(1,0),(1,3)] i
noncomputable def lieIndex (k : Fin 3) : Fin 3 := ![1,2,0] k
/- J(T)=-sigma3/2, J(X)=-sigma1/2, J(Y)=-sigma2/2; then input permutation P. -/
noncomputable def toSource (x : FieldValue) : V :=
  (WithLp.equiv 2 _).symm (fun ik =>
    -(1/2 : ℝ)*x ((inputSlot ik.1).1, ((inputSlot ik.1).2, lieIndex ik.2)))
noncomputable def cylinder (X : E3) (z : ℝ) (p : Sphere) : V :=
  Real.exp (z/2) • KWKerRealRadialBind718.frame 1 p.val
    (toSource (realize X (fun i => Real.exp z*p.val i)))
/- Standard vector-valued distributional derivative on the OPEN exterior interval.
This definition does not assert decay, spectral exclusion, or a kernel equation. -/
noncomputable def weakDerivative (z0 : ℝ) (f : ℝ → HS) (fd : ℝ → LS) : Prop :=
  ∀ φ : ℝ → ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) φ → HasCompactSupport φ →
    tsupport φ ⊆ Ioi z0 →
    (∫ z, deriv φ z • iS (f z)) = -(∫ z, φ z • fd z)
theorem weakDerivative_zero (z0 : ℝ) :
    weakDerivative z0 (fun _ => 0) (fun _ => 0) := by
  intro φ _ _ _
  simp
end KWCylinderObjects796
