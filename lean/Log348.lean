import Higgs340

/-!
# Job 348 (first test): the `HasDerivAt` chain for `log (y |P|)` and the gradient of the concrete `h0`

`h0 := U - log (y |P|)` is defined concretely on spacetime points (`y = q 3`, `|P| = sqrt (Pr^2 + Pi^2)`).
Its coordinate derivative (`KWStaticKWReconstruction.gradient`, i.e. `coordDeriv` along `j.succ`) is expanded
through `deriv.log`, `deriv_mul` and `hasDerivAt_update`: `∂ⱼ h0 = ∂ⱼ U - δ_{j,2}/y - ∂ⱼ log|P|`.
No `maxHeartbeats` option.
-/

set_option autoImplicit false

noncomputable section

namespace KWHEntAtoms348

open KWA3StaticSlices

/-- `|P|` at a spacetime point. -/
def Pabs (d : KWTargetApproximation.Data) (q : KWStaticKWDerivatives.Point) : ℝ :=
  Real.sqrt (KWTargetApproximation.Pr d q ^ 2 + KWTargetApproximation.Pi d q ^ 2)

/-- The concrete 081 remainder `h0 = U - log (y |P|)` on spacetime points (`y = q 3`). -/
def h0F (d : KWTargetApproximation.Data) (q : KWStaticKWDerivatives.Point) : ℝ :=
  KWTargetApproximation.U d q - Real.log (q 3 * Pabs d q)

/-- `log |P|`. -/
def logP (d : KWTargetApproximation.Data) (q : KWStaticKWDerivatives.Point) : ℝ := Real.log (Pabs d q)

/-- `h0` on the time-zero slice. -/
def h0 (d : KWTargetApproximation.Data) (z : SpatialPoint) : ℝ := h0F d (insertTime 0 z)

/-- `lP := ∇ log |P|` on the time-zero slice (same gradient operator as the closed forms). -/
def lP (d : KWTargetApproximation.Data) (z : SpatialPoint) (j : Fin 3) : ℝ :=
  KWStaticKWReconstruction.gradient (logP d) j (insertTime 0 z)

/-- `∇ h0` on the time-zero slice. -/
def gH0 (d : KWTargetApproximation.Data) (z : SpatialPoint) (j : Fin 3) : ℝ :=
  KWStaticKWReconstruction.gradient (h0F d) j (insertTime 0 z)

/-- Slice derivative of the `y` coordinate. -/
theorem ycoord (p : KWStaticKWDerivatives.Point) (a : Fin 4) :
    HasDerivAt (fun t => Function.update p a t 3) ((Pi.single a (1 : ℝ) : Fin 4 → ℝ) 3) (p a) :=
  hasDerivAt_pi.1 (hasDerivAt_update p a (p a)) 3

/-- **First test**: the `HasDerivAt`/`deriv` chain for `log (y |P|)` along a coordinate axis, at a point with
`y > 0`, `P ≠ 0`, and differentiable slices of `U`, `Pr`, `Pi`. -/
theorem coordDeriv_h0F (d : KWTargetApproximation.Data) (p : KWStaticKWDerivatives.Point) (a : Fin 4)
    (hy : 0 < p 3) (hP : 0 < Pabs d p)
    (hU : DifferentiableAt ℝ (KWStaticKWDerivatives.slice (KWTargetApproximation.U d) p a) (p a))
    (hr : DifferentiableAt ℝ (KWStaticKWDerivatives.slice (KWTargetApproximation.Pr d) p a) (p a))
    (hi : DifferentiableAt ℝ (KWStaticKWDerivatives.slice (KWTargetApproximation.Pi d) p a) (p a)) :
    KWStaticKWDerivatives.coordDeriv (h0F d) p a =
      KWStaticKWDerivatives.coordDeriv (KWTargetApproximation.U d) p a - (Pi.single a (1 : ℝ) : Fin 4 → ℝ) 3 / p 3
        - KWStaticKWDerivatives.coordDeriv (logP d) p a := by
  have hup : Function.update p a (p a) = p := Function.update_eq_self a p
  have hsq : 0 < KWTargetApproximation.Pr d p ^ 2 + KWTargetApproximation.Pi d p ^ 2 :=
    Real.sqrt_pos.1 hP
  have hne : KWTargetApproximation.Pr d (Function.update p a (p a)) ^ 2
      + KWTargetApproximation.Pi d (Function.update p a (p a)) ^ 2 ≠ 0 := by
    rw [hup]; exact hsq.ne'
  have dA : DifferentiableAt ℝ (fun t => Pabs d (Function.update p a t)) (p a) :=
    ((hr.pow 2).add (hi.pow 2)).sqrt hne
  have dY : DifferentiableAt ℝ (fun t => Function.update p a t 3) (p a) := (ycoord p a).differentiableAt
  have hA0 : Pabs d (Function.update p a (p a)) ≠ 0 := by rw [hup]; exact hP.ne'
  have hYP : Function.update p a (p a) 3 * Pabs d (Function.update p a (p a)) ≠ 0 := by
    rw [hup]; exact (mul_pos hy hP).ne'
  have dL1 : DifferentiableAt ℝ (fun t => Real.log (Function.update p a t 3 * Pabs d (Function.update p a t)))
      (p a) := (dY.mul dA).log hYP
  have e1 : KWStaticKWDerivatives.coordDeriv (h0F d) p a =
      deriv (fun t => KWStaticKWDerivatives.slice (KWTargetApproximation.U d) p a t
        - Real.log (Function.update p a t 3 * Pabs d (Function.update p a t))) (p a) := rfl
  have e2 : KWStaticKWDerivatives.coordDeriv (logP d) p a =
      deriv (fun t => Real.log (Pabs d (Function.update p a t))) (p a) := rfl
  have e3 : KWStaticKWDerivatives.coordDeriv (KWTargetApproximation.U d) p a =
      deriv (KWStaticKWDerivatives.slice (KWTargetApproximation.U d) p a) (p a) := rfl
  rw [e1, e2, e3, deriv_sub hU dL1, deriv.log (dY.mul dA) hYP, deriv.log dA hA0,
    deriv_mul dY dA, (ycoord p a).deriv]
  simp only [hup]
  have hy0 : p 3 ≠ 0 := hy.ne'
  have hP0 : Pabs d p ≠ 0 := hP.ne'
  field_simp
  ring

/-- The slice gradient of `h0`: `∇ⱼ h0 = ∇ⱼ U - δ_{j,2}/y - ∇ⱼ log|P|` (with `y = z 2`). -/
theorem gH0_eq (d : KWTargetApproximation.Data) (z : SpatialPoint) (j : Fin 3) (hy : 0 < z 2)
    (hP : 0 < Pabs d (insertTime 0 z))
    (hU : DifferentiableAt ℝ (KWStaticKWDerivatives.slice (KWTargetApproximation.U d) (insertTime 0 z) j.succ)
      (insertTime 0 z j.succ))
    (hr : DifferentiableAt ℝ (KWStaticKWDerivatives.slice (KWTargetApproximation.Pr d) (insertTime 0 z) j.succ)
      (insertTime 0 z j.succ))
    (hi : DifferentiableAt ℝ (KWStaticKWDerivatives.slice (KWTargetApproximation.Pi d) (insertTime 0 z) j.succ)
      (insertTime 0 z j.succ)) :
    gH0 d z j = KWHEntAtoms340.gU d z j - (Pi.single j.succ (1 : ℝ) : Fin 4 → ℝ) 3 / z 2 - lP d z j :=
  coordDeriv_h0F d (insertTime 0 z) j.succ hy hP hU hr hi

end KWHEntAtoms348
