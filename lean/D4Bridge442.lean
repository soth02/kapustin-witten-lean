import ZeroNChi427

/-!
# Job 442 card (b): the D4 laplacian bridge for fields lifted by the spatial coordinates

`KWHGradGT313.lap` (on `Fin 4`, sum over spatial axes of `coordDeriv ∘ coordDeriv`) agrees with
`KWCoordinateLaplacian.laplacian` (on `ℝ × ℝ × ℝ`, second derivatives of slices) at the lifted field
`q ↦ u (q 1, q 2, q 3)`, for every `u` (no regularity used: both sides are iterated one-variable `deriv`s).
No `maxHeartbeats` option anywhere.
-/

set_option autoImplicit false

noncomputable section

namespace KWD4Bridge442

/-- The `i`-th slice of the `i`-th partial is the derivative of the `i`-th slice. -/
theorem slice_gradient (h : KWTargetPerturbation.Point → ℝ) (q : KWTargetPerturbation.Point) (i : Fin 3) :
    KWStaticKWDerivatives.slice (KWStaticKWReconstruction.gradient h i) q i.succ =
      deriv (KWStaticKWDerivatives.slice h q i.succ) := by
  funext t
  simp [KWStaticKWDerivatives.slice, KWStaticKWReconstruction.gradient, KWStaticKWDerivatives.coordDeriv]
  congr 1
  funext s
  simp [KWStaticKWDerivatives.slice, Function.update_idem]

/-- One spatial axis of `lap` is the second derivative of the slice. -/
theorem gradient_gradient (h : KWTargetPerturbation.Point → ℝ) (q : KWTargetPerturbation.Point) (j : Fin 3) :
    KWStaticKWReconstruction.gradient (KWStaticKWReconstruction.gradient h j) j q =
      deriv (deriv (KWStaticKWDerivatives.slice h q j.succ)) (q j.succ) := by
  show KWStaticKWDerivatives.coordDeriv (KWStaticKWReconstruction.gradient h j) q j.succ = _
  unfold KWStaticKWDerivatives.coordDeriv
  rw [slice_gradient]

/-- (b) D4 bridge at every lifted field. -/
theorem d4_bridge_lift (u : KWCoordinateLaplacian.Point → ℝ) (q : KWTargetPerturbation.Point) :
    KWHGradGT313.lap (fun q : KWTargetPerturbation.Point => u (q 1, q 2, q 3)) q =
      KWCoordinateLaplacian.laplacian u (q 1, q 2, q 3) := by
  unfold KWHGradGT313.lap
  simp only [gradient_gradient, Fin.sum_univ_three]
  have s0 : KWStaticKWDerivatives.slice (fun q : KWTargetPerturbation.Point => u (q 1, q 2, q 3)) q (Fin.succ 0) =
      KWCoordinateLaplacian.xSlice u (q 1, q 2, q 3) := by
    funext t; simp [KWStaticKWDerivatives.slice, KWCoordinateLaplacian.xSlice, Function.update_apply]
  have s1 : KWStaticKWDerivatives.slice (fun q : KWTargetPerturbation.Point => u (q 1, q 2, q 3)) q (Fin.succ 1) =
      KWCoordinateLaplacian.wSlice u (q 1, q 2, q 3) := by
    funext t; simp [KWStaticKWDerivatives.slice, KWCoordinateLaplacian.wSlice, Function.update_apply]
  have s2 : KWStaticKWDerivatives.slice (fun q : KWTargetPerturbation.Point => u (q 1, q 2, q 3)) q (Fin.succ 2) =
      KWCoordinateLaplacian.ySlice u (q 1, q 2, q 3) := by
    funext t; simp [KWStaticKWDerivatives.slice, KWCoordinateLaplacian.ySlice, Function.update_apply]
  rw [s0, s1, s2]
  rfl

end KWD4Bridge442
