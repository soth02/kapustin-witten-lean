import CovariantSquareDefinitions882
set_option autoImplicit false
noncomputable section
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore
open KWTargetApproximation KWStaticKWAlgebra
open scoped RealInnerProductSpace
namespace KerRealHiggsMassPairing884

/-- The literal unscaled three-colour bracket has a negative adjoint square.
The sums are Euclidean coordinate sums, not the norm on `Vec`. -/
theorem bracket_mass_pairing (A v : Vec) :
    -(∑ k : Fin 3, v k * bracket A (bracket A v) k) =
      ∑ k : Fin 3, (bracket A v k) ^ 2 := by
  simp [Fin.sum_univ_succ, bracket]
  ring

/-- Sum the three-colour identity over the original eight ordered blocks. -/
theorem packed_bracket_mass (A : Vec) (v : FieldValue) :
    -(∑ c, v c * bracket A
      (fun k => bracket A (fun l => v (c.1, (c.2.1, l))) k) c.2.2) =
    ∑ c : Fin 2 × (Fin 4 × Fin 3),
      (bracket A (fun k => v (c.1, (c.2.1, k))) c.2.2) ^ 2 := by
  simp only [Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  apply Finset.sum_congr rfl
  intro j hj
  simpa only [Finset.sum_neg_distrib] using
    bracket_mass_pairing A (fun k => v (t, (j, k)))

theorem phiAct_mass_pairing (d : Data) (i : Fin 3) (f : Field) (z : SpatialPoint) :
    -inner (f z)
      (KerRealCovariantSquareCompletion882.phiAct d i
        (KerRealCovariantSquareCompletion882.phiAct d i f) z) =
    ‖KerRealCovariantSquareCompletion882.phiAct d i f z‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [PiLp.inner_apply]
  change -(∑ c, (KerRealCovariantSquareCompletion882.phiAct d i
    (KerRealCovariantSquareCompletion882.phiAct d i f) z) c * (f z) c) =
    ∑ c, (KerRealCovariantSquareCompletion882.phiAct d i f z) c *
      (KerRealCovariantSquareCompletion882.phiAct d i f z) c
  simpa only [KerRealCovariantSquareCompletion882.phiAct,
    mul_comm, ← pow_two] using
    packed_bracket_mass
      ((staticBackground d).2 (insertTime 0 z) i.castSucc) (f z)

theorem higgs_mass_pairing (d : Data) (f : Field) (z : SpatialPoint) :
    -(∑ i : Fin 3, inner (projValue 0 (f z))
      (KerRealCovariantSquareCompletion882.phiAct d i
        (KerRealCovariantSquareCompletion882.phiAct d i (proj 0 f)) z)) =
    ∑ i : Fin 3, ‖KerRealCovariantSquareCompletion882.phiAct d i (proj 0 f) z‖ ^ 2 := by
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  exact phiAct_mass_pairing d i (proj 0 f) z

end KerRealHiggsMassPairing884
