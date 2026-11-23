import KerRealCompactCurrentIntegral890
set_option autoImplicit false
noncomputable section
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWTargetApproximation MeasureTheory Filter Set
open KerRealCovariantSquareCompletion882
open scoped ContDiff ENNReal Topology RealInnerProductSpace
namespace KerRealTypeICompactGreenCompletion893

theorem covD_height (d : Data) (g : Field) (z : SpatialPoint)
    (c : Fin 2 × (Fin 4 × Fin 3)) :
    covD d 2 g z c = spatialCoordDeriv (fun q => g q c) z 2 := by
  change spatialCoordDeriv (fun q => g q c) z 2 +
    KWStaticKWAlgebra.bracket (0 : KWStaticKWAlgebra.Vec)
      (fun k => g z (c.1,(c.2.1,k))) c.2.2 = _
  rcases c with ⟨t,i,k⟩
  fin_cases k <;> simp [KWStaticKWAlgebra.bracket]

theorem co_table (f : Field) : (fun k : Fin 6 => co 0 k.val f) =
    ![fun z => f z (0,(0,0)), fun z => f z (0,(0,1)), fun z => f z (0,(0,2)),
      fun z => f z (1,(3,0)), fun z => f z (1,(3,1)), fun z => f z (1,(3,2))] := by
  funext k z
  fin_cases k
  all_goals change @inner ℝ FieldValue _ (f z) (e _ _ _) = _
  all_goals exact KerRealTypeIPreparation858.inner_e _ _ _ _

theorem height_energy (d : Data) (f : Field) (z : SpatialPoint) :
    verticalDensityI f z = ‖covD d 2 (proj 0 f) z‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [covD_height, proj, KerRealTypeIPreparation858.proj0_apply]
  unfold verticalDensityI
  simp_rw [congrFun (co_table f)]
  simp [Fintype.sum_prod_type, Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs,
    spatialCoordDeriv, KerRealTypeIPreparation858.proj0_apply]
  <;> ring

theorem vertical_le_energy (d : Data) (f : Field) (z : SpatialPoint) :
    verticalDensityI f z ≤ ∑ j : Fin 3, ‖covD d j (proj 0 f) z‖^2 := by
  rw [height_energy d]
  simp [Fin.sum_univ_succ]
  nlinarith only [sq_nonneg ‖covD d 0 (proj 0 f) z‖,
    sq_nonneg ‖covD d 1 (proj 0 f) z‖]

end KerRealTypeICompactGreenCompletion893
