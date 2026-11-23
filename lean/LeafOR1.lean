/-
compact-leaf-o-repair-lean-117, R1: pointwise expansion of `H0Density` over the accepted 112 algebra.
Imports the accepted 112 lib and the review seam; nothing accepted is re-proved.
-/
import LeafOReviewSeam
import LeafOLink
import LeafORelations

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section
namespace KWLeafO117

open KWA3StaticSlices KWA3SliceCore KWStaticKWAlgebra KWAngularOperator KWAngularCarrier KWValueCarrier KWCSliceJets
open KWA3SliceEnergy KWLeafO112 KWLeafO112Review

theorem dot_comm' (x y : Fin 24 → ℝ) : dot x y = dot y x := by
  simp only [dot]; exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

/-- R1 algebra: expansion of `|Px dx + Pw dw + Py dy + s·Mt x|²` using the accepted Clifford diagonal. -/
theorem H0_sq_expand (dx dw dy x : Fin 24 → ℝ) (s : ℝ) :
    dot (fun n => PxV dx n + PwV dw n + PyV dy n + s * MtV x n)
        (fun n => PxV dx n + PwV dw n + PyV dy n + s * MtV x n)
      = dot dx dx + dot dw dw + dot dy dy
        + 2 * (dot (PxV dx) (PwV dw) + dot (PxV dx) (PyV dy) + dot (PwV dw) (PyV dy))
        + 2 * s * (dot (PxV dx) (MtV x) + dot (PwV dw) (MtV x) + dot (PyV dy) (MtV x))
        + s ^ 2 * dot (MtV x) (MtV x) := by
  rw [← cliff_xx dx, ← cliff_ww dw, ← cliff_yy dy]
  simp only [dot, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

/-- R1 reindex: `Fin 8 × Fin 3 ↔ Fin 24` via `finProdFinEquiv` (value `k + 3 r`). -/
theorem H0Density_flat (v : SliceCorrection) (z : SpatialPoint) :
    H0Density v z = dot (H0Flat v z) (H0Flat v z) := by
  have key : ∀ p : Fin 8 × Fin 3, H0Flat v z (finProdFinEquiv p) = H0Rows v z p.1 p.2 := by
    rintro ⟨r, k⟩
    have hr := r.isLt
    have hk := k.isLt
    simp only [H0Flat]
    congr 1
    · ext; simp only [finProdFinEquiv_apply_val]; omega
    · ext; simp only [finProdFinEquiv_apply_val]; omega
  unfold H0Density dot
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv finProdFinEquiv _ _ (fun p => by rw [key p, sq])

/-- R1 reindex of the pinned E3 density into the 24-slot VLE basis of `H0Flat_eq`. -/
theorem spatialDensity_flat (v : SliceCorrection) (z : SpatialPoint) :
    spatialDensity v z =
      dot (flatV (derivAt v z 0)) (flatV (derivAt v z 0)) + dot (flatV (derivAt v z 1)) (flatV (derivAt v z 1))
        + dot (flatV (derivAt v z 2)) (flatV (derivAt v z 2))
        + (1 / z 2) ^ 2 * dot (flatV (valueAt v z)) (flatV (valueAt v z)) := by
  simp [spatialDensity, fieldSpatialDensity, dot, flatV, slotOf, sliceCoefficient, Fin.sum_univ_succ,
    Matrix.vecHead, Matrix.vecTail, div_pow]
  ring

end KWLeafO117

#print axioms KWLeafO117.H0_sq_expand
#print axioms KWLeafO117.H0Density_flat
#print axioms KWLeafO117.spatialDensity_flat
