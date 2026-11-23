import A3NormIntegrals

noncomputable section
namespace KWA3HardyBounds
open KWTargetPerturbation KWTargetEnergy KWRegularityImports KWStaticKWAlgebra
open KWA3OutputL2 KWA3TransverseSymmetry KWA3NormIntegrals

def hardyValue (u : Correction) (p : Point) : KWAlignedAugmentedSource.Value :=
  fun r k => fieldValue (u.1 p) (u.2 p) r k / p 3

set_option maxHeartbeats 0 in
theorem hardy_density (u : Correction) (p : Point) :
    KWAlignedAugmentedSource.density (hardyValue u p)=
      (∑ i : Fin 4, ∑ k : Fin 3, (u.1 p i k/p 3)^2)+
      (∑ i : Fin 4, ∑ k : Fin 3, (u.2 p i k/p 3)^2) := by
  simp [KWAlignedAugmentedSource.density,hardyValue,fieldValue,Fin.sum_univ_succ]
  ring

theorem hardy_norm_le (u : Correction) (p : Point) :
    ‖pack (hardyValue u p)‖ ≤ ‖energyJet 0 u p‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [pack_norm_sq,hardy_density,energyJet_norm_sq,weightedCorrection_zero]
  unfold KWTargetEnergy.density fieldDensity
  apply add_le_add <;> apply Finset.sum_le_sum <;> intro i _ <;>
    apply Finset.sum_le_sum <;> intro k _ <;>
    exact le_add_of_nonneg_left (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

theorem field_eq_height_hardy (u : Correction) (p : Point) (hp : p ∈ halfSpace) :
    fieldValue (u.1 p) (u.2 p)=p 3 • hardyValue u p := by
  ext r k
  change _=p 3*(fieldValue (u.1 p) (u.2 p) r k/p 3)
  field_simp [ne_of_gt (show 0 < p 3 from hp)]

theorem field_norm_height (u : Correction) (p : Point) (hp : p ∈ halfSpace) :
    ‖pack (fieldValue (u.1 p) (u.2 p))‖=p 3*‖pack (hardyValue u p)‖ := by
  rw [field_eq_height_hardy u p hp]
  change ‖packMap (p 3 • hardyValue u p)‖=_
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hp]
  rfl

/-- Concrete nonunit-height witness: deleting Hardy division changes 1/2
to1. This control is independent of the proof strategy of the rescaling lemma. -/
theorem hardy_height_two_control :
    hardyValue ((fun _ _ _ => (1 : ℝ)),(fun _ _ _ => (0 : ℝ)))
      ![0,0,0,2] 0 0 = (1/2 : ℝ) := by
  have hy : (![0,0,0,2] : Point) 3 = (2 : ℝ) := rfl
  norm_num [hardyValue,fieldValue,hy]

end KWA3HardyBounds
