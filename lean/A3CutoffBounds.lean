import A3HardyBounds
import A3StaticCommutator
import A3HalfSpaceCutoff
import A3SmoothCoreTools

noncomputable section
namespace KWA3CutoffBounds
open KWTargetPerturbation KWTargetEnergy KWRegularityImports KWA2CoreSobolev
open KWA3HalfSpaceCutoff KWA3StaticCommutator KWA3HardyBounds KWA3SmoothCoreTools
open KWA3OutputL2 KWA3TransverseSymmetry
open scoped ContDiff

def cutField (u : Correction) (n : ℕ) : Correction := scalarMultiply (cutoff n) u

theorem cutField_core (u : Correction) (hu : SmoothCorrection u) (n : ℕ) :
    Core (cutField u n) :=
  scalar_cutoff_core (cutoff n) u (cutoff_smooth n) (cutoff_compact n)
    (cutoff_support_halfSpace n) hu

/-- A finite four-direction estimate, expressed in the Hardy-compatible
scaled gradient. No global field L2 assumption is used. -/
theorem scaled_gradient_sq (g : Fin 4 → ℝ) (y K : ℝ) (hK : 0 ≤ K)
    (hg : ∀ i, |y*g i| ≤ K) :
    (∑ i : Fin 4, (g i)^2)*y^2 ≤ 4*K^2 := by
  calc
    _ = ∑ i : Fin 4, (y*g i)^2 := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ ∑ _i : Fin 4, K^2 := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hK).mpr (hg i)
    _ = 4*K^2 := by simp

theorem common_commutator_bound (u : Correction) (p : Point) (hp : p ∈ halfSpace)
    (g : Fin 4 → ℝ) (K : ℝ) (hK : 0 ≤ K) (hg : ∀ i, |p 3*g i| ≤ K)
    (b : ℝ) (hb : 0 ≤ b)
    (he : b^2=(∑ i : Fin 4, (g i)^2)*‖pack (fieldValue (u.1 p) (u.2 p))‖^2) :
    b ≤ 2*K*‖energyJet 0 u p‖ := by
  apply (sq_le_sq₀ hb (by positivity)).mp
  rw [he,field_norm_height u p hp,mul_pow]
  have hs := scaled_gradient_sq g (p 3) K hK hg
  have hh := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hardy_norm_le u p)
  calc
    _ = ((∑ i : Fin 4, (g i)^2)*(p 3)^2)*‖pack (hardyValue u p)‖^2 := by ring
    _ ≤ (4*K^2)*‖pack (hardyValue u p)‖^2 :=
      mul_le_mul_of_nonneg_right hs (sq_nonneg _)
    _ ≤ (4*K^2)*‖energyJet 0 u p‖^2 := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by ring

theorem jet_commutator_bound (u : Correction) (p : Point) (hp : p ∈ halfSpace)
    (g : Fin 4 → ℝ) (K : ℝ) (hK : 0 ≤ K) (hg : ∀ i, |p 3*g i| ≤ K) :
    ‖jetCommutator g u p‖ ≤ 2*K*‖energyJet 0 u p‖ :=
  common_commutator_bound u p hp g K hK hg _ (norm_nonneg _) (jetCommutator_norm_sq g u p)

theorem output_commutator_bound (u : Correction) (p : Point) (hp : p ∈ halfSpace)
    (g : Fin 4 → ℝ) (K : ℝ) (hK : 0 ≤ K) (hg : ∀ i, |p 3*g i| ≤ K) :
    ‖pack (commutator g (u.1 p) (u.2 p))‖ ≤ 2*K*‖energyJet 0 u p‖ :=
  common_commutator_bound u p hp g K hK hg _ (norm_nonneg _) (commutator_norm_sq g _ _)

end KWA3CutoffBounds
