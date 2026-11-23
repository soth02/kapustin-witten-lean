import Mathlib.Analysis.Calculus.MeanValue
import A3ScalarRescaleDefs

noncomputable section
namespace KWA3ScalarFirstJetLipschitz
open Set Metric

theorem spatialDeriv_eq_fderiv {f : (Fin 3 → ℝ) → ℝ} {z : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f z) (i : Fin 3) :
    KWA3ScalarRescaleDefs.spatialDeriv f z i = fderiv ℝ f z (Pi.single i 1) := by
  have hf' : HasFDerivAt f (fderiv ℝ f z) (Function.update z i (z i)) := by
    simpa using hf.hasFDerivAt
  exact (hf'.comp_hasDerivAt (z i) (hasDerivAt_update z i (z i))).deriv

/-- The coordinate norm and the derivative operator norm differ by a finite
factor. No Euclidean norm identity is claimed for these Pi coordinates. -/
theorem scalar_linear_norm (L : (Fin 3 → ℝ) →L[ℝ] ℝ) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ j : Fin 3, |L (Pi.single j 1)| ≤ B) : ‖L‖ ≤ 3*B := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  have hz : z = ∑ j : Fin 3, (z j) • (Pi.single j (1:ℝ) : Fin 3 → ℝ) := by
    ext i
    simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [hz]
  rw [map_sum]
  calc
    ‖∑ j : Fin 3, L ((z j) • (Pi.single j (1:ℝ) : Fin 3 → ℝ))‖ ≤
        ∑ j : Fin 3, ‖L ((z j) • (Pi.single j (1:ℝ) : Fin 3 → ℝ))‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin 3, ‖z‖*B := by
      apply Finset.sum_le_sum
      intro j _
      rw [map_smul,norm_smul]
      exact mul_le_mul (norm_le_pi_norm z j) (h j) (abs_nonneg _) (norm_nonneg z)
    _ = (3*B)*‖z‖ := by simp; ring

theorem lipschitz_of_basis_derivatives (Ω : Set (Fin 3 → ℝ)) (hΩ : Convex ℝ Ω)
    (f : (Fin 3 → ℝ) → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hf : ∀ z ∈ Ω, DifferentiableAt ℝ f z)
    (hdf : ∀ z ∈ Ω, ∀ j : Fin 3,
      |fderiv ℝ f z (Pi.single j 1)| ≤ B) :
    ∀ z ∈ Ω, ∀ w ∈ Ω, |f z-f w| ≤ (3*B)*dist z w := by
  intro z hz w hw
  have hbound : ∀ q ∈ Ω, ‖fderiv ℝ f q‖ ≤ 3*B :=
    fun q hq => scalar_linear_norm _ B hB (hdf q hq)
  simpa only [Real.norm_eq_abs,dist_eq_norm] using
    hΩ.norm_image_sub_le_of_norm_fderiv_le hf hbound hw hz

end KWA3ScalarFirstJetLipschitz
