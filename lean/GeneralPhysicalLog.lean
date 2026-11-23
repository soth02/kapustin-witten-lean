import GeneralPhysicalOperators
import LogResidual

/-! Actual logarithmic residual for the arbitrary finite-root amplitude.
This module proves the calculus bridge only; its sign is established separately. -/
noncomputable section
namespace KWGeneralPhysicalLog
open KWPhysicalPairCoefficient KWPhysicalJetGeometry KWGeneralPhysicalOperators
open KWGeneralSpatialDerivatives
open scoped Topology

def logLaplacian (centers : List (ℝ × ℝ)) (x w y : ℝ) : ℝ :=
  deriv (deriv (fun z => Real.log (fullAmplitude centers z w y))) x +
  deriv (deriv (fun z => Real.log (fullAmplitude centers x z y))) w +
  deriv (deriv (fun z => Real.log (fullAmplitude centers x w z))) y

def logResidual (centers : List (ℝ × ℝ)) (x w y : ℝ) : ℝ :=
  logLaplacian centers x w y +
    planarPotential centers x w * Real.exp (-2 * Real.log (fullAmplitude centers x w y))

private theorem local_x (centers : List (ℝ × ℝ)) (x w y : ℝ) (hy : 0 < y) :
    ∀ᶠ z in 𝓝 x, HasDerivAt (fun z => fullAmplitude centers z w y)
      (firstX centers z w y) z ∧ fullAmplitude centers z w y ≠ 0 :=
  Filter.Eventually.of_forall (fun z => ⟨hasDerivAt_fullX centers z w y hy,
    ne_of_gt (fullAmplitude_positive centers z w y hy)⟩)

private theorem local_w (centers : List (ℝ × ℝ)) (x w y : ℝ) (hy : 0 < y) :
    ∀ᶠ z in 𝓝 w, HasDerivAt (fun z => fullAmplitude centers x z y)
      (firstW centers x z y) z ∧ fullAmplitude centers x z y ≠ 0 :=
  Filter.Eventually.of_forall (fun z => ⟨hasDerivAt_fullW centers x z y hy,
    ne_of_gt (fullAmplitude_positive centers x z y hy)⟩)

private theorem local_y (centers : List (ℝ × ℝ)) (x w y : ℝ) (hy : 0 < y) :
    ∀ᶠ z in 𝓝 y, HasDerivAt (fun z => fullAmplitude centers x w z)
      (firstY centers x w z) z ∧ fullAmplitude centers x w z ≠ 0 := by
  have hp : ∀ᶠ z in 𝓝 y, 0 < z := isOpen_Ioi.mem_nhds hy
  exact hp.mono (fun z hz => ⟨hasDerivAt_fullY centers x w z hz,
    ne_of_gt (fullAmplitude_positive centers x w z hz)⟩)

/-- Actual logarithmic calculus identifies the scaled scalar residual. -/
theorem scaled_logResidual (centers : List (ℝ × ℝ)) (x w y : ℝ) (hy : 0 < y) :
    (fullAmplitude centers x w y)^2 * logResidual centers x w y =
      residual centers x w y := by
  have h := KWLogResidual.log_laplacian_residual
    (fun z => fullAmplitude centers z w y) (fun z => fullAmplitude centers x z y)
    (fun z => fullAmplitude centers x w z)
    (fun z => firstX centers z w y) (fun z => firstW centers x z y)
    (fun z => firstY centers x w z)
    x w y (secondX centers x w y) (secondW centers x w y) (secondY centers x w y)
    (fullAmplitude centers x w y) (planarPotential centers x w)
    (local_x centers x w y hy) (local_w centers x w y hy) (local_y centers x w y hy)
    (hasDerivAt_firstX centers x w y hy) (hasDerivAt_firstW centers x w y hy)
    (hasDerivAt_firstY centers x w y hy) rfl rfl rfl
  simpa only [logResidual, logLaplacian,
    KWLogResidual.exp_neg_two_log _ (fullAmplitude_positive centers x w y hy),
    mul_one_div, KWGeneralPhysicalOperators.residual, laplacian, gradientSq,
    deriv_fullXX centers x w y hy, deriv_fullWW centers x w y hy, deriv_fullYY centers x w y hy,
    deriv_fullX centers x w y hy, deriv_fullW centers x w y hy, deriv_fullY centers x w y hy] using h

/-- The logarithmic residual is the amplitude residual divided by its positive square. -/
theorem logResidual_identity (centers : List (ℝ × ℝ)) (x w y : ℝ) (hy : 0 < y) :
    logResidual centers x w y = residual centers x w y / (fullAmplitude centers x w y)^2 := by
  apply (eq_div_iff (ne_of_gt (sq_pos_of_pos (fullAmplitude_positive centers x w y hy)))).2
  simpa only [mul_comm] using scaled_logResidual centers x w y hy

#print axioms scaled_logResidual
#print axioms logResidual_identity
end KWGeneralPhysicalLog
