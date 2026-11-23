import A3GaugeActualFirstJets
import A3CutoffPhysical

/-! The first-derivative shortcut for the original solved correction equation.
The residual on the right remains the rotated ORIGINAL source. We do not
identify it with the source of a newly gauged nonlinear background, so no
Maurer-Cartan or second gauge derivatives are needed for this application. -/
noncomputable section
namespace KWA3NormalizedEquation
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary KWMinimumTarget
open KWAlignedAugmentedSource KWQuadraticEnergy KWA1Operator KWA1BackgroundInteraction
open KWA3StaticCommutator KWA3CutoffPhysical KWA3GaugeRotation KWA3GaugeActualFirstJets
open KWA3RotationPhysical

/-- Exact equation for the same normalized correction against any reference R.
The corrected field B+v solves the seven nonlinear rows and v is in the affine gauge relative to B;
no operator equation or transformed-source identity is supplied as a premise.
The inverse boundary Jacobian is part of the proved normalization derivative. -/
theorem small_actual_normalized_correction_equation (d : Data) (hd : ValidData d) :
    ∃rho : ℝ,0<rho ∧ ∀s : Amplitude,amplitudeSize s<rho →
      ∀B R v : Correction,∀p : Point,boundaryPoint p∈physicalOrdinary d s →
      DifferentiableAt ℝ (correctionValue B) p →
      DifferentiableAt ℝ (correctionValue v) p →
      augmentedSource B v p=0 →
      physicalLinear (normalizeBackground d s R) (normalizeCorrection d s v) p =
        fun r => inverseLinear d s (chartPoint d s p)
          ((-augmentedSource B 0 p-quadraticOutput v p+
            boundedInteraction (correctionValue (R-B) p) (correctionValue v p)) r) := by
  obtain ⟨rho,hrho,hcov⟩ := small_actual_physicalLinear_covariance d hd
  refine ⟨rho,hrho,?_⟩
  intro s hs B R v p hp hB hv hsolve
  have he := localized_solved_equation B R v (fun _ => 1) p
    (differentiableAt_const _) hB hv hsolve
  have hone : scalarMultiply (fun _ => 1) v=v := by
    ext c i j <;> simp [scalarMultiply]
  have hcomm : commutator (cutoffGradient (fun _ => 1) p) (v.1 p) (v.2 p)=0 := by
    have hc : cutoffGradient (fun _ => 1) p=0 := by
      ext i
      exact deriv_const _ _
    rw [hc,commutator_symbol]
    simp
  rw [hone,hcomm,add_zero,one_smul] at he
  rw [hcov s hs R v p hp hv,he]

end KWA3NormalizedEquation
