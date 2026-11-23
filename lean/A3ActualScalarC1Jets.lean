import A3BufferedC1Holder
import A3ScalarRemainderSmooth
import A3ScalarCompactJets
import PackagedScalarImport

noncomputable section
namespace KWA3ActualScalarC1Jets
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary KWMinimumTarget
open KWTargetScalarResidualInput KWActualRemainderJets KWA3ScalarCompactJets
open KWA3BufferedC1Holder Set Metric
open KWStaticKWDerivatives (coordDeriv coordDeriv_eq timeSpatial)
open scoped ContDiff

theorem coordDeriv_fderiv {f : Point → ℝ} {p : Point}
    (hf : DifferentiableAt ℝ f p) (j : Fin 4) :
    coordDeriv f p j = fderiv ℝ f p (Pi.single j 1) := by
  have hh : HasFDerivAt f (fderiv ℝ f p) (Function.update p j (p j)) := by
    simpa using hf.hasFDerivAt
  exact (hh.comp_hasDerivAt (p j) (hasDerivAt_update p j (p j))).deriv

theorem timeSpatial_bound (v : Fin 3 → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hv : ∀ i, |v i| ≤ B) (j : Fin 4) : |timeSpatial v j| ≤ B := by
  fin_cases j
  · simpa [timeSpatial] using hB
  · simpa [timeSpatial] using hv 0
  · simpa [timeSpatial] using hv 1
  · simpa [timeSpatial] using hv 2

/-- Value and actual Frechet derivative bounds for the first two scalar jets.
The derivative of the gradient is the canonical Hessian, not an assumed array. -/
theorem actual_scalar_C1_bounds (d : Data) (hs : ScalarSmooth d) (beta C : ℝ)
    (hC : 0 ≤ C) (p : Point) (hp : 0 < p 3)
    (ho : boundaryPoint p ∈ ordinaryBoundary d)
    (hv : |scalarRemainder d p| ≤ C*(p 3)^beta)
    (hg : ∀ i, p 3*|gradientError d p i| ≤ C*(p 3)^beta)
    (hh : ∀ i j, (p 3)^2*|hessianError d p i j| ≤ C*(p 3)^beta) :
    (DifferentiableAt ℝ (scalarRemainder d) p ∧
      ‖scalarRemainder d p‖ ≤ C*(p 3)^beta ∧
      ‖fderiv ℝ (scalarRemainder d) p‖ ≤ (4*C)*(p 3)^(beta-1)) ∧
    (DifferentiableAt ℝ (gradientError d) p ∧
      ‖gradientError d p‖ ≤ C*(p 3)^(beta-1) ∧
      ‖fderiv ℝ (gradientError d) p‖ ≤ (4*C)*(p 3)^(beta-2)) := by
  have hpow1 : (p 3)^beta = p 3*(p 3)^(beta-1) := by
    conv_lhs => rw [show beta = 1+(beta-1) by ring]
    rw [Real.rpow_add hp,Real.rpow_one]
  have hpow2 : (p 3)^beta = (p 3)^2*(p 3)^(beta-2) := by
    conv_lhs => rw [show beta = 2+(beta-2) by ring]
    rw [Real.rpow_add hp,Real.rpow_two]
  have hg' : ∀ i, |gradientError d p i| ≤ C*(p 3)^(beta-1) := by
    intro i
    apply (mul_le_mul_left hp).mp
    simpa only [hpow1,mul_left_comm,mul_assoc] using hg i
  have hh' : ∀ i j, |hessianError d p i j| ≤ C*(p 3)^(beta-2) := by
    intro i j
    apply (mul_le_mul_left (sq_pos_of_pos hp)).mp
    simpa only [hpow2,mul_left_comm,mul_assoc] using hh i j
  have hsf := (KWA3ScalarRemainderSmooth.scalar_remainder_smooth d hs p ⟨hp,ho⟩).differentiableAt (by norm_num)
  have hgf : ∀ i, DifferentiableAt ℝ (fun q => gradientError d q i) p :=
    fun i => (gradient_error_smooth d hs p hp ho i).differentiableAt (by norm_num)
  constructor
  · refine ⟨hsf,hv,?_⟩
    have hbound := four_basis_norm (fderiv ℝ (scalarRemainder d) p)
      (C*(p 3)^(beta-1)) (by positivity) (fun j => ?_)
    · simpa only [mul_assoc] using hbound
    · rw [←coordDeriv_fderiv hsf,coordDeriv_eq (scalar_remainder_jets d hs p hp ho j),Real.norm_eq_abs]
      exact timeSpatial_bound _ _ (by positivity) hg' j
  · refine ⟨differentiableAt_pi.mpr hgf,(pi_norm_le_iff_of_nonneg (by positivity)).mpr hg',?_⟩
    have hbound := four_basis_norm (fderiv ℝ (gradientError d) p)
      (C*(p 3)^(beta-2)) (by positivity) (fun j => ?_)
    · simpa only [mul_assoc] using hbound
    · rw [show gradientError d = (fun q i => gradientError d q i) from rfl,fderiv_pi hgf]
      apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
      intro i
      change |fderiv ℝ (fun q => gradientError d q i) p (Pi.single j 1)| ≤ _
      rw [←coordDeriv_fderiv (hgf i),coordDeriv_eq (gradient_error_all_jets d hs p hp ho j i)]
      exact timeSpatial_bound _ _ (by positivity) (hh' i) j

end KWA3ActualScalarC1Jets
