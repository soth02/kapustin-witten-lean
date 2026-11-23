import WeakCliffordEnergy

/-! The original EuclideanEntry tested equations supply the actual force
in the integrated identity. No energy identity is a premise. -/
noncomputable section
set_option autoImplicit false
namespace KWWeakClifford
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWRegularityImports
open KWA3EuclideanCoordinates KWA3ConstantPrincipalRows KWA3EnergyCarrier
open KWA3PhysicalWeakField KWA3EuclideanInteriorEntry MeasureTheory
open scoped InnerProductSpace

theorem actualForce_decomposition (B v : Correction) (dv : Point→Fin 4→Slot→ℝ)
    (p : Point) :
    actualForce B v p=principalVec (weakGradient dv p)-rowsPack (constantPrincipalExpression B v dv p) := by
  rw [principalVec_actual]
  ext ⟨r,k⟩
  simp [actualForce,rowsPack,constantPrincipalExpression]
  ring

def residualPair (B v : Correction) (dv : Point→Fin 4→Slot→ℝ)
    (phi : Point→EuclideanState) (p : Point) : ℝ :=
  ∑a : Fin 8×Fin 3,dirac phi p a*constantPrincipalExpression B v dv p a.1 a.2

theorem actualForce_pair_decomposition (B v : Correction) (dv : Point→Fin 4→Slot→ℝ)
    (phi : Point→EuclideanState) (p : Point) :
    ⟪actualForce B v p,dirac phi p⟫_ℝ=
      ⟪principalVec (weakGradient dv p),dirac phi p⟫_ℝ-residualPair B v dv phi p := by
  rw [actualForce_decomposition B v dv p,inner_sub_left]
  rfl

theorem entry_residual_pair_integrable (d : Data) (s : Amplitude) (nu : ℝ)
    (hnu : 0≤nu) (X : EnergyCarrier nu) (hentry : EuclideanEntry d s nu hnu X)
    (phi : Point→EuclideanState) (hphi : VectorTest phi) :
    Integrable (residualPair (approximation d s) (physicalField d s nu X)
      (physicalWeakDerivative d s nu hnu X) phi) halfSpaceMeasure := by
  apply integrable_finset_sum
  intro a _
  exact (hentry.2.2.2.2.2.2 _ (dirac_component_test phi hphi a.1 a.2) a.1 a.2).1

theorem entry_residual_pair_zero (d : Data) (s : Amplitude) (nu : ℝ)
    (hnu : 0≤nu) (X : EnergyCarrier nu) (hentry : EuclideanEntry d s nu hnu X)
    (phi : Point→EuclideanState) (hphi : VectorTest phi) :
    (∫p,residualPair (approximation d s) (physicalField d s nu X)
      (physicalWeakDerivative d s nu hnu X) phi p ∂halfSpaceMeasure)=0 := by
  unfold residualPair
  rw [integral_finset_sum _ (fun a _=>
    (hentry.2.2.2.2.2.2 _ (dirac_component_test phi hphi a.1 a.2) a.1 a.2).1)]
  exact Finset.sum_eq_zero fun a _=>
    (hentry.2.2.2.2.2.2 _ (dirac_component_test phi hphi a.1 a.2) a.1 a.2).2

theorem entry_force_pair_integrable (d : Data) (s : Amplitude) (nu : ℝ)
    (hnu : 0≤nu) (X : EnergyCarrier nu) (hentry : EuclideanEntry d s nu hnu X)
    (phi : Point→EuclideanState) (hphi : VectorTest phi) :
    Integrable (fun p=>⟪actualForce (approximation d s) (physicalField d s nu X) p,
      dirac phi p⟫_ℝ) halfSpaceMeasure := by
  have hp := principal_pair_integrable _ _ hentry.1 phi hphi
  have hr := entry_residual_pair_integrable d s nu hnu X hentry phi hphi
  exact (hp.sub hr).congr (Filter.Eventually.of_forall fun p=>
    (actualForce_pair_decomposition _ _ (physicalWeakDerivative d s nu hnu X) phi p).symm)

/-- Actual integrated energy identity for the same physical weak field,
derived from its supplied weak derivatives and all eight tested rows. -/
theorem actual_clifford_energy (d : Data) (s : Amplitude) (nu : ℝ)
    (hnu : 0≤nu) (X : EnergyCarrier nu) (hentry : EuclideanEntry d s nu hnu X)
    (phi : Point→EuclideanState) (hphi : VectorTest phi) :
    (∫p,∑i : Fin 4,⟪weakGradient (physicalWeakDerivative d s nu hnu X) p i,
      vectorDerivative phi i p⟫_ℝ ∂halfSpaceMeasure)=
      ∫p,⟪actualForce (approximation d s) (physicalField d s nu X) p,
        dirac phi p⟫_ℝ ∂halfSpaceMeasure := by
  rw [weak_clifford_energy _ _ hentry.1 phi hphi]
  simp_rw [actualForce_pair_decomposition _ _ (physicalWeakDerivative d s nu hnu X) phi]
  rw [integral_sub (principal_pair_integrable _ _ hentry.1 phi hphi)
    (entry_residual_pair_integrable d s nu hnu X hentry phi hphi),
    entry_residual_pair_zero d s nu hnu X hentry phi hphi,sub_zero]

end KWWeakClifford
