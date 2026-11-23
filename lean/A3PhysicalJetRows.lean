import A3InverseCore

noncomputable section
namespace KWA3PhysicalJetRows
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWTargetEnergy
open KWRegularityImports KWA1Operator KWA1PullbackJets KWAlignedAugmentedSource
open KWA3CoreIBP KWA2CoreSobolev KWA3InverseCore
open Set
open scoped ContDiff
local instance : NormedAddCommGroup (Matrix (Fin 4) (Fin 4) ℝ) := Matrix.normedAddCommGroup
local instance : NormedSpace ℝ (Matrix (Fin 4) (Fin 4) ℝ) := Matrix.normedSpace

def slotProjection (z : Fin 5 × Slot) : JetValue →L[ℝ] ℝ :=
  PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 5 × Slot => ℝ) z

/-- The physical value of a one-form pullback as a linear functional of
the genuine unweighted Hardy/derivative jet at the inverse image point. -/
def physicalValueRow (H : Point → Point) (p : Point) (a : Slot) :
    JetValue →L[ℝ] ℝ :=
  ∑ j : Fin 4, (jacobian H p j a.2.1 * (H p) 3) •
    slotProjection (0,a.1,j,a.2.2)

/-- Both the derivative of the Jacobian and the two-Jacobian chain-rule
term are retained. These are bounded finite-dimensional maps, not an
assumption that the input jet already has physical weak derivatives. -/
def physicalDerivativeRow (H : Point → Point) (p : Point) (i : Fin 4) (a : Slot) :
    JetValue →L[ℝ] ℝ :=
  ∑ j : Fin 4,
    ((jacobianJet H p i j a.2.1 * (H p) 3) • slotProjection (0,a.1,j,a.2.2) +
      ∑ m : Fin 4, (jacobian H p j a.2.1 * jacobian H p m i) •
        slotProjection (m.succ,a.1,j,a.2.2))

theorem physicalValueRow_apply (H : Point → Point) (p : Point) (a : Slot) (J : JetValue) :
    physicalValueRow H p a J =
      ∑ j : Fin 4, jacobian H p j a.2.1 * ((H p) 3 * J (0,a.1,j,a.2.2)) := by
  simp only [physicalValueRow,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul,slotProjection,PiLp.proj_apply]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem physicalDerivativeRow_apply (H : Point → Point) (p : Point) (i : Fin 4)
    (a : Slot) (J : JetValue) :
    physicalDerivativeRow H p i a J =
      ∑ j : Fin 4,
        (jacobianJet H p i j a.2.1 * ((H p) 3 * J (0,a.1,j,a.2.2)) +
         jacobian H p j a.2.1 *
          (∑ m : Fin 4, jacobian H p m i * J (m.succ,a.1,j,a.2.2))) := by
  simp only [physicalDerivativeRow,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul,slotProjection,PiLp.proj_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro m _
    ring

theorem jacobian_entry_continuous (H : Point → Point)
    (hH : ContDiff ℝ (∞ : WithTop ℕ∞) H) (j i : Fin 4) :
    Continuous (fun p => jacobian H p j i) :=
  continuous_pi_iff.mp (continuous_pi_iff.mp (jacobian_smooth H hH).continuous j) i

theorem jacobianJet_entry_continuous (H : Point → Point)
    (hH : ContDiff ℝ (∞ : WithTop ℕ∞) H) (i j k : Fin 4) :
    Continuous (fun p => jacobianJet H p i j k) := by
  have hc : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun p => fderiv ℝ (jacobian H) p (coordinateVector i)) :=
    ((jacobian_smooth H hH).fderiv_right (by simp)).clm_apply contDiff_const
  exact continuous_pi_iff.mp (continuous_pi_iff.mp hc.continuous j) k

theorem physicalValueRow_continuous (H : Point → Point)
    (hH : ContDiff ℝ (∞ : WithTop ℕ∞) H) (a : Slot) :
    Continuous (fun p => physicalValueRow H p a) := by
  apply continuous_finset_sum
  intro j _
  exact ((jacobian_entry_continuous H hH j a.2.1).mul
    ((continuous_apply 3).comp hH.continuous)).smul continuous_const

theorem physicalDerivativeRow_continuous (H : Point → Point)
    (hH : ContDiff ℝ (∞ : WithTop ℕ∞) H) (i : Fin 4) (a : Slot) :
    Continuous (fun p => physicalDerivativeRow H p i a) := by
  apply continuous_finset_sum
  intro j _
  apply Continuous.add
  · exact ((jacobianJet_entry_continuous H hH i j a.2.1).mul
      ((continuous_apply 3).comp hH.continuous)).smul continuous_const
  · apply continuous_finset_sum
    intro m _
    exact ((jacobian_entry_continuous H hH j a.2.1).mul
      (jacobian_entry_continuous H hH m i)).smul continuous_const

theorem inverse_value_core_row (d : Data) (s : Amplitude) (hg : ValidGeometry d s)
    (u : Correction) (p : Point) (hp : p ∈ halfSpace) (a : Slot) :
    coefficient (inverseCorrection d s u) p a =
      physicalValueRow (Function.invFun (alignment d s)) p a
        (energyJet 0 u (Function.invFun (alignment d s) p)) := by
  rw [physicalValueRow_apply]
  have hy : (Function.invFun (alignment d s) p) 3 ≠ 0 :=
    ne_of_gt (KWA3WeakCoordinateMeasure.inverse_maps_halfSpace d s hg hp)
  simp only [energyJet_hardy,KWA3NormIntegrals.weightedCorrection_zero]
  simp only [mul_div_cancel₀ _ hy]
  by_cases ha : a.1=0
  · simp only [coefficient,ha,if_pos,inverseCorrection,correctionPullback,
      oneFormPullback,jacobian]
  · simp only [coefficient,ha,if_false,inverseCorrection,correctionPullback,
      oneFormPullback,jacobian]

theorem inverse_derivative_core_row (d : Data) (s : Amplitude) (hg : ValidGeometry d s)
    (u : Correction) (hu : Core u) (p : Point) (hp : p ∈ halfSpace) (i : Fin 4) (a : Slot) :
    D (fun q => coefficient (inverseCorrection d s u) q a) i p =
      physicalDerivativeRow (Function.invFun (alignment d s)) p i a
        (energyJet 0 u (Function.invFun (alignment d s) p)) := by
  rw [physicalDerivativeRow_apply,inverseCorrection_derivative d s hg u hu]
  have hy : (Function.invFun (alignment d s) p) 3 ≠ 0 :=
    ne_of_gt (KWA3WeakCoordinateMeasure.inverse_maps_halfSpace d s hg hp)
  simp only [energyJet_hardy,energyJet_derivative,KWA3NormIntegrals.weightedCorrection_zero]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  · congr 1
    field_simp

/-- A Hardy relation alone identifies the finite pullback value row.
This theorem requires neither smoothness nor classical derivatives of v. -/
theorem physical_value_of_hardy (H : Point → Point) (v : Correction) (p : Point)
    (J : JetValue)
    (hJ : ∀ a : Slot, coefficient v (H p) a = (H p) 3 * J (0,a)) (a : Slot) :
    coefficient (correctionPullback H v) p a = physicalValueRow H p a J := by
  rw [physicalValueRow_apply]
  have he : coefficient (correctionPullback H v) p a =
      ∑ j : Fin 4, jacobian H p j a.2.1 * coefficient v (H p) (a.1,j,a.2.2) := by
    by_cases ha : a.1=0
    · simp only [coefficient,ha,if_pos,correctionPullback,oneFormPullback,jacobian]
    · simp only [coefficient,ha,if_false,correctionPullback,oneFormPullback,jacobian]
  rw [he]
  simp_rw [hJ]

end KWA3PhysicalJetRows
