import A3CompletedEquation
import A3PhysicalWeakField

noncomputable section
namespace KWA3WeakLinearRows
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWRegularityImports
open KWAlignedAugmentedSource KWA1Operator KWA1PullbackJets KWA1LocalRows
open KWA1JetCoefficients KWA1IntegralWeight KWA3OutputL2 KWA3StaticClosable
open KWA3CompletedDifference KWA3PhysicalJetRows KWA3PhysicalWeakField
open KWA3UnweightBounds KWA3EnergyCarrier MeasureTheory

/-- Cancellation of the static subtraction reconstructs the complete
weighted aligned linear operator on every finite jet, without an equation. -/
theorem static_add_difference (d : Data) (s : Amplitude) (nu : ℝ)
    (p : Point) (Z : JetValue) :
    staticFiber d nu p Z + outputCoefficients d s nu p Z =
      pack (alignedCoefficients d s p (jetShear (nu / (1 + p 3)) Z)) := by
  simp only [staticFiber,outputCoefficients,conjugatedCoefficients,
    ContinuousLinearMap.comp_apply,differenceCoefficients,
    ContinuousLinearMap.sub_apply,map_sub,packMap_apply]
  abel

/-- Removing the positive height weight recovers the unweighted aligned
linear expression. The shear is retained, including its Hardy contribution. -/
theorem linear_unweight (d : Data) (s : Amplitude) (nu : ℝ)
    (p : Point) (hp : p ∈ halfSpace) (Z : JetValue) :
    staticFiber d nu p Z + outputCoefficients d s nu p Z =
      pack ((weight nu (p 3))⁻¹ • alignedCoefficients d s p
        (weight nu (p 3) • jetShear (nu / (1 + p 3)) Z)) := by
  rw [static_add_difference, map_smul, smul_smul]
  have hw : weight nu (p 3) ≠ 0 := ne_of_gt
    (Real.rpow_pos_of_pos (div_pos hp (by linarith [show 0 < p 3 from hp])) nu)
  rw [inv_mul_cancel₀ hw, one_smul]

/-- Assembly of exactly the physical value and derivative rows certified
in batch068. This is finite algebra, not an assumed weak chain rule. -/
def assembledLocalData (H : Point → Point) (p : Point) (Z : JetValue) : LocalData :=
  ((fun i k => physicalValueRow H p (0,i,k) Z,
    fun i k => physicalValueRow H p (1,i,k) Z),
   (fun axis i k => physicalDerivativeRow H p axis (0,i,k) Z,
    fun axis i k => physicalDerivativeRow H p axis (1,i,k) Z))

theorem pulled_reference_assembled (H : Point → Point) (p : Point) (Z : JetValue) :
    pulledMap (jacobian H p) (jacobianJet H p) (referenceMap ((H p) 3) Z) =
      assembledLocalData H p Z := by
  apply Prod.ext <;> apply Prod.ext
  · ext i k; exact (physicalValueRow_apply H p (0,i,k) Z).symm
  · ext i k; exact (physicalValueRow_apply H p (1,i,k) Z).symm
  · ext axis i k; exact (physicalDerivativeRow_apply H p axis (0,i,k) Z).symm
  · ext axis i k; exact (physicalDerivativeRow_apply H p axis (1,i,k) Z).symm

theorem aligned_assembled (d : Data) (s : Amplitude) (hg : ValidGeometry d s)
    (p : Point) (Z : JetValue) :
    alignedCoefficients d s p Z =
      outputMap (jacobian (alignment d s) p)
        (rowsMap (correctionValue (approximation d s) (alignment d s p))
          (assembledLocalData (Function.invFun (alignment d s)) (alignment d s p) Z)) := by
  have he : Function.invFun (alignment d s) (alignment d s p) = p :=
    Function.leftInverse_invFun hg.2.1.injective p
  change outputMap _ (rowsMap _ (pulledMap _ _ (referenceMap (p 3) Z))) = _
  have hh := pulled_reference_assembled (Function.invFun (alignment d s))
    (alignment d s p) Z
  rw [he] at hh
  rw [hh]

/-- The actual physical field and its certified weak derivative slots,
with no classical derivative assigned to an arbitrary representative. -/
def physicalLocalData (d : Data) (s : Amplitude) (nu : ℝ) (hnu : 0 ≤ nu)
    (X : EnergyCarrier nu) (p : Point) : LocalData :=
  (correctionValue (physicalField d s nu X) p,
   (fun axis i k => physicalWeakDerivative d s nu hnu X p axis (0,i,k),
    fun axis i k => physicalWeakDerivative d s nu hnu X p axis (1,i,k)))

theorem assembled_physical_ae (d : Data) (s : Amplitude) (hg : ValidGeometry d s)
    (nu : ℝ) (hnu : 0 ≤ nu) (X : EnergyCarrier nu) :
    (fun p => assembledLocalData (Function.invFun (alignment d s)) p
      (unweightedJetL2 nu hnu X.val (Function.invFun (alignment d s) p))) =ᵐ[halfSpaceMeasure]
      physicalLocalData d s nu hnu X := by
  have hh : ∀ᵐ p ∂halfSpaceMeasure, ∀ a : Slot,
      physicalValueRow (Function.invFun (alignment d s)) p a
        (unweightedJetL2 nu hnu X.val (Function.invFun (alignment d s) p)) =
      coefficient (physicalField d s nu X) p a :=
    (Filter.eventually_all).mpr (physical_value_row_ae d s hg nu hnu X)
  filter_upwards [hh] with p hp
  apply Prod.ext
  · apply Prod.ext
    · ext i k; exact hp (0,i,k)
    · ext i k; exact hp (1,i,k)
  · rfl

/-- The normalized completed linear expression is exactly the transported
physical eight-row linear expression built from batch068 weak derivatives. -/
theorem linear_physical_ae (d : Data) (s : Amplitude) (hg : ValidGeometry d s)
    (nu : ℝ) (hnu : 0 ≤ nu) (X : EnergyCarrier nu) :
    (fun p => staticFiber d nu p (X.val p) + outputCoefficients d s nu p (X.val p))
      =ᵐ[halfSpaceMeasure]
    (fun p => pack ((weight nu (p 3))⁻¹ • outputMap (jacobian (alignment d s) p)
      (rowsMap (correctionValue (approximation d s) (alignment d s p))
        (physicalLocalData d s nu hnu X (alignment d s p))))) := by
  have ha := (KWA3WeakCoordinateMeasure.alignment_nonsingular d s hg).ae
    (assembled_physical_ae d s hg nu hnu X)
  filter_upwards [ha,unweightedJetL2_represents nu hnu X.val,
    ae_restrict_mem KWA3SmoothCoreTools.halfSpace_open.measurableSet] with p hp hJ hH
  have he : Function.invFun (alignment d s) (alignment d s p) = p :=
    Function.leftInverse_invFun hg.2.1.injective p
  rw [linear_unweight d s nu p hH, aligned_assembled d s hg]
  rw [he,hJ] at hp
  exact congrArg (fun z => pack ((weight nu (p 3))⁻¹ • outputMap (jacobian (alignment d s) p)
    (rowsMap (correctionValue (approximation d s) (alignment d s p)) z))) hp

end KWA3WeakLinearRows
