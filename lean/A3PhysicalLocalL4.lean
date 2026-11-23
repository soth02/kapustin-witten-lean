import A3CoordinateLocalL4
import A3PhysicalWeakField

noncomputable section
namespace KWA3PhysicalLocalL4
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWRegularityImports
open KWAlignedAugmentedSource KWA1Operator KWA1PullbackJets KWA1BackgroundGlobal
open KWA2AlignedQuadratic KWA2CoreL4 KWA3EnergyCarrier KWA3UnweightBounds
open KWA3CoordinateLocalL4 KWA3PhysicalWeakField KWA3PhysicalJetRows
open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

/-- The actual full 24-component one-form pullback is continuous as a
finite coefficient map in the physical point. -/
theorem inverse_stateMap_continuous (H : Point → Point)
    (hH : ContDiff ℝ (∞ : WithTop ℕ∞) H) :
    Continuous (fun p => stateMap (jacobian H p)) := by
  apply continuous_clm_apply.mpr
  intro v
  change Continuous (fun p => statePull (jacobian H p) v)
  apply Continuous.prodMk
  all_goals
    apply continuous_pi; intro i
    apply continuous_pi; intro k
    apply continuous_finset_sum; intro j _
    exact (jacobian_entry_continuous H hH j i).mul continuous_const

/-- The actual physical carrier field is the inverse Jacobian acting on
its aligned unweighted value, including all one-form components. -/
theorem physicalField_value (d : Data) (s : Amplitude) (nu : ℝ)
    (X : EnergyCarrier nu) (p : Point) :
    correctionValue (physicalField d s nu X) p =
      stateMap (jacobian (Function.invFun (alignment d s)) p)
        (correctionValue (unweightedField nu X) (Function.invFun (alignment d s) p)) := rfl

/-- The finite fourth-power transport constant precedes every carrier and
weight. It depends on the fixed geometry and compact set, not on the field.
This is a local bound, not a uniform amplitude or boundary-height estimate. -/
theorem physicalField_fourth_power_bound (d : Data) (s : Amplitude)
    (hg : ValidGeometry d s) (K : Set Point) (hK : IsCompact K) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ nu : ℝ, ∀ X : EnergyCarrier nu,
      (∫⁻ p in K, ‖correctionValue (physicalField d s nu X) p‖ₑ ^ (4 : ℕ)
        ∂halfSpaceMeasure) ≤
      C * ∫⁻ q, ‖correctionValue (unweightedField nu X) q‖ₑ ^ (4 : ℕ) ∂halfSpaceMeasure := by
  obtain ⟨C,hC,hb⟩ := compact_row_integral_bound d s hg K hK
    (fun p => stateMap (jacobian (Function.invFun (alignment d s)) p))
    (inverse_stateMap_continuous _ hg.2.2.2.2.2.1)
  exact ⟨C,hC,fun nu X => hb (correctionValue (unweightedField nu X))⟩

/-- Actual vector-valued local L4 membership for the physical weak field.
Only geometry, nonnegative weight, and membership in the original carrier
are consumed; there is no inverse or regularity import. -/
theorem physicalField_local_memLp (d : Data) (s : Amplitude)
    (hg : ValidGeometry d s) (nu : ℝ) (hnu : 0 ≤ nu) (X : EnergyCarrier nu)
    (K : Set Point) (hK : IsCompact K) :
    MemLp (correctionValue (physicalField d s nu X)) 4 (halfSpaceMeasure.restrict K) :=
  compact_row_memLp d s hg K hK
    (fun p => stateMap (jacobian (Function.invFun (alignment d s)) p))
    (inverse_stateMap_continuous _ hg.2.2.2.2.2.1)
    (correctionValue (unweightedField nu X)) (unweighted_value_memLp nu hnu X)

end KWA3PhysicalLocalL4
