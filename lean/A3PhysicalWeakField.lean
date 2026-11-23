import A3LocalWeakLimit
import A3CoordinateLocalL2
import A3PhysicalJetRows
import A3UnweightedSequence

noncomputable section
namespace KWA3PhysicalWeakField
open KWTargetPerturbation KWTargetEnergy KWTargetApproximation KWRegularityImports
open KWA2CoreSobolev
open KWA3EnergyCarrier KWA1Operator KWA3WeakProduct KWA3LocalWeakLimit
open KWA3CoordinateLocalL2 KWA3PhysicalJetRows KWA3UnweightedSequence
open KWA3UnweightBounds KWA3UnweightedWeakField KWA3WeakCoordinateMeasure
open KWA3CoreIBP KWA3InverseCore KWCoreEnergyFinite MeasureTheory Set Filter
open scoped Topology

def physicalField (d : Data) (s : Amplitude) (nu : ℝ) (X : EnergyCarrier nu) : Correction :=
  inverseCorrection d s (unweightedField nu X)

/-- Actual inverse-coordinate derivative candidate. Both Jacobian factors
and the derivative of the Jacobian are in the proved physical derivative row. -/
def physicalWeakDerivative (d : Data) (s : Amplitude) (nu : ℝ) (hnu : 0 ≤ nu)
    (X : EnergyCarrier nu) (p : Point) (i : Fin 4) (a : Slot) : ℝ :=
  physicalDerivativeRow (Function.invFun (alignment d s)) p i a
    (unweightedJetL2 nu hnu X.val (Function.invFun (alignment d s) p))

theorem row_local_limit (d : Data) (s : Amplitude) (hg : ValidGeometry d s)
    (a : Point → JetValue →L[ℝ] ℝ) (ha : Continuous a)
    (u : ℕ → JetL2) (v : JetL2) (ht : Tendsto u atTop (𝓝 v)) :
    LocalL2Limit (fun n p => a p (u n (Function.invFun (alignment d s) p)))
      (fun p => a p (v (Function.invFun (alignment d s) p))) :=
  fun K hK _ => compact_row_toLp_tendsto d s hg K hK a ha u v ht

theorem physical_value_row_ae (d : Data) (s : Amplitude) (hg : ValidGeometry d s)
    (nu : ℝ) (hnu : 0 ≤ nu) (X : EnergyCarrier nu) (a : Slot) :
    (fun p => physicalValueRow (Function.invFun (alignment d s)) p a
      (unweightedJetL2 nu hnu X.val (Function.invFun (alignment d s) p))) =ᵐ[halfSpaceMeasure]
      (fun p => coefficient (physicalField d s nu X) p a) := by
  have hh := (inverse_alignment_nonsingular d s hg).ae (unweighted_hardy nu hnu X)
  filter_upwards [hh,ae_restrict_mem KWA3SmoothCoreTools.halfSpace_open.measurableSet]
    with p hJ hp
  symm
  apply physical_value_of_hardy
  intro b
  have hy : Function.invFun (alignment d s) p 3 ≠ 0 :=
    ne_of_gt (inverse_maps_halfSpace d s hg hp)
  exact ((div_eq_iff hy).mp (hJ b)).trans (mul_comm _ _)

theorem physical_core_value_row_ae (d : Data) (s : Amplitude) (hg : ValidGeometry d s)
    (u : Correction) (hu : Core u) (a : Slot) :
    (fun p => physicalValueRow (Function.invFun (alignment d s)) p a
      (coreRepresentative 0 u hu (Function.invFun (alignment d s) p))) =ᵐ[halfSpaceMeasure]
      (fun p => coefficient (inverseCorrection d s u) p a) := by
  filter_upwards [(inverse_alignment_nonsingular d s hg).ae (coreRepresentative_represents 0 u hu),
    ae_restrict_mem KWA3SmoothCoreTools.halfSpace_open.measurableSet] with p hj hp
  rw [hj]
  exact (inverse_value_core_row d s hg u p hp a).symm

theorem physical_core_derivative_row_ae (d : Data) (s : Amplitude) (hg : ValidGeometry d s)
    (u : Correction) (hu : Core u) (i : Fin 4) (a : Slot) :
    (fun p => physicalDerivativeRow (Function.invFun (alignment d s)) p i a
      (coreRepresentative 0 u hu (Function.invFun (alignment d s) p))) =ᵐ[halfSpaceMeasure]
      (fun p => D (fun q => coefficient (inverseCorrection d s u) q a) i p) := by
  filter_upwards [(inverse_alignment_nonsingular d s hg).ae (coreRepresentative_represents 0 u hu),
    ae_restrict_mem KWA3SmoothCoreTools.halfSpace_open.measurableSet] with p hj hp
  rw [hj]
  exact (inverse_derivative_core_row d s hg u hu p hp i a).symm

/-- The weak coordinate chain rule for the actual original carrier.
Strong local L2 convergence of the genuine pulled core fields passes their
physical IBP. No physical derivative or REG assumption is supplied. -/
theorem physicalField_weak_derivatives (d : Data) (s : Amplitude) (hg : ValidGeometry d s)
    (nu : ℝ) (hnu : 0 ≤ nu) (X : EnergyCarrier nu) :
    HasWeakDerivatives (physicalField d s nu X) (physicalWeakDerivative d s nu hnu X) := by
  obtain ⟨u,hu,hj,_⟩ := unweighted_core_sequence nu hnu X
  apply correction_weak_of_local_limits (fun n => inverseCorrection d s (u n))
  · intro a
    apply localL2Limit_congr
      (row_local_limit d s hg _ (physicalValueRow_continuous _ hg.2.2.2.2.2.1 a) _ _ hj)
      (fun n => physical_core_value_row_ae d s hg (u n) (hu n) a)
      (physical_value_row_ae d s hg nu hnu X a)
  · intro i a
    apply localL2Limit_congr
      (row_local_limit d s hg _ (physicalDerivativeRow_continuous _ hg.2.2.2.2.2.1 i a) _ _ hj)
      (fun n => physical_core_derivative_row_ae d s hg (u n) (hu n) i a)
    exact Eventually.of_forall (fun _ => rfl)
  · intro n f hf i a
    exact inverseCorrection_IBP d s hg (u n) (hu n) f hf i a

/-- Local L2 membership of every actual physical derivative follows from
the same compact coefficient bound, including neighborhoods of every
interior point. This says nothing about singular boundary regularity. -/
theorem physical_derivative_local_memLp (d : Data) (s : Amplitude) (hg : ValidGeometry d s)
    (nu : ℝ) (hnu : 0 ≤ nu) (X : EnergyCarrier nu)
    (K : Set Point) (hK : IsCompact K) (i : Fin 4) (a : Slot) :
    MemLp (fun p => physicalWeakDerivative d s nu hnu X p i a) 2 (halfSpaceMeasure.restrict K) :=
  compact_row_memLp d s hg K hK _ (physicalDerivativeRow_continuous _ hg.2.2.2.2.2.1 i a)
    _ (Lp.memLp (unweightedJetL2 nu hnu X.val))

theorem physical_value_local_memLp (d : Data) (s : Amplitude) (hg : ValidGeometry d s)
    (nu : ℝ) (hnu : 0 ≤ nu) (X : EnergyCarrier nu)
    (K : Set Point) (hK : IsCompact K) (a : Slot) :
    MemLp (fun p => coefficient (physicalField d s nu X) p a) 2 (halfSpaceMeasure.restrict K) := by
  have hm := compact_row_memLp d s hg K hK _
    (physicalValueRow_continuous _ hg.2.2.2.2.2.1 a)
    _ (Lp.memLp (unweightedJetL2 nu hnu X.val))
  exact (memLp_congr_ae (ae_restrict_of_ae (s := K) (physical_value_row_ae d s hg nu hnu X a))).mp hm

/-- Concrete physical local weak regularity for every original carrier.
No equation, smoothness, inverse operator or boundary conclusion is asserted. -/
theorem carrier_has_physical_weak_field (d : Data) (s : Amplitude) (hg : ValidGeometry d s)
    (nu : ℝ) (hnu : 0 ≤ nu) (X : EnergyCarrier nu) :
    ∃ v : Correction, ∃ dv : Point → Fin 4 → Slot → ℝ,
      v = inverseCorrection d s (unweightedField nu X) ∧
      HasWeakDerivatives v dv ∧
      (∀ K : Set Point, IsCompact K → ∀ a : Slot,
        MemLp (fun p => coefficient v p a) 2 (halfSpaceMeasure.restrict K)) ∧
      (∀ K : Set Point, IsCompact K → ∀ i a,
        MemLp (fun p => dv p i a) 2 (halfSpaceMeasure.restrict K)) :=
  ⟨physicalField d s nu X,physicalWeakDerivative d s nu hnu X,rfl,
    physicalField_weak_derivatives d s hg nu hnu X,
    fun K hK a => physical_value_local_memLp d s hg nu hnu X K hK a,
    fun K hK i a => physical_derivative_local_memLp d s hg nu hnu X K hK i a⟩

end KWA3PhysicalWeakField
