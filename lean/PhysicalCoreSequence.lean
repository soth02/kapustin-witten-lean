import A3PhysicalWeakField

noncomputable section
namespace KWPhysicalCoreSequence
open KWTargetPerturbation KWTargetEnergy KWTargetApproximation KWRegularityImports
open KWA2CoreSobolev KWA3EnergyCarrier KWA3LocalWeakLimit KWA1Operator
open KWA3PhysicalWeakField KWA3PhysicalJetRows KWA3UnweightedSequence
open KWA3UnweightedWeakField KWA3InverseCore KWA3CoreIBP Filter
open scoped Topology

/-- One genuine physical core sequence simultaneously approximates every
value and every weak derivative. The approximants are not asserted to solve
the field equation. ValidGeometry supplies their inverse-coordinate smoothness. -/
theorem physical_core_sequence (d : Data) (s : Amplitude) (hg : ValidGeometry d s)
    (nu : ℝ) (hnu : 0 ≤ nu) (X : EnergyCarrier nu) :
    ∃ w : ℕ → Correction, (∀ n, Core (w n)) ∧
      (∀ a, LocalL2Limit (fun n p => coefficient (w n) p a)
        (fun p => coefficient (physicalField d s nu X) p a)) ∧
      (∀ i a, LocalL2Limit
        (fun n p => D (fun q => coefficient (w n) q a) i p)
        (fun p => physicalWeakDerivative d s nu hnu X p i a)) := by
  obtain ⟨u, hu, hj, _⟩ := unweighted_core_sequence nu hnu X
  refine ⟨fun n => inverseCorrection d s (u n),
    fun n => inverseCorrection_core d s hg (u n) (hu n), ?_, ?_⟩
  · intro a
    exact localL2Limit_congr
      (row_local_limit d s hg _ (physicalValueRow_continuous _ hg.2.2.2.2.2.1 a) _ _ hj)
      (fun n => physical_core_value_row_ae d s hg (u n) (hu n) a)
      (physical_value_row_ae d s hg nu hnu X a)
  · intro i a
    exact localL2Limit_congr
      (row_local_limit d s hg _ (physicalDerivativeRow_continuous _ hg.2.2.2.2.2.1 i a) _ _ hj)
      (fun n => physical_core_derivative_row_ae d s hg (u n) (hu n) i a)
      (Eventually.of_forall (fun _ => rfl))

end KWPhysicalCoreSequence
