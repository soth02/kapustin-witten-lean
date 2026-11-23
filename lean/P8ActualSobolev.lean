import P8NonlinearWeakTestsGlobal
import ScalarEnergySobolev

noncomputable section
namespace KWP8ActualSobolev
open KWTargetPerturbation KWTargetEnergy KWTargetApproximation KWRegularityImports
open KWA3EnergyCarrier KWA3PhysicalWeakField KWA3CoreIBP KWWeakClifford
open KWNonlinearWeakTests KWP8Truncation KWScalarWeakSobolev MeasureTheory Set
open scoped ENNReal

def physicalP8Scalar (d : Data) (s : Amplitude) (nu : ℝ) (X : EnergyCarrier nu)
    (eta : Point → ℝ) (L : ℝ) : Point → ℝ :=
  cutoffScalar eta (H L) (fieldVector (physicalField d s nu X))

def physicalP8ScalarGradient (d : Data) (s : Amplitude) (nu : ℝ) (hnu : 0 ≤ nu)
    (X : EnergyCarrier nu) (eta : Point → ℝ) (L : ℝ) : Fin 4 → Point → ℝ :=
  cutoffScalarGradient eta (H L) (dH L) (fieldVector (physicalField d s nu X))
    (fun i p => weakGradient (physicalWeakDerivative d s nu hnu X) p i)

/-- The actual original energy carrier supplies every approximation premise
of the weak scalar Sobolev theorem. No PDE, regularity supplier, or energy
estimate is needed for this fixed-L functional-analytic conclusion. -/
theorem physical_p8_scalar_sobolev
    (d : Data) (s : Amplitude) (hg : ValidGeometry d s)
    (nu : ℝ) (hnu : 0 ≤ nu) (X : EnergyCarrier nu)
    (eta : Point → ℝ) (he : scalarTest eta) (L : ℝ) (hL : 0 < L) :
    MemLp (physicalP8Scalar d s nu X eta L) 4 volume ∧
      (eLpNorm (physicalP8Scalar d s nu X eta L) 4 volume).toReal ^ 2 ≤
        sobolevEnergyC * ∫ p, ∑ i : Fin 4,
          (physicalP8ScalarGradient d s nu hnu X eta L i p) ^ 2 := by
  obtain ⟨w, _, hw⟩ := physical_p8_global_test_sequences d s hg nu hnu X
  obtain ⟨ns, _, ht⟩ := hw eta he
  have hp := ht L hL
  have hs := scalar_weak_sobolev
    (physicalP8Scalar d s nu X eta L) (physicalP8ScalarGradient d s nu hnu X eta L)
    (fun n => cutoffScalar eta (H L) (fieldVector (w (ns n))))
    (fun n => (hp.scalar_test n).1) (fun n => (hp.scalar_test n).2.1)
    hp.scalar_ae
    (fun n i => (hp.scalar_derivatives i).sequence_memLp n)
    (fun i => (hp.scalar_derivatives i).limit_memLp)
    (fun i => (hp.scalar_derivatives i).error_tendsto)
  exact scalar_energy_sobolev _ _ hp.scalar_values.limit_memLp.1
    (fun i => (hp.scalar_derivatives i).limit_memLp) hs

end KWP8ActualSobolev
