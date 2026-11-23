import P8ActualSobolev

noncomputable section
namespace KWP8ActualSobolev
open KWTargetPerturbation KWTargetEnergy KWTargetApproximation KWRegularityImports
open KWA3EnergyCarrier KWA3PhysicalWeakField KWNonlinearWeakTests
open KWScalarWeakSobolev MeasureTheory Set
open scoped ENNReal

theorem physicalP8Scalar_support (d : Data) (s : Amplitude) (nu : ℝ)
    (X : EnergyCarrier nu) (eta : Point → ℝ) (L : ℝ) :
    Function.support (physicalP8Scalar d s nu X eta L) ⊆ tsupport eta := by
  intro p hp
  by_contra hn
  exact hp (cutoffScalar_zero_off eta _ _ p hn)

theorem physicalP8ScalarGradient_support (d : Data) (s : Amplitude) (nu : ℝ)
    (hnu : 0 ≤ nu) (X : EnergyCarrier nu) (eta : Point → ℝ) (he : scalarTest eta)
    (L : ℝ) (i : Fin 4) :
    Function.support (physicalP8ScalarGradient d s nu hnu X eta L i) ⊆ tsupport eta := by
  intro p hp
  by_contra hn
  exact hp (cutoffScalarGradient_zero_off eta he.1 _ _ _ _ i p hn)

theorem physical_p8_scalar_norm_restrict (d : Data) (s : Amplitude) (nu : ℝ)
    (X : EnergyCarrier nu) (eta : Point → ℝ) (he : scalarTest eta) (L : ℝ) :
    eLpNorm (physicalP8Scalar d s nu X eta L) 4
      (halfSpaceMeasure.restrict (tsupport eta)) =
        eLpNorm (physicalP8Scalar d s nu X eta L) 4 volume := by
  rw [show halfSpaceMeasure.restrict (tsupport eta) = volume.restrict (tsupport eta) from
    Measure.restrict_restrict_of_subset he.2.2]
  exact eLpNorm_restrict_eq_of_support_subset (physicalP8Scalar_support d s nu X eta L)

/-- The gradient energy is supported in the same compact interior set as
the weak Clifford test. Its local and whole-space integrals are exactly equal. -/
theorem physical_p8_scalar_gradient_integral_restrict
    (d : Data) (s : Amplitude) (nu : ℝ) (hnu : 0 ≤ nu) (X : EnergyCarrier nu)
    (eta : Point → ℝ) (he : scalarTest eta) (L : ℝ) :
    (∫ p, ∑ i : Fin 4, (physicalP8ScalarGradient d s nu hnu X eta L i p) ^ 2
      ∂halfSpaceMeasure.restrict (tsupport eta)) =
        ∫ p, ∑ i : Fin 4, (physicalP8ScalarGradient d s nu hnu X eta L i p) ^ 2 := by
  rw [show halfSpaceMeasure.restrict (tsupport eta) = volume.restrict (tsupport eta) from
    Measure.restrict_restrict_of_subset he.2.2]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro p hp
  have hi i : physicalP8ScalarGradient d s nu hnu X eta L i p = 0 :=
    cutoffScalarGradient_zero_off eta he.1 _ _ _ _ i p hp
  simp only [hi, zero_pow (by decide : (2 : ℕ) ≠ 0), Finset.sum_const_zero]

/-- Global scalar norm, compact physical gradient energy: the two sides now
match the domain of the actual Clifford energy and force Holder estimate. -/
theorem physical_p8_scalar_sobolev_local_energy
    (d : Data) (s : Amplitude) (hg : ValidGeometry d s)
    (nu : ℝ) (hnu : 0 ≤ nu) (X : EnergyCarrier nu)
    (eta : Point → ℝ) (he : scalarTest eta) (L : ℝ) (hL : 0 < L) :
    MemLp (physicalP8Scalar d s nu X eta L) 4 volume ∧
      (eLpNorm (physicalP8Scalar d s nu X eta L) 4 volume).toReal ^ 2 ≤
        sobolevEnergyC * ∫ p, ∑ i : Fin 4,
          (physicalP8ScalarGradient d s nu hnu X eta L i p) ^ 2
            ∂halfSpaceMeasure.restrict (tsupport eta) := by
  rw [physical_p8_scalar_gradient_integral_restrict d s nu hnu X eta he L]
  exact physical_p8_scalar_sobolev d s hg nu hnu X eta he L hL

end KWP8ActualSobolev
