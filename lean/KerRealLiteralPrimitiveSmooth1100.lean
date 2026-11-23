import KerRealGlobalWeakPoisson1097
import KerRealContinuousRepresentative1019
import KerRealWeakPoisson1019

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWE3HExt146 KWTargetApproximation MeasureTheory Filter Set
open scoped ContDiff ENNReal Topology RealInnerProductSpace

namespace KerRealLiteralPrimitiveSmooth1100

/-- Smoothness on `spatialH` of the weighted sector-3 coordinate `q ↦ weight d q * co 3 k f q`. -/
lemma wco_contDiffOn1100 (d : Data) (hs : KWMinimumTarget.ScalarData d)
    (f : Field) (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH) (k : ℕ) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun q => weight d q * co 3 k f q) spatialH :=
  KerRealDefectVerticalConstancy1014.wco_contDiffOn1014 d hs f hf k

/-- On the open upper half-space `spatialH`, any `C^∞` scalar function has `C^∞` spatial
coordinate derivatives `spatialCoordDeriv G · j`. -/
theorem scd_contDiffOn1100 (G : SpatialPoint → ℝ)
    (hG : ContDiffOn ℝ (∞ : WithTop ℕ∞) G spatialH) (j : Fin 3) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun z => spatialCoordDeriv G z j) spatialH := by
  have hfderiv : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun z => fderiv ℝ G z) spatialH :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen KerRealOddFourCurrent902.spatialH_open).mp hG).2
  have happly : ContDiffOn ℝ (∞ : WithTop ℕ∞)
      (fun z => fderiv ℝ G z (Pi.single j (1 : ℝ))) spatialH :=
    hfderiv.clm_apply contDiffOn_const
  exact happly.congr (fun z hz =>
    KerRealDefectVerticalConstancy1014.scd_eq_fderiv1014 G hG z hz j)

/-- The first weak Poisson right-hand side `poissonRhs1908 d f` is smooth on `spatialH`. -/
theorem poissonRhs1908_contDiffOn1100 (d : Data) (hs : KWMinimumTarget.ScalarData d)
    (f : Field) (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞)
      (KerRealWeakPoisson1019.poissonRhs1908 d f) spatialH := by
  change ContDiffOn ℝ (∞ : WithTop ℕ∞)
    (fun z =>
      spatialCoordDeriv (fun q => weight d q * co 3 0 f q) z 0 +
        spatialCoordDeriv (fun q => weight d q * co 3 1 f q) z 1 +
        spatialCoordDeriv (fun q => weight d q * co 3 2 f q) z 2)
    spatialH
  exact ((scd_contDiffOn1100 _ (wco_contDiffOn1100 d hs f hf 0) 0).add
    (scd_contDiffOn1100 _ (wco_contDiffOn1100 d hs f hf 1) 1)).add
    (scd_contDiffOn1100 _ (wco_contDiffOn1100 d hs f hf 2) 2)

/-- The second weak Poisson right-hand side `poissonRhs2908 d f` is smooth on `spatialH`. -/
theorem poissonRhs2908_contDiffOn1100 (d : Data) (hs : KWMinimumTarget.ScalarData d)
    (f : Field) (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞)
      (KerRealWeakPoisson1019.poissonRhs2908 d f) spatialH := by
  change ContDiffOn ℝ (∞ : WithTop ℕ∞)
    (fun z =>
      spatialCoordDeriv (fun q => weight d q * co 3 0 f q) z 1 -
        spatialCoordDeriv (fun q => weight d q * co 3 1 f q) z 0 -
        spatialCoordDeriv (fun q => weight d q * co 3 3 f q) z 2)
    spatialH
  exact ((scd_contDiffOn1100 _ (wco_contDiffOn1100 d hs f hf 0) 1).sub
    (scd_contDiffOn1100 _ (wco_contDiffOn1100 d hs f hf 1) 0)).sub
    (scd_contDiffOn1100 _ (wco_contDiffOn1100 d hs f hf 3) 2)

/-- Each component `fun z => psi d f z k` of the literal vertical primitive pair is locally
integrable on `spatialH` with respect to ambient Lebesgue measure `volume`. -/
theorem psi_component_locallyIntegrableOn1100 (d : Data) (hs : KWMinimumTarget.ScalarData d)
    (f : Field) (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (hE : Integrable (fun z => KWA3SliceEnergy.spatialDensity (decode (proj 3 f)) z) spatialMeasure)
    (hker : ∀ z ∈ spatialH, Hpt d (decode (proj 3 f)) z = 0) (k : Fin 2) :
    LocallyIntegrableOn (fun z => psi d f z k) spatialH volume :=
  (KerRealDefectVerticalConstancy1014.psi_component_continuousOn1014
    d hs f hf hE hker k).locallyIntegrableOn
    KerRealOddFourCurrent902.spatialH_open.measurableSet

/-- If `tsupport φ ⊆ spatialH`, then every second spatial coordinate derivative of `φ` vanishes
outside `spatialH`. -/
lemma second_scd_eq_zero_of_not_mem_spatialH1100 {φ : SpatialPoint → ℝ}
    (hφH : tsupport φ ⊆ spatialH) (j : Fin 3) {z : SpatialPoint} (hz : z ∉ spatialH) :
    spatialCoordDeriv (fun q => spatialCoordDeriv φ q j) z j = 0 := by
  have hz1 : z ∉ tsupport (fun q => spatialCoordDeriv φ q j) :=
    fun hmem => hz (hφH (KerRealWeakHorizontal1017.tsupport_spatialCoordDeriv_subset1017 φ j hmem))
  exact KerRealWeakHorizontal1017.spatialCoordDeriv_eq_zero_of_not_mem_tsupport1017
    (fun q => spatialCoordDeriv φ q j) hz1 j

/-- If `tsupport φ ⊆ spatialH`, then `lap908 φ` vanishes outside `spatialH`. -/
lemma lap908_eq_zero_of_not_mem_spatialH1100 {φ : SpatialPoint → ℝ}
    (hφH : tsupport φ ⊆ spatialH) {z : SpatialPoint} (hz : z ∉ spatialH) :
    KerRealWeakPoisson1019.lap908 φ z = 0 :=
  Finset.sum_eq_zero (fun j _ => second_scd_eq_zero_of_not_mem_spatialH1100 hφH j hz)

/-- Ambient-volume reformulation of the weak Poisson system `weak_poisson908` on `spatialH`. -/
theorem weak_poisson_volume1100 (d : Data) (hs : KWMinimumTarget.ScalarData d)
    (f : Field) (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (hE : Integrable (fun z => KWA3SliceEnergy.spatialDensity (decode (proj 3 f)) z) spatialMeasure)
    (hker : ∀ z ∈ spatialH, Hpt d (decode (proj 3 f)) z = 0)
    (φ : SpatialPoint → ℝ) (hφ : ContDiff ℝ (∞ : WithTop ℕ∞) φ)
    (hφc : HasCompactSupport φ) (hφH : tsupport φ ⊆ spatialH) :
    (∫ z, psi d f z 0 * KerRealWeakPoisson1019.lap908 φ z ∂volume) =
      ∫ z, KerRealWeakPoisson1019.poissonRhs1908 d f z * φ z ∂volume ∧
    (∫ z, psi d f z 1 * KerRealWeakPoisson1019.lap908 φ z ∂volume) =
      ∫ z, KerRealWeakPoisson1019.poissonRhs2908 d f z * φ z ∂volume := by
  have hwp := KerRealWeakPoisson1019.weak_poisson908 d hs f hf hE hker φ hφ hφc hφH
  have hlhs0 :
      (∫ z, psi d f z 0 * KerRealWeakPoisson1019.lap908 φ z ∂spatialMeasure) =
        ∫ z, psi d f z 0 * KerRealWeakPoisson1019.lap908 φ z ∂volume := by
    refine KerRealWeakPoisson1019.integral_spatialMeasure_eq_volume1019 (fun z hz => ?_)
    simp [lap908_eq_zero_of_not_mem_spatialH1100 hφH hz]
  have hlhs1 :
      (∫ z, psi d f z 1 * KerRealWeakPoisson1019.lap908 φ z ∂spatialMeasure) =
        ∫ z, psi d f z 1 * KerRealWeakPoisson1019.lap908 φ z ∂volume := by
    refine KerRealWeakPoisson1019.integral_spatialMeasure_eq_volume1019 (fun z hz => ?_)
    simp [lap908_eq_zero_of_not_mem_spatialH1100 hφH hz]
  have hrhs0 :
      (∫ z, KerRealWeakPoisson1019.poissonRhs1908 d f z * φ z ∂spatialMeasure) =
        ∫ z, KerRealWeakPoisson1019.poissonRhs1908 d f z * φ z ∂volume :=
    KerRealWeakPoisson1019.integral_spatialMeasure_eq_volume1019 (fun z hz =>
      KerRealWeakHorizontal1017.mul_eq_zero_of_not_mem_spatialH1017
        (KerRealWeakPoisson1019.poissonRhs1908 d f) hφH hz)
  have hrhs1 :
      (∫ z, KerRealWeakPoisson1019.poissonRhs2908 d f z * φ z ∂spatialMeasure) =
        ∫ z, KerRealWeakPoisson1019.poissonRhs2908 d f z * φ z ∂volume :=
    KerRealWeakPoisson1019.integral_spatialMeasure_eq_volume1019 (fun z hz =>
      KerRealWeakHorizontal1017.mul_eq_zero_of_not_mem_spatialH1017
        (KerRealWeakPoisson1019.poissonRhs2908 d f) hφH hz)
  exact ⟨hlhs0.symm.trans (hwp.1.trans hrhs0), hlhs1.symm.trans (hwp.2.trans hrhs1)⟩

/-- Scalar regularity seam combining `1097` (`weak_poisson_representative1097`) and `1019`
(`continuous_representative_identification908`): any continuous weak solution `g` of `Δg = r` on an
open set `U ⊆ SpatialPoint` with `C^∞` right-hand side `r` is itself `C^∞` on `U`. -/
theorem continuous_weak_poisson_smooth1100
    (U : Set SpatialPoint) (hU : IsOpen U) (g r : SpatialPoint → ℝ)
    (hg_cont : ContinuousOn g U)
    (hr : ContDiffOn ℝ (∞ : WithTop ℕ∞) r U)
    (hweak : ∀ φ : SpatialPoint → ℝ,
      ContDiff ℝ (∞ : WithTop ℕ∞) φ →
      HasCompactSupport φ →
      tsupport φ ⊆ U →
      (∫ z, g z * KerRealWeakPoisson1019.lap908 φ z ∂volume) =
        ∫ z, r z * φ z ∂volume) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) g U := by
  have hg_loc : LocallyIntegrableOn g U volume :=
    hg_cont.locallyIntegrableOn hU.measurableSet
  obtain ⟨gs, hgs_smooth, hgs_pair⟩ :=
    KerRealGlobalWeakPoisson1097.weak_poisson_representative1097
      U hU g r hg_loc hr hweak
  have heq : ∀ z ∈ U, gs z = g z :=
    KerRealContinuousRepresentative1019.continuous_representative_identification908
      U hU g gs hg_cont hgs_smooth.continuousOn hgs_pair
  exact hgs_smooth.congr (fun z hz => (heq z hz).symm)

/-- Each component `fun z => psi d f z k` (`k : Fin 2`) of the literal vertical primitive pair is
smooth on `spatialH`. -/
theorem psi_component_contDiffOn1100 (d : Data) (hs : KWMinimumTarget.ScalarData d)
    (f : Field) (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (hE : Integrable (fun z => KWA3SliceEnergy.spatialDensity (decode (proj 3 f)) z) spatialMeasure)
    (hker : ∀ z ∈ spatialH, Hpt d (decode (proj 3 f)) z = 0) (k : Fin 2) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun z => psi d f z k) spatialH := by
  fin_cases k
  · exact continuous_weak_poisson_smooth1100
      spatialH KerRealOddFourCurrent902.spatialH_open
      (fun z => psi d f z 0) (KerRealWeakPoisson1019.poissonRhs1908 d f)
      (KerRealDefectVerticalConstancy1014.psi_component_continuousOn1014 d hs f hf hE hker 0)
      (poissonRhs1908_contDiffOn1100 d hs f hf)
      (fun φ hφ hφc hφH => (weak_poisson_volume1100 d hs f hf hE hker φ hφ hφc hφH).1)
  · exact continuous_weak_poisson_smooth1100
      spatialH KerRealOddFourCurrent902.spatialH_open
      (fun z => psi d f z 1) (KerRealWeakPoisson1019.poissonRhs2908 d f)
      (KerRealDefectVerticalConstancy1014.psi_component_continuousOn1014 d hs f hf hE hker 1)
      (poissonRhs2908_contDiffOn1100 d hs f hf)
      (fun φ hφ hφc hφH => (weak_poisson_volume1100 d hs f hf hE hker φ hφ hφc hφH).2)

/-- Pointwise decomposition of any `PairValue` vector into the two coordinate basis vectors
`pair 1 0` and `pair 0 1`. -/
lemma pairValue_decomp1100 (v : PairValue) :
    v 0 • pair 1 0 + v 1 • pair 0 1 = v := by
  ext i
  fin_cases i <;> simp [pair]

/-- Smoothness of both scalar components on `spatialH` implies `PairSmooth` for any
`PairValue`-valued map on `SpatialPoint`. -/
theorem pairSmooth_of_components_contDiffOn1100 (ψ : SpatialPoint → PairValue)
    (h0 : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun z => ψ z 0) spatialH)
    (h1 : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun z => ψ z 1) spatialH) :
    PairSmooth ψ := by
  unfold PairSmooth
  have hcomb : ContDiffOn ℝ (∞ : WithTop ℕ∞)
      (fun z => ψ z 0 • pair 1 0 + ψ z 1 • pair 0 1) spatialH :=
    (h0.smul contDiffOn_const).add (h1.smul contDiffOn_const)
  exact hcomb.congr (fun z _ => (pairValue_decomp1100 (ψ z)).symm)

theorem literal_pair_smooth908 (d : Data) (hs : KWMinimumTarget.ScalarData d)
    (f : Field) (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (hE : Integrable (fun z => KWA3SliceEnergy.spatialDensity (decode (proj 3 f)) z) spatialMeasure)
    (hker : ∀ z ∈ spatialH, Hpt d (decode (proj 3 f)) z = 0) :
    PairSmooth (psi d f) :=
  pairSmooth_of_components_contDiffOn1100 (psi d f)
    (psi_component_contDiffOn1100 d hs f hf hE hker 0)
    (psi_component_contDiffOn1100 d hs f hf hE hker 1)

end KerRealLiteralPrimitiveSmooth1100
