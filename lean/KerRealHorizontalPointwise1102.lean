import KerRealLiteralPrimitiveSmooth1100
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWE3HExt146 KWTargetApproximation MeasureTheory Filter Set
open scoped ContDiff ENNReal Topology RealInnerProductSpace
namespace KerRealHorizontalPointwise1102

/-- Evaluation of `pairDerivative` at coordinate direction `j : Fin 3`, spatial point `z`,
and pair component `k : Fin 2`. -/
lemma pairDerivative_apply1102 (ψ : SpatialPoint → PairValue) (j : Fin 3)
    (z : SpatialPoint) (k : Fin 2) :
    pairDerivative ψ j z k = spatialCoordDeriv (fun q => ψ q k) z j :=
  rfl

/-- On `spatialH`, `spatialCoordDeriv` of a `C^∞` scalar function equals its Fréchet derivative
along `Pi.single j 1` (`KerRealDefectVerticalConstancy1014.scd_eq_fderiv1014`). -/
lemma scd_eq_fderiv1102 (G : SpatialPoint → ℝ)
    (hG : ContDiffOn ℝ (∞ : WithTop ℕ∞) G spatialH) (z : SpatialPoint) (hz : z ∈ spatialH)
    (j : Fin 3) :
    spatialCoordDeriv G z j = fderiv ℝ G z (Pi.single j 1) :=
  KerRealDefectVerticalConstancy1014.scd_eq_fderiv1014 G hG z hz j

/-- Continuity on `spatialH` of `spatialCoordDeriv G · j` for `G` smooth on `spatialH`,
proven via `scd_eq_fderiv1014`. -/
lemma scd_continuousOn1102 (G : SpatialPoint → ℝ)
    (hG : ContDiffOn ℝ (∞ : WithTop ℕ∞) G spatialH) (j : Fin 3) :
    ContinuousOn (fun z => spatialCoordDeriv G z j) spatialH :=
  KerRealDefectVerticalConstancy1014.scd_continuousOn1014 G hG j

/-- Coordinate-update `HasDerivAt` for any `G` smooth on `spatialH`. -/
lemma coord_update_hasDerivAt1102 (G : SpatialPoint → ℝ)
    (hG : ContDiffOn ℝ (∞ : WithTop ℕ∞) G spatialH) (z : SpatialPoint) (hz : z ∈ spatialH)
    (j : Fin 3) :
    HasDerivAt (fun t => G (Function.update z j t)) (spatialCoordDeriv G z j) (z j) :=
  KerRealOddFourCurrent902.coord_hasDeriv G hG z hz j

/-- One-axis integration by parts on `spatialMeasure` for any scalar function `G` smooth on
`spatialH`, instantiating `KerRealWeakPoisson1019.ibp_axis1019`. -/
theorem ibp_contDiffOn1102 (G : SpatialPoint → ℝ)
    (hG : ContDiffOn ℝ (∞ : WithTop ℕ∞) G spatialH) (j : Fin 3)
    (φ : SpatialPoint → ℝ) (hφ : ContDiff ℝ (∞ : WithTop ℕ∞) φ)
    (hφc : HasCompactSupport φ) (hφH : tsupport φ ⊆ spatialH) :
    (∫ z, G z * spatialCoordDeriv φ z j ∂spatialMeasure) =
      -∫ z, spatialCoordDeriv G z j * φ z ∂spatialMeasure :=
  KerRealWeakPoisson1019.ibp_axis1019 G (fun z => spatialCoordDeriv G z j) φ j
    hG.continuousOn
    (scd_continuousOn1102 G hG j)
    (fun z hz => coord_update_hasDerivAt1102 G hG z hz j)
    hφ hφc hφH

/-- Componentwise integration by parts for the literal primitive `psi d f` along coordinate axis `j`
on `spatialMeasure`, derived from R3 (`psi_component_contDiffOn1100`) and `ibp_axis1019`. -/
theorem ibp_psi_component1102 (d : Data) (hs : KWMinimumTarget.ScalarData d)
    (f : Field) (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (hE : Integrable (fun z => KWA3SliceEnergy.spatialDensity (decode (proj 3 f)) z) spatialMeasure)
    (hker : ∀ z ∈ spatialH, Hpt d (decode (proj 3 f)) z = 0)
    (k : Fin 2) (j : Fin 3)
    (φ : SpatialPoint → ℝ) (hφ : ContDiff ℝ (∞ : WithTop ℕ∞) φ)
    (hφc : HasCompactSupport φ) (hφH : tsupport φ ⊆ spatialH) :
    (∫ z, psi d f z k * spatialCoordDeriv φ z j ∂spatialMeasure) =
      -∫ z, pairDerivative (psi d f) j z k * φ z ∂spatialMeasure :=
  ibp_contDiffOn1102 (fun q => psi d f q k)
    (KerRealLiteralPrimitiveSmooth1100.psi_component_contDiffOn1100 d hs f hf hE hker k)
    j φ hφ hφc hφH

/-- Transport of a compact-test pairing from `spatialMeasure` to ambient `volume` using
off-`spatialH` vanishing (`mul_eq_zero_of_not_mem_spatialH1017`). -/
lemma integral_mul_spatialMeasure_eq_volume1102 (H : SpatialPoint → ℝ)
    {φ : SpatialPoint → ℝ} (hφH : tsupport φ ⊆ spatialH) :
    (∫ z, H z * φ z ∂spatialMeasure) = ∫ z, H z * φ z ∂volume :=
  KerRealWeakPoisson1019.integral_spatialMeasure_eq_volume1019 (fun _ hz =>
    KerRealWeakHorizontal1017.mul_eq_zero_of_not_mem_spatialH1017 H hφH hz)

/-- General scalar-pair derivative/IBP/R2 seam on `spatialH`: if both scalar components of
`ψ : SpatialPoint → PairValue` are smooth on `spatialH`, `g0, g1` are continuous on `spatialH`,
and `ψ` satisfies the two weak horizontal equations against all interior compact `C^∞` tests on
`spatialMeasure`, then both pointwise horizontal derivative identities hold at every `z ∈ spatialH`. -/
theorem horizontal_pointwise_of_weak1102 (ψ : SpatialPoint → PairValue)
    (g0 g1 : SpatialPoint → ℝ)
    (hψ0 : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun z => ψ z 0) spatialH)
    (hψ1 : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun z => ψ z 1) spatialH)
    (hg0 : ContinuousOn g0 spatialH)
    (hg1 : ContinuousOn g1 spatialH)
    (hweak : ∀ φ : SpatialPoint → ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ spatialH →
      (∫ z, ψ z 0 * spatialCoordDeriv φ z 0 +
            ψ z 1 * spatialCoordDeriv φ z 1 ∂spatialMeasure) =
        -(∫ z, g0 z * φ z ∂spatialMeasure) ∧
      (∫ z, ψ z 0 * spatialCoordDeriv φ z 1 -
            ψ z 1 * spatialCoordDeriv φ z 0 ∂spatialMeasure) =
        -(∫ z, g1 z * φ z ∂spatialMeasure)) :
    ∀ z ∈ spatialH,
      pairDerivative ψ 0 z 0 + pairDerivative ψ 1 z 1 = g0 z ∧
      pairDerivative ψ 1 z 0 - pairDerivative ψ 0 z 1 = g1 z := by
  let gs0 : SpatialPoint → ℝ := fun z => pairDerivative ψ 0 z 0 + pairDerivative ψ 1 z 1
  let gs1 : SpatialPoint → ℝ := fun z => pairDerivative ψ 1 z 0 - pairDerivative ψ 0 z 1
  have hd00 : ContinuousOn (fun z => pairDerivative ψ 0 z 0) spatialH :=
    scd_continuousOn1102 (fun q => ψ q 0) hψ0 0
  have hd11 : ContinuousOn (fun z => pairDerivative ψ 1 z 1) spatialH :=
    scd_continuousOn1102 (fun q => ψ q 1) hψ1 1
  have hd10 : ContinuousOn (fun z => pairDerivative ψ 1 z 0) spatialH :=
    scd_continuousOn1102 (fun q => ψ q 0) hψ0 1
  have hd01 : ContinuousOn (fun z => pairDerivative ψ 0 z 1) spatialH :=
    scd_continuousOn1102 (fun q => ψ q 1) hψ1 0
  have hgs0 : ContinuousOn gs0 spatialH := hd00.add hd11
  have hgs1 : ContinuousOn gs1 spatialH := hd10.sub hd01
  have hpair : ∀ φ : SpatialPoint → ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ spatialH →
      (∫ z, gs0 z * φ z ∂volume) = (∫ z, g0 z * φ z ∂volume) ∧
      (∫ z, gs1 z * φ z ∂volume) = (∫ z, g1 z * φ z ∂volume) := by
    intro φ hφ hφc hφH
    obtain ⟨hφ0, hφ0c, hφ0H⟩ := KerRealWeakPoisson1019.test_deriv1019 hφ hφc hφH 0
    obtain ⟨hφ1, hφ1c, hφ1H⟩ := KerRealWeakPoisson1019.test_deriv1019 hφ hφc hφH 1
    have hi_lhs00 : Integrable (fun z => ψ z 0 * spatialCoordDeriv φ z 0) spatialMeasure :=
      KerRealWeakPoisson1019.integrable_spatial1019 hψ0.continuousOn hφ0.continuous hφ0c hφ0H
    have hi_lhs11 : Integrable (fun z => ψ z 1 * spatialCoordDeriv φ z 1) spatialMeasure :=
      KerRealWeakPoisson1019.integrable_spatial1019 hψ1.continuousOn hφ1.continuous hφ1c hφ1H
    have hi_lhs01 : Integrable (fun z => ψ z 0 * spatialCoordDeriv φ z 1) spatialMeasure :=
      KerRealWeakPoisson1019.integrable_spatial1019 hψ0.continuousOn hφ1.continuous hφ1c hφ1H
    have hi_lhs10 : Integrable (fun z => ψ z 1 * spatialCoordDeriv φ z 0) spatialMeasure :=
      KerRealWeakPoisson1019.integrable_spatial1019 hψ1.continuousOn hφ0.continuous hφ0c hφ0H
    have hi_d00 : Integrable (fun z => pairDerivative ψ 0 z 0 * φ z) spatialMeasure :=
      KerRealWeakPoisson1019.integrable_spatial1019 hd00 hφ.continuous hφc hφH
    have hi_d11 : Integrable (fun z => pairDerivative ψ 1 z 1 * φ z) spatialMeasure :=
      KerRealWeakPoisson1019.integrable_spatial1019 hd11 hφ.continuous hφc hφH
    have hi_d10 : Integrable (fun z => pairDerivative ψ 1 z 0 * φ z) spatialMeasure :=
      KerRealWeakPoisson1019.integrable_spatial1019 hd10 hφ.continuous hφc hφH
    have hi_d01 : Integrable (fun z => pairDerivative ψ 0 z 1 * φ z) spatialMeasure :=
      KerRealWeakPoisson1019.integrable_spatial1019 hd01 hφ.continuous hφc hφH
    have hibp00 : (∫ z, ψ z 0 * spatialCoordDeriv φ z 0 ∂spatialMeasure) =
        -∫ z, pairDerivative ψ 0 z 0 * φ z ∂spatialMeasure :=
      ibp_contDiffOn1102 (fun q => ψ q 0) hψ0 0 φ hφ hφc hφH
    have hibp11 : (∫ z, ψ z 1 * spatialCoordDeriv φ z 1 ∂spatialMeasure) =
        -∫ z, pairDerivative ψ 1 z 1 * φ z ∂spatialMeasure :=
      ibp_contDiffOn1102 (fun q => ψ q 1) hψ1 1 φ hφ hφc hφH
    have hibp01 : (∫ z, ψ z 0 * spatialCoordDeriv φ z 1 ∂spatialMeasure) =
        -∫ z, pairDerivative ψ 1 z 0 * φ z ∂spatialMeasure :=
      ibp_contDiffOn1102 (fun q => ψ q 0) hψ0 1 φ hφ hφc hφH
    have hibp10 : (∫ z, ψ z 1 * spatialCoordDeriv φ z 0 ∂spatialMeasure) =
        -∫ z, pairDerivative ψ 0 z 1 * φ z ∂spatialMeasure :=
      ibp_contDiffOn1102 (fun q => ψ q 1) hψ1 0 φ hφ hφc hφH
    have hsplit_lhs0 :
        (∫ z, ψ z 0 * spatialCoordDeriv φ z 0 +
              ψ z 1 * spatialCoordDeriv φ z 1 ∂spatialMeasure) =
          (∫ z, ψ z 0 * spatialCoordDeriv φ z 0 ∂spatialMeasure) +
            ∫ z, ψ z 1 * spatialCoordDeriv φ z 1 ∂spatialMeasure :=
      integral_add hi_lhs00 hi_lhs11
    have hsplit_lhs1 :
        (∫ z, ψ z 0 * spatialCoordDeriv φ z 1 -
              ψ z 1 * spatialCoordDeriv φ z 0 ∂spatialMeasure) =
          (∫ z, ψ z 0 * spatialCoordDeriv φ z 1 ∂spatialMeasure) -
            ∫ z, ψ z 1 * spatialCoordDeriv φ z 0 ∂spatialMeasure :=
      integral_sub hi_lhs01 hi_lhs10
    have hsplit_gs0 :
        (∫ z, gs0 z * φ z ∂spatialMeasure) =
          (∫ z, pairDerivative ψ 0 z 0 * φ z ∂spatialMeasure) +
            ∫ z, pairDerivative ψ 1 z 1 * φ z ∂spatialMeasure := by
      have hfun0 : (fun z => gs0 z * φ z) =
          fun z => pairDerivative ψ 0 z 0 * φ z + pairDerivative ψ 1 z 1 * φ z := by
        funext z
        exact add_mul (pairDerivative ψ 0 z 0) (pairDerivative ψ 1 z 1) (φ z)
      rw [hfun0]
      exact integral_add hi_d00 hi_d11
    have hsplit_gs1 :
        (∫ z, gs1 z * φ z ∂spatialMeasure) =
          (∫ z, pairDerivative ψ 1 z 0 * φ z ∂spatialMeasure) -
            ∫ z, pairDerivative ψ 0 z 1 * φ z ∂spatialMeasure := by
      have hfun1 : (fun z => gs1 z * φ z) =
          fun z => pairDerivative ψ 1 z 0 * φ z - pairDerivative ψ 0 z 1 * φ z := by
        funext z
        exact sub_mul (pairDerivative ψ 1 z 0) (pairDerivative ψ 0 z 1) (φ z)
      rw [hfun1]
      exact integral_sub hi_d10 hi_d01
    have hw := hweak φ hφ hφc hφH
    have hsm0 : (∫ z, gs0 z * φ z ∂spatialMeasure) = ∫ z, g0 z * φ z ∂spatialMeasure := by
      linarith [hw.1, hsplit_lhs0, hibp00, hibp11, hsplit_gs0]
    have hsm1 : (∫ z, gs1 z * φ z ∂spatialMeasure) = ∫ z, g1 z * φ z ∂spatialMeasure := by
      linarith [hw.2, hsplit_lhs1, hibp01, hibp10, hsplit_gs1]
    exact ⟨(integral_mul_spatialMeasure_eq_volume1102 gs0 hφH).symm.trans
        (hsm0.trans (integral_mul_spatialMeasure_eq_volume1102 g0 hφH)),
      (integral_mul_spatialMeasure_eq_volume1102 gs1 hφH).symm.trans
        (hsm1.trans (integral_mul_spatialMeasure_eq_volume1102 g1 hφH))⟩
  have heq0 : ∀ z ∈ spatialH, gs0 z = g0 z :=
    KerRealContinuousRepresentative1019.continuous_representative_identification908
      spatialH KerRealOddFourCurrent902.spatialH_open g0 gs0 hg0 hgs0
      (fun φ hφ hφc hφH => (hpair φ hφ hφc hφH).1)
  have heq1 : ∀ z ∈ spatialH, gs1 z = g1 z :=
    KerRealContinuousRepresentative1019.continuous_representative_identification908
      spatialH KerRealOddFourCurrent902.spatialH_open g1 gs1 hg1 hgs1
      (fun φ hφ hφc hφH => (hpair φ hφ hφc hφH).2)
  intro z hz
  exact ⟨heq0 z hz, heq1 z hz⟩

theorem horizontal_pointwise908 (d : Data) (hs : KWMinimumTarget.ScalarData d)
    (f : Field) (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (hE : Integrable (fun z => KWA3SliceEnergy.spatialDensity (decode (proj 3 f)) z) spatialMeasure)
    (hker : ∀ z ∈ spatialH, Hpt d (decode (proj 3 f)) z = 0) :
    ∀ z ∈ spatialH,
      pairDerivative (psi d f) 0 z 0 + pairDerivative (psi d f) 1 z 1 = weight d z*co 3 0 f z ∧
      pairDerivative (psi d f) 1 z 0 - pairDerivative (psi d f) 0 z 1 = weight d z*co 3 1 f z :=
  horizontal_pointwise_of_weak1102 (psi d f)
    (fun z => weight d z * co 3 0 f z)
    (fun z => weight d z * co 3 1 f z)
    (KerRealLiteralPrimitiveSmooth1100.psi_component_contDiffOn1100 d hs f hf hE hker 0)
    (KerRealLiteralPrimitiveSmooth1100.psi_component_contDiffOn1100 d hs f hf hE hker 1)
    (KerRealLiteralPrimitiveSmooth1100.wco_contDiffOn1100 d hs f hf 0).continuousOn
    (KerRealLiteralPrimitiveSmooth1100.wco_contDiffOn1100 d hs f hf 1).continuousOn
    (KerRealWeakHorizontal1017.weak_horizontal908 d hs f hf hE hker)

end KerRealHorizontalPointwise1102
