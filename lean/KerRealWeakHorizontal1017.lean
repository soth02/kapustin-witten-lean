import KerRealDefectVerticalConstancy1014
import KerRealBottomDefectTests1010
import KerRealVerticalPairingZero1013
import Mathlib.MeasureTheory.Integral.Prod

set_option autoImplicit false

noncomputable section

open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWE3HExt146 KWTargetApproximation MeasureTheory Filter Set
open scoped ContDiff ENNReal Topology RealInnerProductSpace

namespace KerRealWeakHorizontal1017

/-- Definitional reconciliation of `defectTest1908` between the D0 and D1 supplier modules. -/
lemma defectTest1908_d0_eq_d1_1017 (d : Data) (f : Field) (φ : (Fin 2 → ℝ) → ℝ) :
    KerRealDefectVerticalConstancy1014.defectTest1908 d f φ =
      KerRealBottomDefectTests1010.defectTest1908 d f φ :=
  rfl

/-- Definitional reconciliation of `defectTest2908` between the D0 and D1 supplier modules. -/
lemma defectTest2908_d0_eq_d1_1017 (d : Data) (f : Field) (φ : (Fin 2 → ℝ) → ℝ) :
    KerRealDefectVerticalConstancy1014.defectTest2908 d f φ =
      KerRealBottomDefectTests1010.defectTest2908 d f φ :=
  rfl

/-- Combining D0 (`defect_test_vertical908`), D1 (`defect_test_bottom908`), and
D2 (`vertical_pairing_zero908`) yields slicewise horizontal integration by parts at every
height `y > 0` for any smooth compactly supported horizontal test function `φ_slice`. -/
theorem slice_vertical_pairing_zero1017 (d : Data) (hs : KWMinimumTarget.ScalarData d)
    (f : Field) (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (hE : Integrable (fun z => KWA3SliceEnergy.spatialDensity (decode (proj 3 f)) z) spatialMeasure)
    (hker : ∀ z ∈ spatialH, Hpt d (decode (proj 3 f)) z = 0)
    (φ_slice : (Fin 2 → ℝ) → ℝ) (hφ_slice : ContDiff ℝ (∞ : WithTop ℕ∞) φ_slice)
    (hφc_slice : HasCompactSupport φ_slice) {y : ℝ} (hy : 0 < y) :
    (∫ q : Fin 2 → ℝ,
        (psi d f ![q 0, q 1, y] 0 * deriv (fun s => φ_slice ![s, q 1]) (q 0) +
          psi d f ![q 0, q 1, y] 1 * deriv (fun s => φ_slice ![q 0, s]) (q 1))) =
      -(∫ q : Fin 2 → ℝ, weight d ![q 0, q 1, y] * co 3 0 f ![q 0, q 1, y] * φ_slice q) ∧
    (∫ q : Fin 2 → ℝ,
        (psi d f ![q 0, q 1, y] 0 * deriv (fun s => φ_slice ![q 0, s]) (q 1) -
          psi d f ![q 0, q 1, y] 1 * deriv (fun s => φ_slice ![s, q 1]) (q 0))) =
      -(∫ q : Fin 2 → ℝ, weight d ![q 0, q 1, y] * co 3 1 f ![q 0, q 1, y] * φ_slice q) := by
  have hbot := KerRealBottomDefectTests1010.defect_test_bottom908
    d hs f hf hE hker φ_slice hφ_slice hφc_slice
  have hzero1 : KerRealBottomDefectTests1010.defectTest1908 d f φ_slice y = 0 := by
    rw [← defectTest1908_d0_eq_d1_1017]
    exact KerRealVerticalPairingZero1013.vertical_pairing_zero908
      (KerRealDefectVerticalConstancy1014.defectTest1908 d f φ_slice)
      (fun t ht => (KerRealDefectVerticalConstancy1014.defect_test_vertical908
        d hs f hf hE hker φ_slice hφ_slice hφc_slice t ht).1)
      (by simpa [defectTest1908_d0_eq_d1_1017] using hbot.1) y hy
  have hzero2 : KerRealBottomDefectTests1010.defectTest2908 d f φ_slice y = 0 := by
    rw [← defectTest2908_d0_eq_d1_1017]
    exact KerRealVerticalPairingZero1013.vertical_pairing_zero908
      (KerRealDefectVerticalConstancy1014.defectTest2908 d f φ_slice)
      (fun t ht => (KerRealDefectVerticalConstancy1014.defect_test_vertical908
        d hs f hf hE hker φ_slice hφ_slice hφc_slice t ht).2)
      (by simpa [defectTest2908_d0_eq_d1_1017] using hbot.2) y hy
  rw [KerRealBottomDefectTests1010.defectTest1908_eq1010] at hzero1
  rw [KerRealBottomDefectTests1010.defectTest2908_eq1010] at hzero2
  exact ⟨by linarith [hzero1], by linarith [hzero2]⟩

/-- Horizontal slice of a spatial test function `φ : SpatialPoint → ℝ` at vertical height `y`. -/
noncomputable def sliceTest1017 (φ : SpatialPoint → ℝ) (y : ℝ) (q : Fin 2 → ℝ) : ℝ :=
  φ ![q 0, q 1, y]

/-- Horizontal projection `(x, w, y) ↦ (x, w)` from `SpatialPoint` to `Fin 2 → ℝ`. -/
noncomputable def horizProj1017 (z : SpatialPoint) : Fin 2 → ℝ :=
  ![z 0, z 1]

lemma continuous_horizProj1017 : Continuous horizProj1017 := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · simpa [horizProj1017] using (continuous_apply (0 : Fin 3))
  · simpa [horizProj1017] using (continuous_apply (1 : Fin 3))

lemma horizProj_fibre1017 (q : Fin 2 → ℝ) (y : ℝ) :
    horizProj1017 (![q 0, q 1, y] : SpatialPoint) = q := by
  ext i
  fin_cases i <;> rfl

/-- Smoothness of the horizontal slice test `sliceTest1017 φ y`. -/
lemma sliceTest_contDiff1017 {φ : SpatialPoint → ℝ}
    (hφ : ContDiff ℝ (∞ : WithTop ℕ∞) φ) (y : ℝ) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (sliceTest1017 φ y) :=
  hφ.comp (KerRealDefectVerticalConstancy1014.fibre_point_contDiff1014 y)

/-- Compact support of the horizontal slice test `sliceTest1017 φ y`. -/
lemma sliceTest_hasCompactSupport1017 {φ : SpatialPoint → ℝ}
    (hφc : HasCompactSupport φ) (y : ℝ) :
    HasCompactSupport (sliceTest1017 φ y) := by
  rw [HasCompactSupport]
  have hsub : tsupport (sliceTest1017 φ y) ⊆ horizProj1017 '' tsupport φ := by
    have hpre : tsupport (sliceTest1017 φ y) ⊆
        (fun q : Fin 2 → ℝ => (![q 0, q 1, y] : SpatialPoint)) ⁻¹' tsupport φ := by
      refine closure_minimal ?_
        ((isClosed_tsupport φ).preimage
          (KerRealDefectVerticalConstancy1014.fibre_point_contDiff1014 y).continuous)
      intro q hq
      exact subset_tsupport φ hq
    intro q hq
    exact ⟨![q 0, q 1, y], hpre hq, horizProj_fibre1017 q y⟩
  exact IsCompact.of_isClosed_subset
    (hφc.image continuous_horizProj1017) (isClosed_tsupport (sliceTest1017 φ y)) hsub

/-- First horizontal slice derivative of `sliceTest1017 φ y` equals `spatialCoordDeriv φ · 0`. -/
lemma sliceTest_deriv0_eq1017 (φ : SpatialPoint → ℝ) (y : ℝ) (q : Fin 2 → ℝ) :
    deriv (fun s => sliceTest1017 φ y ![s, q 1]) (q 0) =
      spatialCoordDeriv φ ![q 0, q 1, y] 0 := by
  have hfun : (fun s => sliceTest1017 φ y ![s, q 1]) =
      (fun s => φ (Function.update (![q 0, q 1, y] : SpatialPoint) 0 s)) := by
    funext s
    simpa [sliceTest1017] using
      congr_arg φ (KerRealDefectVerticalConstancy1014.update0_fibre1014 q y s)
  rw [hfun]
  rfl

/-- Second horizontal slice derivative of `sliceTest1017 φ y` equals `spatialCoordDeriv φ · 1`. -/
lemma sliceTest_deriv1_eq1017 (φ : SpatialPoint → ℝ) (y : ℝ) (q : Fin 2 → ℝ) :
    deriv (fun s => sliceTest1017 φ y ![q 0, s]) (q 1) =
      spatialCoordDeriv φ ![q 0, q 1, y] 1 := by
  have hfun : (fun s => sliceTest1017 φ y ![q 0, s]) =
      (fun s => φ (Function.update (![q 0, q 1, y] : SpatialPoint) 1 s)) := by
    funext s
    simpa [sliceTest1017] using
      congr_arg φ (KerRealDefectVerticalConstancy1014.update1_fibre1014 q y s)
  rw [hfun]
  rfl

/-- Coordinate derivative of a smooth spatial function equals its Fréchet derivative along
the standard basis vector. -/
lemma spatialCoordDeriv_eq_fderiv1017 {φ : SpatialPoint → ℝ}
    (hφ : ContDiff ℝ (∞ : WithTop ℕ∞) φ) (z : SpatialPoint) (j : Fin 3) :
    spatialCoordDeriv φ z j = fderiv ℝ φ z (Pi.single j 1) := by
  have hdiff : DifferentiableAt ℝ φ z := (hφ.differentiable (by simp)) z
  have hupd : HasDerivAt (fun t : ℝ => Function.update z j t) (Pi.single j (1 : ℝ)) (z j) := by
    rw [hasDerivAt_pi]
    intro i
    by_cases hij : i = j
    · subst hij
      simpa using (hasDerivAt_id (z i))
    · have hconst : (fun t : ℝ => Function.update z j t i) = fun _ => z i := by
        ext t
        exact Function.update_of_ne hij t z
      rw [hconst, Pi.single_eq_of_ne hij]
      exact hasDerivAt_const (z j) (z i)
  have hcomp : HasDerivAt (fun t : ℝ => φ (Function.update z j t))
      (fderiv ℝ φ z (Pi.single j 1)) (z j) := by
    have h1 := HasFDerivAt.comp_hasDerivAt (z j)
      (by simpa [Function.update_eq_self] using hdiff.hasFDerivAt) hupd
    exact h1
  exact hcomp.deriv

/-- Continuity of `spatialCoordDeriv φ · j` for smooth `φ`. -/
lemma continuous_spatialCoordDeriv1017 {φ : SpatialPoint → ℝ}
    (hφ : ContDiff ℝ (∞ : WithTop ℕ∞) φ) (j : Fin 3) :
    Continuous (fun z => spatialCoordDeriv φ z j) := by
  have hfun : (fun z => spatialCoordDeriv φ z j) =
      (fun z => fderiv ℝ φ z (Pi.single j 1)) := by
    ext z
    exact spatialCoordDeriv_eq_fderiv1017 hφ z j
  rw [hfun]
  exact (hφ.continuous_fderiv (by simp)).clm_apply continuous_const

/-- `spatialCoordDeriv φ · j` vanishes outside `tsupport φ`. -/
lemma spatialCoordDeriv_eq_zero_of_not_mem_tsupport1017 (φ : SpatialPoint → ℝ)
    {z : SpatialPoint} (hz : z ∉ tsupport φ) (j : Fin 3) :
    spatialCoordDeriv φ z j = 0 := by
  have hopen : IsOpen (tsupport φ)ᶜ := isOpen_compl_iff.mpr (isClosed_tsupport φ)
  have hcont : Continuous (fun t : ℝ => Function.update z j t) :=
    continuous_const.update j continuous_id
  have hmem : z j ∈ (fun t : ℝ => Function.update z j t) ⁻¹' (tsupport φ)ᶜ := by
    change Function.update z j (z j) ∈ (tsupport φ)ᶜ
    rw [Function.update_eq_self]
    exact hz
  have hev : (fun t : ℝ => φ (Function.update z j t)) =ᶠ[nhds (z j)] 0 := by
    filter_upwards [(hopen.preimage hcont).mem_nhds hmem] with t ht
    exact image_eq_zero_of_nmem_tsupport ht
  simpa [spatialCoordDeriv] using hev.deriv_eq

/-- Topological support of `spatialCoordDeriv φ · j` is contained in `tsupport φ`. -/
lemma tsupport_spatialCoordDeriv_subset1017 (φ : SpatialPoint → ℝ) (j : Fin 3) :
    tsupport (fun z => spatialCoordDeriv φ z j) ⊆ tsupport φ := by
  refine closure_minimal ?_ (isClosed_tsupport φ)
  intro z hz
  by_contra hnot
  exact hz (spatialCoordDeriv_eq_zero_of_not_mem_tsupport1017 φ hnot j)

/-- Compact support of `spatialCoordDeriv φ · j`. -/
lemma hasCompactSupport_spatialCoordDeriv1017 {φ : SpatialPoint → ℝ}
    (hφc : HasCompactSupport φ) (j : Fin 3) :
    HasCompactSupport (fun z => spatialCoordDeriv φ z j) :=
  IsCompact.of_isClosed_subset hφc
    (isClosed_tsupport (fun z => spatialCoordDeriv φ z j))
    (tsupport_spatialCoordDeriv_subset1017 φ j)

/-- The upper half-space `spatialH = {z | 0 < z 2}` is open. -/
lemma isOpen_spatialH1017 : IsOpen spatialH :=
  isOpen_lt continuous_const (continuous_apply 2)

/-- If `G` is continuous on the open upper half-space `spatialH` and `ψ` is continuous on
`SpatialPoint` with compact support contained in `spatialH`, then `G * ψ` is globally continuous on
`SpatialPoint`. -/
lemma continuous_mul_of_tsupport_subset_spatialH1017 {G ψ : SpatialPoint → ℝ}
    (hG : ContinuousOn G spatialH) (hψ : Continuous ψ) (hψH : tsupport ψ ⊆ spatialH) :
    Continuous (fun z => G z * ψ z) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z ∈ spatialH
  · exact (hG.mul hψ.continuousOn).continuousAt (isOpen_spatialH1017.mem_nhds hz)
  · have hz_not : z ∈ (tsupport ψ)ᶜ := fun hmem => hz (hψH hmem)
    have hopen : IsOpen (tsupport ψ)ᶜ := isOpen_compl_iff.mpr (isClosed_tsupport ψ)
    have hev : (fun w => G w * ψ w) =ᶠ[nhds z] 0 := by
      filter_upwards [hopen.mem_nhds hz_not] with w hw
      have hψw : ψ w = 0 := image_eq_zero_of_nmem_tsupport hw
      simp [hψw]
    exact continuousAt_const.congr hev.symm

/-- Global Bochner integrability of `G * ψ` on `SpatialPoint` when `G` is continuous on `spatialH`
and `ψ` is continuous with compact support in `spatialH`. -/
lemma integrable_mul_of_tsupport_subset_spatialH1017 {G ψ : SpatialPoint → ℝ}
    (hG : ContinuousOn G spatialH) (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) (hψH : tsupport ψ ⊆ spatialH) :
    Integrable (fun z => G z * ψ z) volume := by
  have hcont : Continuous (fun z => G z * ψ z) :=
    continuous_mul_of_tsupport_subset_spatialH1017 hG hψ hψH
  have hcomp : HasCompactSupport (fun z => G z * ψ z) := hψc.mul_left
  exact hcont.integrable_of_hasCompactSupport hcomp

/-- Pointwise vanishing outside `spatialH` for `G * ψ` when `tsupport ψ ⊆ spatialH`. -/
lemma mul_eq_zero_of_not_mem_spatialH1017 (G : SpatialPoint → ℝ) {ψ : SpatialPoint → ℝ}
    (hψH : tsupport ψ ⊆ spatialH) {z : SpatialPoint} (hz : z ∉ spatialH) :
    G z * ψ z = 0 := by
  have hz_not : z ∉ tsupport ψ := fun hmem => hz (hψH hmem)
  have hψz : ψ z = 0 := image_eq_zero_of_nmem_tsupport hz_not
  simp [hψz]

/-- Explicit evaluation of `(MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm` on
`(y, q) : ℝ × (Fin 2 → ℝ)`. -/
lemma symm_piFinSuccAbove_apply1017 (y : ℝ) (q : Fin 2 → ℝ) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) (2 : Fin 3)).symm (y, q) =
      (![q 0, q 1, y] : SpatialPoint) := by
  ext j
  fin_cases j <;> rfl

/-- Fubini transport from `spatialMeasure` to iterated vertical-then-horizontal integration for
any globally Bochner-integrable function `F : SpatialPoint → ℝ` vanishing outside `spatialH`. -/
theorem integral_spatialMeasure_eq_iterated1017 {F : SpatialPoint → ℝ}
    (hF : Integrable F volume) (hF_off : ∀ z ∉ spatialH, F z = 0) :
    (∫ z, F z ∂spatialMeasure) =
      ∫ y : ℝ, ∫ q : Fin 2 → ℝ, F ![q 0, q 1, y] := by
  have hsm : (∫ z, F z ∂spatialMeasure) = ∫ z, F z ∂volume := by
    rw [spatialMeasure]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero hF_off
  let e : ℝ × (Fin 2 → ℝ) ≃ᵐ SpatialPoint :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) (2 : Fin 3)).symm
  have he : MeasurePreserving e volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) (2 : Fin 3)).symm
  have hcomp_int : Integrable (fun p : ℝ × (Fin 2 → ℝ) => F (e p)) (volume.prod volume) := by
    change Integrable (F ∘ e) volume
    exact (he.integrable_comp_emb e.measurableEmbedding).mpr hF
  have hcomp_eq : (∫ z, F z ∂volume) = ∫ p : ℝ × (Fin 2 → ℝ), F (e p) ∂(volume.prod volume) := by
    change (∫ z, F z ∂volume) = ∫ p : ℝ × (Fin 2 → ℝ), F (e p) ∂volume
    exact (he.integral_comp e.measurableEmbedding F).symm
  rw [hsm, hcomp_eq, integral_prod _ hcomp_int]
  refine congr_arg (fun g : ℝ → ℝ => ∫ y : ℝ, g y) ?_
  funext y
  refine congr_arg (fun h : (Fin 2 → ℝ) → ℝ => ∫ q : Fin 2 → ℝ, h q) ?_
  funext q
  change F (e (y, q)) = F ![q 0, q 1, y]
  rw [symm_piFinSuccAbove_apply1017]

/-- Pointwise inner horizontal integral identity for all `y : ℝ` (both `y > 0` and `y ≤ 0`). -/
theorem inner_slice_identities1017 (d : Data) (hs : KWMinimumTarget.ScalarData d)
    (f : Field) (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (hE : Integrable (fun z => KWA3SliceEnergy.spatialDensity (decode (proj 3 f)) z) spatialMeasure)
    (hker : ∀ z ∈ spatialH, Hpt d (decode (proj 3 f)) z = 0)
    (φ : SpatialPoint → ℝ) (hφ : ContDiff ℝ (∞ : WithTop ℕ∞) φ)
    (hφc : HasCompactSupport φ) (hφH : tsupport φ ⊆ spatialH) (y : ℝ) :
    (∫ q : Fin 2 → ℝ,
        (psi d f ![q 0, q 1, y] 0 * spatialCoordDeriv φ ![q 0, q 1, y] 0 +
          psi d f ![q 0, q 1, y] 1 * spatialCoordDeriv φ ![q 0, q 1, y] 1)) =
      -(∫ q : Fin 2 → ℝ, weight d ![q 0, q 1, y] * co 3 0 f ![q 0, q 1, y] * φ ![q 0, q 1, y]) ∧
    (∫ q : Fin 2 → ℝ,
        (psi d f ![q 0, q 1, y] 0 * spatialCoordDeriv φ ![q 0, q 1, y] 1 -
          psi d f ![q 0, q 1, y] 1 * spatialCoordDeriv φ ![q 0, q 1, y] 0)) =
      -(∫ q : Fin 2 → ℝ, weight d ![q 0, q 1, y] * co 3 1 f ![q 0, q 1, y] * φ ![q 0, q 1, y]) := by
  by_cases hy : 0 < y
  · have hslice := slice_vertical_pairing_zero1017 d hs f hf hE hker
      (sliceTest1017 φ y) (sliceTest_contDiff1017 hφ y) (sliceTest_hasCompactSupport1017 hφc y) hy
    simp only [sliceTest_deriv0_eq1017, sliceTest_deriv1_eq1017] at hslice
    simpa [sliceTest1017] using hslice
  · have hoff : ∀ q : Fin 2 → ℝ, (![q 0, q 1, y] : SpatialPoint) ∉ spatialH := by
      intro q hmem
      exact hy hmem
    have hφ0 : ∀ q : Fin 2 → ℝ, φ ![q 0, q 1, y] = 0 := by
      intro q
      exact image_eq_zero_of_nmem_tsupport (fun hmem => hoff q (hφH hmem))
    have hd0 : ∀ q : Fin 2 → ℝ, spatialCoordDeriv φ ![q 0, q 1, y] 0 = 0 := by
      intro q
      exact spatialCoordDeriv_eq_zero_of_not_mem_tsupport1017 φ
        (fun hmem => hoff q (hφH hmem)) 0
    have hd1 : ∀ q : Fin 2 → ℝ, spatialCoordDeriv φ ![q 0, q 1, y] 1 = 0 := by
      intro q
      exact spatialCoordDeriv_eq_zero_of_not_mem_tsupport1017 φ
        (fun hmem => hoff q (hφH hmem)) 1
    simp [hφ0, hd0, hd1]

theorem weak_horizontal908 (d : Data) (hs : KWMinimumTarget.ScalarData d)
    (f : Field) (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (hE : Integrable (fun z => KWA3SliceEnergy.spatialDensity (decode (proj 3 f)) z) spatialMeasure)
    (hker : ∀ z ∈ spatialH, Hpt d (decode (proj 3 f)) z = 0)
    (φ : SpatialPoint → ℝ) (hφ : ContDiff ℝ (∞ : WithTop ℕ∞) φ)
    (hφc : HasCompactSupport φ) (hφH : tsupport φ ⊆ spatialH) :
    (∫ z, psi d f z 0 * spatialCoordDeriv φ z 0 +
          psi d f z 1 * spatialCoordDeriv φ z 1 ∂spatialMeasure) =
      -(∫ z, weight d z * co 3 0 f z * φ z ∂spatialMeasure) ∧
    (∫ z, psi d f z 0 * spatialCoordDeriv φ z 1 -
          psi d f z 1 * spatialCoordDeriv φ z 0 ∂spatialMeasure) =
      -(∫ z, weight d z * co 3 1 f z * φ z ∂spatialMeasure) := by
  have hpsi0 : ContinuousOn (fun z => psi d f z 0) spatialH :=
    KerRealDefectVerticalConstancy1014.psi_component_continuousOn1014 d hs f hf hE hker 0
  have hpsi1 : ContinuousOn (fun z => psi d f z 1) spatialH :=
    KerRealDefectVerticalConstancy1014.psi_component_continuousOn1014 d hs f hf hE hker 1
  have hwco0 : ContinuousOn (fun z => weight d z * co 3 0 f z) spatialH :=
    (KerRealDefectVerticalConstancy1014.wco_contDiffOn1014 d hs f hf 0).continuousOn
  have hwco1 : ContinuousOn (fun z => weight d z * co 3 1 f z) spatialH :=
    (KerRealDefectVerticalConstancy1014.wco_contDiffOn1014 d hs f hf 1).continuousOn
  have hd0_cont : Continuous (fun z => spatialCoordDeriv φ z 0) :=
    continuous_spatialCoordDeriv1017 hφ 0
  have hd1_cont : Continuous (fun z => spatialCoordDeriv φ z 1) :=
    continuous_spatialCoordDeriv1017 hφ 1
  have hd0_comp : HasCompactSupport (fun z => spatialCoordDeriv φ z 0) :=
    hasCompactSupport_spatialCoordDeriv1017 hφc 0
  have hd1_comp : HasCompactSupport (fun z => spatialCoordDeriv φ z 1) :=
    hasCompactSupport_spatialCoordDeriv1017 hφc 1
  have hd0_sub : tsupport (fun z => spatialCoordDeriv φ z 0) ⊆ spatialH :=
    (tsupport_spatialCoordDeriv_subset1017 φ 0).trans hφH
  have hd1_sub : tsupport (fun z => spatialCoordDeriv φ z 1) ⊆ spatialH :=
    (tsupport_spatialCoordDeriv_subset1017 φ 1).trans hφH
  have hint_00 : Integrable (fun z => psi d f z 0 * spatialCoordDeriv φ z 0) volume :=
    integrable_mul_of_tsupport_subset_spatialH1017 hpsi0 hd0_cont hd0_comp hd0_sub
  have hint_11 : Integrable (fun z => psi d f z 1 * spatialCoordDeriv φ z 1) volume :=
    integrable_mul_of_tsupport_subset_spatialH1017 hpsi1 hd1_cont hd1_comp hd1_sub
  have hint_01 : Integrable (fun z => psi d f z 0 * spatialCoordDeriv φ z 1) volume :=
    integrable_mul_of_tsupport_subset_spatialH1017 hpsi0 hd1_cont hd1_comp hd1_sub
  have hint_10 : Integrable (fun z => psi d f z 1 * spatialCoordDeriv φ z 0) volume :=
    integrable_mul_of_tsupport_subset_spatialH1017 hpsi1 hd0_cont hd0_comp hd0_sub
  have hint_r0 : Integrable (fun z => weight d z * co 3 0 f z * φ z) volume :=
    integrable_mul_of_tsupport_subset_spatialH1017 hwco0 hφ.continuous hφc hφH
  have hint_r1 : Integrable (fun z => weight d z * co 3 1 f z * φ z) volume :=
    integrable_mul_of_tsupport_subset_spatialH1017 hwco1 hφ.continuous hφc hφH
  have hint_lhs1 : Integrable
      (fun z => psi d f z 0 * spatialCoordDeriv φ z 0 + psi d f z 1 * spatialCoordDeriv φ z 1)
      volume :=
    hint_00.add hint_11
  have hint_lhs2 : Integrable
      (fun z => psi d f z 0 * spatialCoordDeriv φ z 1 - psi d f z 1 * spatialCoordDeriv φ z 0)
      volume :=
    hint_01.sub hint_10
  have hlhs1_off : ∀ z ∉ spatialH,
      psi d f z 0 * spatialCoordDeriv φ z 0 + psi d f z 1 * spatialCoordDeriv φ z 1 = 0 := by
    intro z hz
    rw [mul_eq_zero_of_not_mem_spatialH1017 (fun w => psi d f w 0) hd0_sub hz,
      mul_eq_zero_of_not_mem_spatialH1017 (fun w => psi d f w 1) hd1_sub hz, add_zero]
  have hlhs2_off : ∀ z ∉ spatialH,
      psi d f z 0 * spatialCoordDeriv φ z 1 - psi d f z 1 * spatialCoordDeriv φ z 0 = 0 := by
    intro z hz
    rw [mul_eq_zero_of_not_mem_spatialH1017 (fun w => psi d f w 0) hd1_sub hz,
      mul_eq_zero_of_not_mem_spatialH1017 (fun w => psi d f w 1) hd0_sub hz, sub_zero]
  have hrhs0_off : ∀ z ∉ spatialH, weight d z * co 3 0 f z * φ z = 0 :=
    fun _ hz => mul_eq_zero_of_not_mem_spatialH1017 (fun w => weight d w * co 3 0 f w) hφH hz
  have hrhs1_off : ∀ z ∉ spatialH, weight d z * co 3 1 f z * φ z = 0 :=
    fun _ hz => mul_eq_zero_of_not_mem_spatialH1017 (fun w => weight d w * co 3 1 f w) hφH hz
  rw [integral_spatialMeasure_eq_iterated1017 hint_lhs1 hlhs1_off,
    integral_spatialMeasure_eq_iterated1017 hint_r0 hrhs0_off,
    integral_spatialMeasure_eq_iterated1017 hint_lhs2 hlhs2_off,
    integral_spatialMeasure_eq_iterated1017 hint_r1 hrhs1_off]
  constructor
  · rw [← integral_neg]
    refine congr_arg (fun g : ℝ → ℝ => ∫ y : ℝ, g y) ?_
    funext y
    exact (inner_slice_identities1017 d hs f hf hE hker φ hφ hφc hφH y).1
  · rw [← integral_neg]
    refine congr_arg (fun g : ℝ → ℝ => ∫ y : ℝ, g y) ?_
    funext y
    exact (inner_slice_identities1017 d hs f hf hE hker φ hφ hφc hφH y).2

end KerRealWeakHorizontal1017
