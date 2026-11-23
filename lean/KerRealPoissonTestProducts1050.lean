import KerRealRadialLaplacian1025
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntegrableOn
set_option autoImplicit false
noncomputable section
open KWA3StaticSlices KerRealWeakPoisson1019
open MeasureTheory Set
open scoped ContDiff
namespace KerRealPoissonTestProducts1050

/-- General compact-localization lemma (Accepted 1045 Lemma 2.1(b) / D7 Lemma 1.1):
for arbitrary open `W ⊆ SpatialPoint`, `f` locally integrable on `W` for `volume`,
and continuous compactly supported `psi` with `tsupport psi ⊆ W`, the product
`z ↦ f z * psi z` is genuinely Bochner `Integrable` for `volume`. -/
theorem integrable_mul_of_tsupport_subset1050 (W : Set SpatialPoint) (_hW : IsOpen W)
    (f psi : SpatialPoint → ℝ) (hf : LocallyIntegrableOn f W volume)
    (hpsi : Continuous psi) (hpsi_c : HasCompactSupport psi) (hpsiW : tsupport psi ⊆ W) :
    Integrable (fun z => f z * psi z) := by
  have hfK : IntegrableOn f (tsupport psi) volume :=
    hf.integrableOn_compact_subset hpsiW hpsi_c
  have hmulK : IntegrableOn (fun z => f z * psi z) (tsupport psi) volume :=
    hfK.mul_continuousOn hpsi.continuousOn hpsi_c
  have hsupp : Function.support (fun z => f z * psi z) ⊆ tsupport psi :=
    (Function.support_mul_subset_right f psi).trans (subset_tsupport psi)
  exact (integrableOn_iff_integrable_of_support_subset hsupp).mp hmulK

/-- Smoothness of a coordinate derivative of a globally `C^∞` spatial function,
proved from the reviewed 1017 `fderiv` identity and Mathlib `ContDiff` calculus. -/
lemma spatialCoordDeriv_contDiff1050 {phi : SpatialPoint → ℝ}
    (hphi : ContDiff ℝ (∞ : WithTop ℕ∞) phi) (j : Fin 3) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun z => spatialCoordDeriv phi z j) := by
  have hfun : (fun z => spatialCoordDeriv phi z j) =
      (fun z => fderiv ℝ phi z (Pi.single j 1)) := by
    ext z
    exact KerRealWeakHorizontal1017.spatialCoordDeriv_eq_fderiv1017 hphi z j
  rw [hfun]
  exact (contDiff_infty_iff_fderiv.mp hphi).2.clm_apply contDiff_const

/-- Second coordinate derivative along axis `j` is globally `C^∞`. -/
lemma spatialCoordDeriv_two_contDiff1050 {phi : SpatialPoint → ℝ}
    (hphi : ContDiff ℝ (∞ : WithTop ℕ∞) phi) (j : Fin 3) :
    ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun z => spatialCoordDeriv (fun q => spatialCoordDeriv phi q j) z j) :=
  spatialCoordDeriv_contDiff1050 (spatialCoordDeriv_contDiff1050 hphi j) j

/-- Topological support of the second coordinate derivative along axis `j` is contained
in `tsupport phi`, by applying `tsupport_spatialCoordDeriv_subset1017` twice. -/
lemma tsupport_spatialCoordDeriv_two_subset1050 (phi : SpatialPoint → ℝ) (j : Fin 3) :
    tsupport (fun z => spatialCoordDeriv (fun q => spatialCoordDeriv phi q j) z j) ⊆
      tsupport phi :=
  (KerRealWeakHorizontal1017.tsupport_spatialCoordDeriv_subset1017
    (fun q => spatialCoordDeriv phi q j) j).trans
    (KerRealWeakHorizontal1017.tsupport_spatialCoordDeriv_subset1017 phi j)

/-- Compact support of the second coordinate derivative along axis `j`, by applying
`hasCompactSupport_spatialCoordDeriv1017` twice. -/
lemma hasCompactSupport_spatialCoordDeriv_two1050 {phi : SpatialPoint → ℝ}
    (hphi_c : HasCompactSupport phi) (j : Fin 3) :
    HasCompactSupport (fun z => spatialCoordDeriv (fun q => spatialCoordDeriv phi q j) z j) :=
  KerRealWeakHorizontal1017.hasCompactSupport_spatialCoordDeriv1017
    (KerRealWeakHorizontal1017.hasCompactSupport_spatialCoordDeriv1017 hphi_c j) j

/-- `lap908 phi` is globally `C^∞` for any globally `C^∞` spatial test `phi`. -/
lemma lap908_contDiff1050 {phi : SpatialPoint → ℝ}
    (hphi : ContDiff ℝ (∞ : WithTop ℕ∞) phi) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (lap908 phi) := by
  have heq : lap908 phi = fun z =>
      spatialCoordDeriv (fun q => spatialCoordDeriv phi q 0) z 0 +
      spatialCoordDeriv (fun q => spatialCoordDeriv phi q 1) z 1 +
      spatialCoordDeriv (fun q => spatialCoordDeriv phi q 2) z 2 := by
    funext z
    simp only [lap908, Fin.sum_univ_three]
  rw [heq]
  exact ((spatialCoordDeriv_two_contDiff1050 hphi 0).add
    (spatialCoordDeriv_two_contDiff1050 hphi 1)).add
    (spatialCoordDeriv_two_contDiff1050 hphi 2)

/-- Topological support of `lap908 phi` is contained in `tsupport phi`. -/
lemma tsupport_lap908_subset1050 (phi : SpatialPoint → ℝ) :
    tsupport (lap908 phi) ⊆ tsupport phi := by
  refine closure_minimal ?_ (isClosed_tsupport phi)
  intro z hz
  by_contra hnot
  apply hz
  simp only [lap908]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hj : z ∉ tsupport (fun w => spatialCoordDeriv (fun q => spatialCoordDeriv phi q j) w j) :=
    fun h => hnot (tsupport_spatialCoordDeriv_two_subset1050 phi j h)
  exact image_eq_zero_of_nmem_tsupport
    (f := fun w => spatialCoordDeriv (fun q => spatialCoordDeriv phi q j) w j) hj

/-- Compact support of `lap908 phi` for compactly supported `phi`. -/
lemma hasCompactSupport_lap908_1050 {phi : SpatialPoint → ℝ}
    (hphi_c : HasCompactSupport phi) :
    HasCompactSupport (lap908 phi) :=
  IsCompact.of_isClosed_subset hphi_c (isClosed_tsupport (lap908 phi))
    (tsupport_lap908_subset1050 phi)

theorem r1_test_products1045 (Omega : Set SpatialPoint) (hOmega : IsOpen Omega)
    (g r : SpatialPoint → ℝ) (hg : LocallyIntegrableOn g Omega volume)
    (hr : ContDiffOn ℝ (∞ : WithTop ℕ∞) r Omega)
    (phi : SpatialPoint → ℝ) (hphi : ContDiff ℝ (∞ : WithTop ℕ∞) phi)
    (hphi_c : HasCompactSupport phi) (hphiOmega : tsupport phi ⊆ Omega) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (lap908 phi) ∧ HasCompactSupport (lap908 phi) ∧
      tsupport (lap908 phi) ⊆ tsupport phi ∧
      Integrable (fun z => g z * lap908 phi z) ∧ Integrable (fun z => r z * phi z) ∧
      Integrable (fun z => g z * phi z) := by
  have hlap_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) (lap908 phi) :=
    lap908_contDiff1050 hphi
  have hlap_c : HasCompactSupport (lap908 phi) :=
    hasCompactSupport_lap908_1050 hphi_c
  have hlap_sub : tsupport (lap908 phi) ⊆ tsupport phi :=
    tsupport_lap908_subset1050 phi
  have hlap_Omega : tsupport (lap908 phi) ⊆ Omega :=
    hlap_sub.trans hphiOmega
  have hr_loc : LocallyIntegrableOn r Omega volume :=
    hr.continuousOn.locallyIntegrableOn hOmega.measurableSet
  refine ⟨hlap_smooth, hlap_c, hlap_sub, ?_, ?_, ?_⟩
  · exact integrable_mul_of_tsupport_subset1050 Omega hOmega g (lap908 phi) hg
      hlap_smooth.continuous hlap_c hlap_Omega
  · exact integrable_mul_of_tsupport_subset1050 Omega hOmega r phi hr_loc
      hphi.continuous hphi_c hphiOmega
  · exact integrable_mul_of_tsupport_subset1050 Omega hOmega g phi hg
      hphi.continuous hphi_c hphiOmega

end KerRealPoissonTestProducts1050
