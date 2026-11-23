import PackagedScalarImport
import A3PhysicalCoefficientData

noncomputable section
namespace KWA3HeightSourceCore
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWTargetSource KWMinimumTarget
open KWTargetScalarResidualInput KWTargetFermiCoreEstimate KWTargetFermiCoreFiniteSource
open KWTargetFermiResidualProfile KWTargetFermiCurvature KWTargetFermiCurvatureBounds
open KWTargetFermiCartesianResidual KWTargetFermiSourceTransport KWTargetFermiCoreProfileIntegral
open KWTargetFermiCoreGeometry KWTargetFermiSourceNorm Set

theorem fermi_rotation_norm_bound (v b : ℝ) (hu : v^2+b^2=1) (E : SourceValue) :
    ‖rotateSource v b E‖ ≤ 2*‖E‖ := by
  have hv : |v| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg b],by nlinarith [sq_nonneg b]⟩
  have hb : |b| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg v],by nlinarith [sq_nonneg v]⟩
  have hs (c : ℝ) (hc : |c| ≤ 1) (i : Fin 7) : ‖c • E i‖ ≤ ‖E‖ := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans (by simpa using norm_le_pi_norm E i)
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro r
  fin_cases r
  · exact (norm_add_le _ _).trans (by linarith [hs v hv 0,hs b hb 3])
  · exact (norm_le_pi_norm E 1).trans (by nlinarith [norm_nonneg E])
  · exact (norm_sub_le _ _).trans (by linarith [hs v hv 2,hs b hb 5])
  · exact (norm_add_le _ _).trans (by linarith [hs (-b) (by simpa using hb) 0,hs v hv 3])
  · exact (norm_le_pi_norm E 4).trans (by nlinarith [norm_nonneg E])
  · exact (norm_add_le _ _).trans (by linarith [hs b hb 2,hs v hv 5])
  · exact (norm_le_pi_norm E 6).trans (by nlinarith [norm_nonneg E])

/-- The established radial profile bound gives the coarse full-corner height
bound needed for a local elliptic source estimate. -/
theorem bounded_core_profile_height (d : Data) (hd : ValidData d)
    (beta : ℝ) (hI : KWPackagedScalarImport.I0 d beta) (hb : 1 ≤ beta)
    (j : Fin 2) (T : ℝ) (hT : 0 ≤ T) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ p ∈ coreRegion d j, |p 0| ≤ T →
      ‖profile d p‖ ≤ K / p 3 := by
  have hL : 0 < d.r1+d.Y := add_pos hd.2.1 hd.2.2.2.2.1
  obtain ⟨K,hK,hp⟩ := bounded_core_weighted_profile d hd hI.base 0 beta
    (by norm_num) (by norm_num) (by simpa using hb) hI.secondOrder j T (d.r1+d.Y) hT hL
  refine ⟨K,hK,?_⟩
  intro p hcore ht
  have hy : 0 < p 3 := hcore.2.1
  have hr : p 3 ≤ distance d j p := by
    unfold distance
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (p 1-center d j),sq_nonneg (p 2)])
  have hR : 0 < distance d j p := hy.trans_le hr
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro r
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro k
  have hf := hp p hcore.2.1 hcore.1 hcore.2.2.le ht (coreRegion_radius d hd j p hcore) r k
  have hf' : |profile d p r k| ≤ K / distance d j p := by
    simpa [weight,Real.rpow_neg_one,div_eq_mul_inv] using hf
  exact hf'.trans (div_le_div_of_nonneg_left hK hy hr)

/-- Literal source on both entire strict Fermi cores. Time outside the fixed
window is handled by exact source vanishing, not an estimate hypothesis. -/
theorem small_core_source_height (d : Data) (hd : ValidData d)
    (beta : ℝ) (hI : KWPackagedScalarImport.I0 d beta) (hb : 1 ≤ beta) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ rho : ℝ, 0 < rho ∧ ∀ s : Amplitude,
      amplitudeSize s < rho → ValidGeometry d s ∧ ∀ j : Fin 2, ∀ p ∈ coreRegion d j,
        ‖approximationSource d s (collarMap d s p)‖ ≤ C * amplitudeSize s / p 3 := by
  obtain ⟨T,hT,hzero⟩ := core_time_support d hd hI.base.smooth hI.base.equation
  obtain ⟨K0,hK0,hp0⟩ := bounded_core_profile_height d hd beta hI hb 0 T hT.le
  obtain ⟨K1,hK1,hp1⟩ := bounded_core_profile_height d hd beta hI hb 1 T hT.le
  have hprof (j : Fin 2) (p : Point) (hp : p ∈ coreRegion d j) (ht : |p 0| ≤ T) :
      ‖profile d p‖ ≤ (K0+K1)/p 3 := by
    fin_cases j
    · exact (hp0 p hp ht).trans (div_le_div_of_nonneg_right (by linarith) hp.2.1.le)
    · exact (hp1 p hp ht).trans (div_le_div_of_nonneg_right (by linarith) hp.2.1.le)
  obtain ⟨B,hB,r,hr,hcoef⟩ := curvature_bound d hd
  obtain ⟨rg,hrg,hgeom⟩ := KWTargetSmallBendGeometry.small_bend_geometry d hd
  refine ⟨2*B*(K0+K1),by positivity,min r rg,lt_min hr hrg,?_⟩
  intro s hs
  have hg := (hgeom s (hs.trans_le (min_le_right _ _))).1
  refine ⟨hg,?_⟩
  intro j p hp
  have hy : 0 < p 3 := hp.2.1
  have ha : 0 ≤ amplitudeSize s := by unfold amplitudeSize; positivity
  by_cases ht : |p 0| ≤ T
  · rw [approximation_source d hd hI.base.smooth hI.base.equation s hg j p hp.2.1 hp.1 hp.2.2,
      profile_factor]
    apply (fermi_rotation_norm_bound _ _ (fermi_rotation_unit d s j p) _).trans
    rw [norm_smul,Real.norm_eq_abs]
    have hmul := mul_le_mul (hcoef s (hs.trans_le (min_le_left _ _)) j p hp.1)
      (hprof j p hp ht) (norm_nonneg _) (by positivity : 0 ≤ B*amplitudeSize s)
    calc
      _ ≤ 2 * (B*amplitudeSize s*((K0+K1)/p 3)) := mul_le_mul_of_nonneg_left hmul (by norm_num)
      _ = _ := by ring
  · rw [hzero s hg j p hp.2.1 hp.1 hp.2.2 (by simpa [←abs_le] using ht),norm_zero]
    positivity

end KWA3HeightSourceCore
