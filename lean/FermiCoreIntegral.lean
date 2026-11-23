import FermiCoreEstimate
import FermiVolumeChange

set_option autoImplicit false

/-! Exact physical core integral and quantitative reduction to the fixed
scalar-background density on one compact time window. Infinity is allowed.
The fixed background integral is not assumed finite or bounded. -/
noncomputable section
namespace KWTargetFermiCoreIntegral
open KWTargetPerturbation KWTargetApproximation KWTargetSource KWTargetEnergy
open KWTargetFermiCoreGeometry KWTargetFermiCurvature KWTargetFermiCoreEstimate
open KWTargetFermiCurvatureBounds KWTargetFermiVolume KWMinimumTarget
open MeasureTheory Set Filter
open scoped ENNReal

/-- The actual spatial Jacobian and the actual source density in one identity.
The physical region is the image of S under the literal collar map. -/
theorem core_integral_identity (d : Data) (hd : ValidData d) (hs : ScalarSmooth d)
    (hS1 : S1 d) (s : Amplitude) (hg : ValidGeometry d s) (j : Fin 2)
    (S : Set Point) (hS : MeasurableSet S)
    (hc : ∀p∈S, boundaryPoint p∈core d j) (hh : S⊆halfSpace)
    (hy : ∀p∈S, p 3<d.Y) (epsilon : ℝ) :
    (∫⁻P in collarMap d s '' S,
      ENNReal.ofReal (sourceDensity (weightedSource epsilon (approximationSource d s)) P)
      ∂halfSpaceMeasure)=
    ∫⁻p in S, ENNReal.ofReal (|factor d s j p| * (coefficient d s j p)^2*
      profileDensity d epsilon p) ∂halfSpaceMeasure := by
  rw [lintegral_halfSpace_core_image d hd s hg j S hS hc hh]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hS] with p hp
  rw [actual_density_factor d hd hs hS1 s hg j p (hh hp) (hc p hp) (hy p hp) epsilon]
  change ENNReal.ofReal |factor d s j p| *
    ENNReal.ofReal ((coefficient d s j p)^2*profileDensity d epsilon p)=_
  rw [←ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  ring

/-- One radius and curvature constant control every physical core region.
The RHS uses a completely defined, amplitude-independent profile. Its finiteness
is an outstanding scalar-boundary estimate, not a premise of this theorem. -/
theorem small_bend_core_integral_bound (d : Data) (hd : ValidData d)
    (hs : ScalarSmooth d) (hS1 : S1 d) :
    ∃ C:ℝ, 0<C ∧ ∃rho:ℝ, 0<rho ∧ ∃T:ℝ, 0<T ∧
      ∀s:Amplitude, amplitudeSize s<rho → ValidGeometry d s ∧
      ∀j:Fin 2, ∀S:Set Point, MeasurableSet S →
      (∀p∈S, boundaryPoint p∈core d j) → S⊆halfSpace →
      (∀p∈S, p 3<d.Y) → ∀epsilon:ℝ,
      (∫⁻P in collarMap d s '' S,
        ENNReal.ofReal (sourceDensity (weightedSource epsilon (approximationSource d s)) P)
        ∂halfSpaceMeasure)≤
      ENNReal.ofReal (3*C^2*(amplitudeSize s)^2)*
        ∫⁻p in S∩{p:Point | p 0∈Icc (-T) T},
          ENNReal.ofReal (profileDensity d epsilon p) ∂halfSpaceMeasure := by
  obtain ⟨C,hC,rho,hrho,hbound⟩ := uniform_core_bounds d hd
  obtain ⟨rg,hrg,hg⟩ := KWTargetSmallBendGeometry.small_bend_geometry d hd
  obtain ⟨T,hT,hzero⟩ := compact_time_support d hd
  refine ⟨C,hC,min rho rg,lt_min hrho hrg,T,hT,?_⟩
  intro s hsize
  have hgeom := (hg s (hsize.trans_le (min_le_right _ _))).1
  refine ⟨hgeom,?_⟩
  intro j S hS hc hh hy epsilon
  rw [core_integral_identity d hd hs hS1 s hgeom j S hS hc hh hy epsilon]
  let Q : Point → ℝ≥0∞ := fun p => ENNReal.ofReal (profileDensity d epsilon p)
  let W : Set Point := {p : Point | p 0∈Icc (-T) T}
  let K : ℝ≥0∞ := ENNReal.ofReal (3*C^2*(amplitudeSize s)^2)
  have hW : MeasurableSet W :=
    measurableSet_Icc.preimage (measurable_pi_apply 0)
  have he :
      (∫⁻p in S, K*W.indicator Q p ∂halfSpaceMeasure)=
      K*∫⁻p in S∩W, Q p ∂halfSpaceMeasure := by
    rw [lintegral_const_mul' K (W.indicator Q) ENNReal.ofReal_ne_top,
      lintegral_indicator hW,Measure.restrict_restrict hW]
    rw [inter_comm W S]
  change _ ≤ K*∫⁻p in S∩W, Q p ∂halfSpaceMeasure
  rw [←he]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hS] with p hp
  by_cases ht : p∈W
  · rw [indicator_of_mem ht]
    obtain ⟨_hden,hcoef,hlo,hhi⟩ :=
      hbound s (hsize.trans_le (min_le_left _ _)) j p (hc p hp)
    have hsq : (coefficient d s j p)^2≤(C*amplitudeSize s)^2 := by
      calc
        (coefficient d s j p)^2=|coefficient d s j p|^2 := (sq_abs _).symm
        _ ≤ (C*amplitudeSize s)^2 := pow_le_pow_left₀ (abs_nonneg _) hcoef 2
    have hfac : |factor d s j p|≤3 := by rw [abs_of_pos (by linarith)]; exact hhi
    have hmul := mul_le_mul hfac hsq (sq_nonneg _) (by norm_num : (0:ℝ)≤3)
    have hprof : 0≤profileDensity d epsilon p := sourceDensity_nonneg _ _
    have hreal := mul_le_mul_of_nonneg_right hmul hprof
    have hk : 0≤3*C^2*(amplitudeSize s)^2 := by positivity
    dsimp [K,Q]
    rw [←ENNReal.ofReal_mul hk]
    apply ENNReal.ofReal_le_ofReal
    simpa [mul_pow,mul_assoc] using hreal
  · rw [indicator_of_not_mem ht,hzero s j p ht]
    simp

end KWTargetFermiCoreIntegral
