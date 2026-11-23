import FermiCoreIntegral
import ScalarBackgroundImport
import FermiCoreProfileIntegral

set_option autoImplicit false

/-! Finite weighted source on the literal strict Fermi cores below the common
height plateau. The physical integration region is the actual collar image.
This local result does not cover cutoff transitions or the full half-space. -/
noncomputable section
namespace KWTargetFermiCoreFiniteSource
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWTargetSource
open KWTargetFermiCoreGeometry KWTargetFermiCoreEstimate KWTargetFermiCoreIntegral
open KWTargetScalarImport KWTargetScalarResidualInput KWMinimumTarget
open MeasureTheory Set
open scoped ENNReal

/-- The whole reference core, with no time truncation assumed in its definition. -/
def coreRegion (d : Data) (j : Fin 2) : Set Point :=
  {p | boundaryPoint p∈core d j ∧ p∈halfSpace ∧ p 3<d.Y}

theorem coreRegion_measurable (d : Data) (j : Fin 2) :
    MeasurableSet (coreRegion d j) := by
  have hc : Continuous (boundaryPoint : Point → BoundaryPoint) := by
    apply continuous_pi
    intro i
    fin_cases i <;> exact continuous_apply _
  have hh : IsOpen (halfSpace : Set Point) :=
    isOpen_lt continuous_const (continuous_apply 3)
  exact ((core_open d j).preimage hc).measurableSet.inter
    (hh.measurableSet.inter (isOpen_lt (continuous_apply 3) continuous_const).measurableSet)

/-- Actual Euclidean strand radius on the bounded-height core. No radius bound
is supplied as a premise. -/
theorem coreRegion_radius (d : Data) (hd : ValidData d) (j : Fin 2)
    (p : Point) (hp : p∈coreRegion d j) : distance d j p ≤ d.r1+d.Y := by
  have hr : 0<d.r1 := hd.2.1
  have hY : 0<d.Y := hd.2.2.2.2.1
  have hxy : (p 1-center d j)^2+(p 2)^2<d.r1^2 := hp.1
  have hy : 0<p 3 := hp.2.1
  have hyY : p 3<d.Y := hp.2.2
  have hn : 0≤distance d j p := Real.sqrt_nonneg _
  have hs : (distance d j p)^2=(p 1-center d j)^2+(p 2)^2+(p 3)^2 :=
    Real.sq_sqrt (by positivity)
  have hy2 : (p 3)^2≤d.Y^2 := by nlinarith
  nlinarith [mul_pos hr hY]

/-- A single finite constant and radius precede every amplitude and both strands.
The integral is the actual 21-component weighted physical KW residual, with the
Jacobian already retained in the imported exact transport theorem. Finiteness
of the fixed profile is proved from I0 and the extra thin scalar jets before
its extended integral is converted to a real number. -/
theorem small_bend_finite_core_bound (d : Data) (hd : ValidData d) (hI0 : I0 d)
    (epsilon beta : ℝ) (he : 0≤epsilon) (he1 : epsilon<1/2)
    (hb : 1+epsilon≤beta) (hThin : ThinScalarJets d beta) :
    ∃K:ℝ, 0≤K ∧ ∃rho:ℝ, 0<rho ∧
      ∀s:Amplitude, amplitudeSize s<rho → ValidGeometry d s ∧ ∀j:Fin 2,
      (∫⁻P in collarMap d s '' coreRegion d j,
        ENNReal.ofReal (sourceDensity (weightedSource epsilon (approximationSource d s)) P)
        ∂halfSpaceMeasure)≤ENNReal.ofReal (K*(amplitudeSize s)^2) ∧
      (∫⁻P in collarMap d s '' coreRegion d j,
        ENNReal.ofReal (sourceDensity (weightedSource epsilon (approximationSource d s)) P)
        ∂halfSpaceMeasure)<⊤ := by
  obtain ⟨C,hC,rho,hrho,T,hT,hbound⟩ :=
    small_bend_core_integral_bound d hd hI0.smooth hI0.equation
  let W : Set Point := {p : Point | p 0∈Icc (-T) T}
  let J : Fin 2 → ℝ≥0∞ := fun j =>
    ∫⁻p in coreRegion d j∩W, ENNReal.ofReal (profileDensity d epsilon p) ∂halfSpaceMeasure
  have hW : MeasurableSet W := measurableSet_Icc.preimage (measurable_pi_apply 0)
  have hL : 0<d.r1+d.Y := add_pos hd.2.1 hd.2.2.2.2.1
  have hfinite (j : Fin 2) : J j<⊤ := by
    apply KWTargetFermiCoreProfileIntegral.profile_integral_finite
      d hd hI0 epsilon beta he he1 hb hThin j T (d.r1+d.Y) hT.le hL
      (coreRegion d j∩W) ((coreRegion_measurable d j).inter hW)
    intro p hp
    exact ⟨hp.1.2.1,hp.1.1,hp.1.2.2.le,abs_le.mpr hp.2,
      coreRegion_radius d hd j p hp.1⟩
  let M : ℝ := (J 0).toReal+(J 1).toReal
  have hM : 0≤M := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hJM (j : Fin 2) : J j≤ENNReal.ofReal M := by
    rw [←ENNReal.ofReal_toReal (ne_of_lt (hfinite j))]
    apply ENNReal.ofReal_le_ofReal
    fin_cases j
    · exact le_add_of_nonneg_right ENNReal.toReal_nonneg
    · exact le_add_of_nonneg_left ENNReal.toReal_nonneg
  let K : ℝ := 3*C^2*M
  have hK : 0≤K := by dsimp [K]; positivity
  refine ⟨K,hK,rho,hrho,?_⟩
  intro s hs
  obtain ⟨hg,hbs⟩ := hbound s hs
  refine ⟨hg,?_⟩
  intro j
  have hi := hbs j (coreRegion d j) (coreRegion_measurable d j)
    (fun p hp => hp.1) (fun p hp => hp.2.1) (fun p hp => hp.2.2) epsilon
  have hfinal :
      (∫⁻P in collarMap d s '' coreRegion d j,
        ENNReal.ofReal (sourceDensity (weightedSource epsilon (approximationSource d s)) P)
        ∂halfSpaceMeasure)≤ENNReal.ofReal (K*(amplitudeSize s)^2) := by
    calc
      _ ≤ ENNReal.ofReal (3*C^2*(amplitudeSize s)^2)*J j := hi
      _ ≤ ENNReal.ofReal (3*C^2*(amplitudeSize s)^2)*ENNReal.ofReal M :=
        mul_le_mul_left' (hJM j) _
      _ = ENNReal.ofReal (K*(amplitudeSize s)^2) := by
        rw [←ENNReal.ofReal_mul (by positivity : 0≤3*C^2*(amplitudeSize s)^2)]
        congr 1
        dsimp [K]
        ring
  exact ⟨hfinal,hfinal.trans_lt ENNReal.ofReal_lt_top⟩

end KWTargetFermiCoreFiniteSource
