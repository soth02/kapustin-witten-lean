import FermiCartesianResidual

set_option autoImplicit false

/-! Actual high-height support of the seven-row approximation source.
The open high plateau gives neighborhood equality with the static solution,
so all canonical derivatives are transferred. This is a support theorem,
not finiteness or a bound for the singular source integral. -/
noncomputable section
namespace KWTargetApproximationSupport
open KWTargetPerturbation KWTargetApproximation KWTargetSource KWMinimumTarget KWTargetEnergy
open KWTargetFermiCartesianResidual MeasureTheory Filter Set
open scoped Topology ENNReal

/-- The literal interpolation is static on its high plateau. -/
theorem approximation_high (d : Data) (hd : ValidData d) (s : Amplitude)
    (p : Point) (hp : 2*d.Y≤p 3) :
    correctionValue (approximation d s) p=correctionValue (staticBackground d) p := by
  rcases hd with ⟨ha,hr1,hr12,hr2,hY,hprof,hcut,heta,hchi,hetaProps,hchiProps⟩
  have he := (hetaProps (p 3)).2.2.2 hp
  simp [correctionValue,approximation,he]

/-- All actual derivatives agree on the OPEN high plateau. -/
theorem source_high_static (d : Data) (hd : ValidData d) (s : Amplitude)
    (p : Point) (hp : 2*d.Y<p 3) :
    approximationSource d s p=source (staticBackground d) p := by
  apply source_congr_near
  have ho : IsOpen {q : Point | 2*d.Y<q 3} :=
    isOpen_lt continuous_const (continuous_apply 3)
  filter_upwards [ho.mem_nhds hp] with q hq
  exact approximation_high d hd s q hq.le

/-- Vanishing above the physical interpolation band follows from S1.
No geometry, field-decay or desired source bound is a premise. -/
theorem source_high_zero (d : Data) (hd : ValidData d) (hs : ScalarSmooth d)
    (hS1 : S1 d) (s : Amplitude) (p : Point) (hp : 2*d.Y<p 3) :
    approximationSource d s p=0 := by
  have hy : 0<p 3 := by
    have hY := hd.2.2.2.2.1
    linarith
  rw [source_high_static d hd s p hp,←approximation_zero d]
  exact approximationSource_zero d hs hS1 p hy

/-- The actual source has uniformly bounded height support for every amplitude.
This does not assert compact support within the open half-space. -/
theorem upper_support (d : Data) (hd : ValidData d) (hs : ScalarSmooth d)
    (hS1 : S1 d) (s : Amplitude) :
    Function.support (approximationSource d s) ⊆ {p : Point | p 3≤2*d.Y} := by
  intro p hp
  by_contra hh
  exact hp (source_high_zero d hd hs hS1 s p (lt_of_not_ge hh))

/-- Exact localization of the original extended weighted source norm.
The upper cutoff is physical height and its endpoint is retained.
The equality allows infinity and introduces no integrability premise. -/
theorem sourceNorm_upper_slab (d : Data) (hd : ValidData d) (hs : ScalarSmooth d)
    (hS1 : S1 d) (s : Amplitude) (epsilon : ℝ) :
    sourceNorm epsilon (approximationSource d s)=
      (∫⁻ p in {p : Point | p 3≤2*d.Y},
        ENNReal.ofReal (sourceDensity (weightedSource epsilon (approximationSource d s)) p)
        ∂halfSpaceMeasure) ^ (1/2 : ℝ) := by
  have hm : MeasurableSet {p : Point | p 3≤2*d.Y} :=
    (isClosed_le (continuous_apply 3) continuous_const).measurableSet
  have he : ({p : Point | p 3≤2*d.Y}.indicator
      (fun p => ENNReal.ofReal (sourceDensity
        (weightedSource epsilon (approximationSource d s)) p))) =
      (fun p => ENNReal.ofReal (sourceDensity
        (weightedSource epsilon (approximationSource d s)) p)) := by
    funext p
    by_cases hp : p 3≤2*d.Y
    · simp [hp]
    · have hz := source_high_zero d hd hs hS1 s p (lt_of_not_ge hp)
      simp [hp,sourceDensity,weightedSource,hz]
  rw [sourceNorm,←lintegral_indicator hm,he]

end KWTargetApproximationSupport
