import FermiRealizedResidual
import FermiCorePullback
import FermiPhysicalJets
import SmallBendGeometry

/-! Local source transfer uses equality on a neighborhood, so the actual
coordinate derivatives are retained. The strict interpolation plateau avoids
silently differentiating a value identity at its endpoint. -/
noncomputable section
namespace KWTargetFermiCartesianResidual
open KWTargetPerturbation KWTargetApproximation KWTargetSource
open KWTargetFermiCoreGeometry KWTargetFermiCurvature KWTargetFermiCoreFields
open KWTargetFermiScalarJets KWTargetFermiConnectionJets KWTargetFermiRealizedResidual
open KWTargetFermiResidual KWTargetFermiStructure
open KWTargetFermiSourceTransport KWTargetFermiSourceNorm KWMinimumTarget
open Filter
open scoped Topology

private theorem derivatives_congr (A B : Field) (p : Point)
    (he : A =ᶠ[𝓝 p] B) :
    KWStaticKWReconstruction.derivatives A p=KWStaticKWReconstruction.derivatives B p := by
  ext axis i k
  have hu : Continuous (fun t:ℝ => Function.update p axis t) := by fun_prop
  have ht : Tendsto (fun t:ℝ => Function.update p axis t) (𝓝 (p axis)) (𝓝 p) := by
    simpa using hu.continuousAt.tendsto (x := p axis)
  have hc : (fun q => A q i k) =ᶠ[𝓝 p] (fun q => B q i k) :=
    he.mono (fun q hq => congrFun (congrFun hq i) k)
  exact (hc.comp_tendsto ht).deriv_eq

/-- Local equality transfers all seven actual source rows, including G. -/
theorem source_congr_near (A B : Correction) (p : Point)
    (he : correctionValue A =ᶠ[𝓝 p] correctionValue B) : source A p=source B p := by
  have ha : A.1 =ᶠ[𝓝 p] B.1 := he.mono (fun q hq => congrArg Prod.fst hq)
  have hb : A.2 =ᶠ[𝓝 p] B.2 := he.mono (fun q hq => congrArg Prod.snd hq)
  simp only [source,ha.eq_of_nhds,hb.eq_of_nhds,derivatives_congr _ _ p ha,
    derivatives_congr _ _ p hb]

/-- On the OPEN low-height plateau, the actual approximation source equals
the physical collar source. No pointwise-to-derivative shortcut is used. -/
theorem approximation_source_low (d : Data) (hd : ValidData d) (s : Amplitude)
    (p : Point) (hy : p 3<d.Y) :
    approximationSource d s p=source (physicalCollar d s) p := by
  apply source_congr_near
  have ho : IsOpen {q : Point | q 3<d.Y} := isOpen_lt (continuous_apply 3) continuous_const
  filter_upwards [ho.mem_nhds hy] with q hq
  exact KWTargetBentBoundaryPullback.approximation_low d s hd q hq.le

private theorem core_source_identification (d : Data) (hd : ValidData d)
    (s : Amplitude) (hg : ValidGeometry d s) (j : Fin 2) (p : Point)
    (hcore : boundaryPoint p∈core d j) :
    actualCoreSource d s j p =
      frameSource (fermiStructure (coefficient d s j p))
        (fermiDivergences (coefficient d s j p)) (coreConnection d s j p)
        ((staticBackground d).2 p) (connectionJets d s j p)
        (frameHiggsJets d (factor d s j p) p) := by
  have hn := core_denominator d hd s hg j p hcore
  obtain ⟨hA,hPhi⟩ := fields_on_core d hd s hg j p hcore
  obtain ⟨hDA,hDPhi⟩ := coefficient_jets_on_core d hd s hg j p hcore
  rw [actualCoreSource,structure_eq d s j p hn,divergences_eq d hd s j p hn,
    hDA,hDPhi,hA,hPhi]

/-- The actual physical Cartesian collar source, with no supplied field or
jet equality. All coefficients on the right are evaluated at the reference
point p; the source on the left is evaluated at the physical point F(p). -/
theorem physical_source (d : Data) (hd : ValidData d) (hs : ScalarSmooth d)
    (hS1 : S1 d) (s : Amplitude) (hg : ValidGeometry d s) (j : Fin 2)
    (p : Point) (hp : p∈halfSpace) (hcore : boundaryPoint p∈core d j) :
    source (physicalCollar d s) (collarMap d s p)=
      rotateSource (cosine d s j p) (sine d s j p) (residualExpression d s j p) := by
  obtain ⟨hA,hPhi⟩ := KWTargetFermiCorePullback.physical_fields d hd s hg j p hcore
  obtain ⟨hDA,hDPhi⟩ := KWTargetFermiPhysicalJets.physical_jets d hd hs s hg j p hp hcore
  have hr := source_of_actual_jets (physicalCollar d s) (collarMap d s p)
    (cosine d s j p) (sine d s j p) (coefficient d s j p)
    (fermi_rotation_unit d s j p) (coreConnection d s j p) ((staticBackground d).2 p)
    (connectionJets d s j p) (frameHiggsJets d (factor d s j p) p)
    hA hPhi hDA hDPhi
  rw [←core_source_identification d hd s hg j p hcore,
    realized_residual d hd hs hS1 s hg j p hp hcore] at hr
  exact hr

/-- All seven actual Cartesian rows of the constructed approximation on
the positive-height strict core inside the open interpolation plateau. -/
theorem approximation_source (d : Data) (hd : ValidData d) (hs : ScalarSmooth d)
    (hS1 : S1 d) (s : Amplitude) (hg : ValidGeometry d s) (j : Fin 2)
    (p : Point) (hp : p∈halfSpace) (hcore : boundaryPoint p∈core d j)
    (hy : p 3<d.Y) :
    approximationSource d s (collarMap d s p)=
      rotateSource (cosine d s j p) (sine d s j p) (residualExpression d s j p) := by
  rw [approximation_source_low d hd s (collarMap d s p)
    (by simpa [collarMap_height] using hy)]
  exact physical_source d hd hs hS1 s hg j p hp hcore

/-- Exact pointwise Euclidean source density. This is not a spatial
change-of-variables theorem and makes no integrability or smallness claim. -/
theorem approximation_density (d : Data) (hd : ValidData d) (hs : ScalarSmooth d)
    (hS1 : S1 d) (s : Amplitude) (hg : ValidGeometry d s) (j : Fin 2)
    (p : Point) (hp : p∈halfSpace) (hcore : boundaryPoint p∈core d j)
    (hy : p 3<d.Y) :
    sourceDensity (approximationSource d s) (collarMap d s p)=
      ∑ row : Fin 7, ∑ k : Fin 3, (residualExpression d s j p row k)^2 := by
  unfold sourceDensity
  rw [approximation_source d hd hs hS1 s hg j p hp hcore hy]
  exact source_square_sum _ _ (fermi_rotation_unit d s j p) _

/-- The same exact density identity with the specified height weight.
The actual map preserves height; no volume Jacobian is discarded here,
because this is still a pointwise assertion. -/
theorem approximation_weighted_density (d : Data) (hd : ValidData d)
    (hs : ScalarSmooth d) (hS1 : S1 d) (s : Amplitude) (hg : ValidGeometry d s)
    (j : Fin 2) (p : Point) (hp : p∈halfSpace) (hcore : boundaryPoint p∈core d j)
    (hy : p 3<d.Y) (epsilon : ℝ) :
    sourceDensity (weightedSource epsilon (approximationSource d s)) (collarMap d s p)=
      ∑ row : Fin 7, ∑ k : Fin 3,
        ((KWTargetEnergy.weight epsilon (p 3))⁻¹*residualExpression d s j p row k)^2 := by
  have hweight (v b w : ℝ) (E : Fin 7 → KWStaticKWAlgebra.Vec) :
      (fun row k => w*rotateSource v b E row k)=
        rotateSource v b (fun row k => w*E row k) := by
    ext row k
    fin_cases row <;> simp [rotateSource] <;> ring
  unfold sourceDensity weightedSource
  rw [collarMap_height,approximation_source d hd hs hS1 s hg j p hp hcore hy]
  have he := source_square_sum _ _ (fermi_rotation_unit d s j p)
    (fun row k => (KWTargetEnergy.weight epsilon (p 3))⁻¹*residualExpression d s j p row k)
  rw [←hweight] at he
  exact he

/-- A radius is chosen before all bend amplitudes and points. The complete
geometry premise is derived from valid data; the actual core source identity
then consumes only smooth scalar data and its scalar PDE. This is a residual
identity, not a zero-residual or nonlinear existence theorem. -/
theorem small_bend_core_residual (d : Data) (hd : ValidData d)
    (hs : ScalarSmooth d) (hS1 : S1 d) :
    ∃ rho : ℝ, 0<rho ∧ ∀ s : Amplitude, amplitudeSize s<rho →
      ValidGeometry d s ∧ ∀ j : Fin 2, ∀ p : Point, p∈halfSpace →
        boundaryPoint p∈core d j → p 3<d.Y →
          approximationSource d s (collarMap d s p)=
            rotateSource (cosine d s j p) (sine d s j p) (residualExpression d s j p) := by
  obtain ⟨rho,hrho,hsmall⟩ := KWTargetSmallBendGeometry.small_bend_geometry d hd
  refine ⟨rho,hrho,?_⟩
  intro s hsize
  have hg := (hsmall s hsize).1
  exact ⟨hg,fun j p hp hcore hy => approximation_source d hd hs hS1 s hg j p hp hcore hy⟩

end KWTargetFermiCartesianResidual
