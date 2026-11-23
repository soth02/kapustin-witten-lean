import FermiCoreFields
import FermiConnectionJets
import FermiStructureTensor

/-! Actual coordinate-frame coefficients and jets of the constructed collar.
Local equality is transferred through the canonical derivative evaluators.
The physical Cartesian source bridge remains distinct. No weighted bound,
inverse, regularity import or scalar existence theorem is supplied here. -/
noncomputable section
namespace KWTargetFermiRealizedResidual
open KWTargetPerturbation (halfSpace)
open KWTargetApproximation KWMinimumTarget
open KWStaticKWAlgebra KWStaticKWDerivatives KWStaticKWReconstruction
open KWTargetFermiCoreGeometry KWTargetFermiCoreFields KWTargetFermiCurvature
open KWTargetFermiScalarJets KWTargetFermiConnectionJets KWTargetFermiResidual
open KWTargetFermiStructure
open Filter
open scoped Topology

def frameJets (H : ℝ) (A : Field) (p : Point) : Jets :=
  fun axis i k => frameDerivative H (fun q => A q i k) p axis

private theorem coordinate_congr (f g : Point → ℝ) (p : Point)
    (he : f =ᶠ[𝓝 p] g) (axis : Fin 4) : coordDeriv f p axis=coordDeriv g p axis := by
  have hu : Continuous (fun t:ℝ => Function.update p axis t) := by fun_prop
  have ht : Tendsto (fun t:ℝ => Function.update p axis t) (𝓝 (p axis)) (𝓝 p) := by
    simpa using hu.continuousAt.tendsto (x := p axis)
  exact (he.comp_tendsto ht).deriv_eq

private theorem frameJets_congr (A B : Field) (p : Point) (H : ℝ)
    (he : A =ᶠ[𝓝 p] B) : frameJets H A p=frameJets H B p := by
  ext axis i k
  have hc := coordinate_congr (fun q => A q i k) (fun q => B q i k) p
    (he.mono (fun q hq => congrFun (congrFun hq i) k)) axis
  have h0 := coordinate_congr (fun q => A q i k) (fun q => B q i k) p
    (he.mono (fun q hq => congrFun (congrFun hq i) k)) 0
  simp only [frameJets,frameDerivative,hc,h0]

/-- No jet equality is assumed: the actual extracted collar coefficients
agree on a neighborhood with the explicit Fermi expressions. Classical
regularity is supplied separately in the downstream residual theorem. -/
theorem coefficient_jets_on_core (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (j : Fin 2) (p : Point) (hp : boundaryPoint p∈core d j) :
    frameJets (factor d s j p) ((orthonormalCollar d s j).1) p=connectionJets d s j p ∧
    frameJets (factor d s j p) ((orthonormalCollar d s j).2) p=frameHiggsJets d (factor d s j p) p := by
  have he := fields_eventually_eq d hd s hg j p hp
  constructor
  · exact frameJets_congr _ _ p _ (he.mono (fun q hq => congrArg Prod.fst hq))
  · exact frameJets_congr _ _ p _ (he.mono (fun q hq => congrArg Prod.snd hq))

/-- Geometry supplies the nonzero coefficient denominator throughout the core. -/
theorem core_denominator (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (j : Fin 2) (p : Point) (hp : boundaryPoint p∈core d j) :
    1-curvature d s j (p 0)*p 2≠0 := by
  have hpos : 0<tangentFactor d s j (boundaryPoint p) := by
    rw [←KWTargetFermiCoreFrame.core_determinant d hd s j (boundaryPoint p) hp]
    exact (hg.2.2.2.2.2.2 (boundaryPoint p)).1
  intro hz
  have he : tangentFactor d s j (boundaryPoint p)=0 := by
    simp [tangentFactor,boundaryPoint,hz]
  linarith

/-- Every ingredient is evaluated from the actual coordinate frame and
actual extracted collar coefficients. This is not yet the physical Cartesian
source evaluator in ApproximationSource. -/
def actualCoreSource (d : Data) (s : Amplitude) (j : Fin 2) (p : Point) : Fin 7 → Vec :=
  frameSource (structureCoefficients d s j p) (divergences d s j p)
    ((orthonormalCollar d s j).1 p) ((orthonormalCollar d s j).2 p)
    (frameJets (factor d s j p) ((orthonormalCollar d s j).1) p)
    (frameJets (factor d s j p) ((orthonormalCollar d s j).2) p)

/-- Remaining error after the scalar equation and regularizer commutation.
All gradients, regularizer derivatives and coefficients are actual functions. -/
def residualExpression (d : Data) (s : Amplitude) (j : Fin 2) (p : Point) : Fin 7 → Vec :=
  let c := coefficient d s j p
  let J := regularizer d p
  let dJ := regularizerDerivative d p
  let g := fun i => gradient (U d) i p
  let Phi := (staticBackground d).2 p
  ![c • (dJ 0-(g 1) • bracket J KWTargetFermiResidual.T),
    c • (dJ 1+(g 0) • bracket J KWTargetFermiResidual.T),
    c • dJ 2,0,
    (-c) • ((g 2) • KWTargetFermiResidual.T-bracket J (Phi 2)),
    0,c • (Phi 2+bracket J ((g 2) • KWTargetFermiResidual.T))]

/-- The finite Fermi theorem is now instantiated from actual coefficients,
actual directional jets, actual brackets and actual coordinate divergences.
No jet, CR equation, commutation or source formula is supplied as a hypothesis.
The result remains a coordinate-frame identity, with no residual norm estimate. -/
theorem realized_residual (d : Data) (hd : ValidData d) (hs : ScalarSmooth d)
    (hS1 : S1 d) (s : Amplitude) (hg : ValidGeometry d s) (j : Fin 2)
    (p : Point) (hp : p∈halfSpace) (hcore : boundaryPoint p∈core d j) :
    actualCoreSource d s j p=residualExpression d s j p := by
  have hn := core_denominator d hd s hg j p hcore
  obtain ⟨hA,hPhi⟩ := fields_on_core d hd s hg j p hcore
  obtain ⟨hDA,hDPhi⟩ := coefficient_jets_on_core d hd s hg j p hcore
  have hJ := (connection_jets d hd hs s j p hp hn).2
  have hP := frame_higgs_jets d hs p hp (factor d s j p)
  obtain ⟨hcr1,hcr2,hmx,hmw⟩ := holomorphic_and_mixed d hs p hp
  have hr := fermi_rows (coefficient d s j p) (Real.exp (-U d p)) (Pr d p) (Pi d p)
    (fun i => gradient (U d) i p) (regularizer d p) (regularizerDerivative d p)
    (timeDerivative d s j p) (KWJointC2Reconstruction.hessian d.scalar p)
    (coordDeriv (Pr d) p 1) (coordDeriv (Pi d) p 1)
    (coordDeriv (Pr d) p 2) (coordDeriv (Pi d) p 2)
    (structureCoefficients d s j p) (divergences d s j p)
    ((orthonormalCollar d s j).1 p) ((orthonormalCollar d s j).2 p)
    (frameJets (factor d s j p) ((orthonormalCollar d s j).1) p)
    (frameJets (factor d s j p) ((orthonormalCollar d s j).2) p)
    (structure_eq d s j p hn) (divergences_eq d hd s j p hn)
    hA hPhi (hDA.trans hJ) (hDPhi.trans hP) hcr1 hcr2 hmx hmw
  have hz := scalar_jet_zero d hs hS1 p hp
  have hcomm : bracket (regularizer d p) ((staticBackground d).2 p 1)=0 :=
    parallel_regularizer_commutes (distanceProduct d p)⁻¹ (Real.exp (-U d p))
      (Pr d p) (Pi d p) (fun i => gradient (U d) i p)
  change actualCoreSource d s j p = _ at hr
  rw [hr]
  simp only [hz,hPhi,hcomm,neg_zero,zero_smul,smul_zero]
  rfl

end KWTargetFermiRealizedResidual
