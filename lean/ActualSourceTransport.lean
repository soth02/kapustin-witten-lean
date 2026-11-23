import ActualFrameReconstruction
import ActualFrameDerivative
import FrameSourceTransport
import FermiCartesianResidual

/-! Canonical actual derivatives, not supplied jets, realize the general
frame-source formula. The final small-bend theorem chooses geometry first. -/
noncomputable section
namespace KWActualSourceTransport
open KWTargetApproximation KWTargetPerturbation KWStaticKWAlgebra
open KWFrameFieldJets KWActualFrameReconstruction KWOrdinaryFrameFields
open KWActualFrameDerivative KWFrameSourceTransport
open KWTargetSource KWTargetFermiResidual KWMinimumTarget
open KWStaticKWReconstruction (derivatives)
open Filter Set
open scoped Topology ContDiff

def directionalJets (d : Data) (s : Amplitude) (A : Field) (p : Point) : Jets :=
  fun a => fderiv ℝ A p (frameDirection d s p a)

private theorem directional_product (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (C : Field) (p : Point) (a : Fin 4) :
    productJet (frameMatrix4 d s) C p (frameDirection d s p a) =
      rotateField (frameMatrix3 d s (boundaryPoint p))
        (connectionJets (actualSpin d s p) (C p) (directionalJets d s C p) a) := by
  ext j k
  simp only [productJet,rotateField,connectionJets,directionalJets,Finset.sum_apply,
    Pi.smul_apply,Pi.add_apply,smul_eq_mul,fderiv_frame_actual d hd s hg,
    actual_spin_encoding d hd s hg]
  change (∑ b : Fin 4, ((∑ c : Fin 4, frameMatrix4 d s p j c*actualOmega4 d s p c b a)*C p b k+
      frameMatrix4 d s p j b*(fderiv ℝ C p (frameDirection d s p a)) b k)) =
    ∑ b : Fin 4, frameMatrix4 d s p j b*((fderiv ℝ C p (frameDirection d s p a)) b k+
      ∑ c : Fin 4, actualOmega4 d s p b c a*C p c k)
  simp only [Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum,mul_add]
  rw [Finset.sum_comm]
  ring

theorem actual_coordinate_jets (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (A : Field) (p : Point)
    (hC : DifferentiableAt ℝ (frameRead d s A) p) :
    derivatives (oneFormPullback (Function.invFun (collarMap d s)) A) (collarMap d s p) =
      rotateJets (frameMatrix3 d s (boundaryPoint p)) (actualSpin d s p)
        (frameRead d s A p) (directionalJets d s (frameRead d s A) p) := by
  let C := frameRead d s A
  have hQ : DifferentiableAt ℝ (fun q (i j : Fin 4) => frameMatrix4 d s q i j) p :=
    (frame_matrix_smooth d hd s hg).differentiable (by norm_num) p
  have hi := hg.2.2.2.1.differentiable (by norm_num) (collarMap d s p)
  rw [physical_field_eq_pushed d hd s hg A]
  ext i j k
  rw [pushed_coordinate_jets (collarMap d s) (frameMatrix4 d s) C p hg.1 hi hQ hC i]
  rw [←rotated_fderiv (frameMatrix4 d s) C p _ hQ hC,inverse_axis_expansion d hd s hg p i]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  simp_rw [rotated_fderiv (frameMatrix4 d s) C p _ hQ hC,directional_product d hd s hg]
  simp only [rotateJets,constantJets,rotateField,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  change frameMatrix4 d s p i a *
    (frameMatrix4 d s p j b * connectionJets (actualSpin d s p) (C p) (directionalJets d s C p) a b k) =
    frameMatrix4 d s p i a * frameMatrix4 d s p j b *
      connectionJets (actualSpin d s p) (C p) (directionalJets d s C p) a b k
  ring

/-- Actual physical collar source from canonical reference fields and their
actual directional derivatives. No source/field/jet identity is a premise. -/
theorem physical_collar_source (d : Data) (hd : ValidData d) (hs : ScalarSmooth d)
    (s : Amplitude) (hg : ValidGeometry d s) (p : Point) (hp : p∈halfSpace)
    (horient : (frameMatrix3 d s (boundaryPoint p)).det=1) :
    source (physicalCollar d s) (collarMap d s p) =
      rotateSource (frameMatrix3 d s (boundaryPoint p))
        (frameSource (KWOrdinaryLeadingCancellation.frameStructure (actualSpin d s p))
          (KWOrdinaryLeadingCancellation.divergences (actualSpin d s p))
          (connectionCoefficients d s p) ((staticBackground d).2 p)
          (directionalJets d s (connectionCoefficients d s) p)
          (directionalJets d s (staticBackground d).2 p)) := by
  obtain ⟨hA,hPhi⟩ := collar_reads_differentiableAt d hd hs s hg p hp
  obtain ⟨_,h0,h1,h2⟩ := hg.2.2.2.2.2.2 (boundaryPoint p)
  have ho := frameMatrix3_orthogonal d s (boundaryPoint p) h0 h1 h2
  change KWTargetFermiSourceTransport.cartesianSource
    (oneFormPullback _ (collar d s).1 (collarMap d s p))
    (oneFormPullback _ (collar d s).2 (collarMap d s p))
    (derivatives (oneFormPullback _ (collar d s).1) (collarMap d s p))
    (derivatives (oneFormPullback _ (collar d s).2) (collarMap d s p))=_
  rw [physical_field_value d hd s hg,physical_field_value d hd s hg,
    actual_coordinate_jets d hd s hg _ p hA,actual_coordinate_jets d hd s hg _ p hPhi]
  change KWTargetFermiSourceTransport.cartesianSource (rotateField _ _) (rotateField _ _)
    (rotateJets _ _ _ _) (rotateJets _ _ _ _)=_
  rw [source_covariance _ ho horient,connection_frame_read d s,higgs_frame_read d hd s hg]

private theorem source_low (d : Data) (hd : ValidData d) (s : Amplitude)
    (P : Point) (hY : P 3<d.Y) :
    approximationSource d s P=source (physicalCollar d s) P := by
  apply KWTargetFermiCartesianResidual.source_congr_near
  have ho : IsOpen {p : Point | p 3<d.Y} := isOpen_lt (continuous_apply 3) continuous_const
  filter_upwards [ho.mem_nhds hY] with p hp
  have he := (hd.2.2.2.2.2.2.2.2.2.1 (p 3)).2.2.1 hp.le
  simp [correctionValue,approximation,he]

/-- One actual radius precedes every amplitude and every low positive-height
reference point. Orientation and all field/jet conversions are discharged. -/
theorem small_bend_actual_source (d : Data) (hd : ValidData d) (hs : ScalarSmooth d) :
    ∃rho : ℝ, 0<rho ∧ ∀s : Amplitude, amplitudeSize s<rho →
      ∀p : Point, p∈halfSpace → p 3<d.Y →
        approximationSource d s (collarMap d s p) =
        rotateSource (frameMatrix3 d s (boundaryPoint p))
          (frameSource (KWOrdinaryLeadingCancellation.frameStructure (actualSpin d s p))
            (KWOrdinaryLeadingCancellation.divergences (actualSpin d s p))
            (connectionCoefficients d s p) ((staticBackground d).2 p)
            (directionalJets d s (connectionCoefficients d s) p)
            (directionalJets d s (staticBackground d).2 p)) := by
  obtain ⟨rho,hrho,hgeo⟩ := KWTargetSmallBendGeometry.small_bend_geometry d hd
  refine ⟨rho,hrho,?_⟩
  intro s hsmall p hp hY
  obtain ⟨hg,_,hor⟩ := hgeo s hsmall
  rw [source_low d hd s _ (by simpa [collarMap_height] using hY)]
  exact physical_collar_source d hd hs s hg p hp (hor (boundaryPoint p)).2

end KWActualSourceTransport
