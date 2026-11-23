import BentSupport
import ApproximationSupport
noncomputable section
namespace KWTargetApproximationSpatialSupport
open KWTargetApproximation KWTargetPerturbation KWTargetBentSupport KWMinimumTarget KWTargetSource
open Set Filter
open scoped Topology

private theorem psi_near (d : Data) (hd : ValidData d) (s : Amplitude)
    (q : BoundaryPoint) (hq : q∉window d) : psi d s =ᶠ[𝓝 q] psi d 0 := by
  apply (show ∀ᶠ z in 𝓝 q, z∉window d from
    (window_compact d hd).isClosed.isOpen_compl.mem_nhds hq).mono
  intro z hz
  rw [psi_zero]
  exact sub_eq_zero.mp (displacement_zero_outside d hd s z hz)

private theorem columns_outside (d : Data) (hd : ValidData d) (s : Amplitude)
    (q : BoundaryPoint) (hq : q∉window d) (i : Fin 3) : column d s q i=column d 0 q i := by
  unfold column
  rw [(psi_near d hd s q hq).fderiv_eq]

private theorem frame_outside (d : Data) (hd : ValidData d) (s : Amplitude)
    (q : BoundaryPoint) (hq : q∉window d) : frame d s q=frame d 0 q := by
  simp only [frame,firstFrame,secondFrame,secondRemainder,thirdRemainder,columns_outside d hd s q hq]

private theorem omega_outside (d : Data) (hd : ValidData d) (s : Amplitude)
    (q : BoundaryPoint) (hq : q∉window d) (a b i : Fin 3) : omega d s q a b i=omega d 0 q a b i := by
  have he : (fun z=>frame d s z b) =ᶠ[𝓝 q] (fun z=>frame d 0 z b) := by
    apply (show ∀ᶠ z in 𝓝 q, z∉window d from
      (window_compact d hd).isClosed.isOpen_compl.mem_nhds hq).mono
    intro z hz
    dsimp only
    rw [frame_outside d hd s z hz]
  unfold omega
  rw [he.fderiv_eq,frame_outside d hd s q hq]

private theorem collar_outside (d : Data) (hd : ValidData d) (s : Amplitude)
    (p : Point) (hp : boundaryPoint p∉window d) :
    correctionValue (collar d s) p=correctionValue (staticBackground d) p := by
  have ht (a i : Fin 3) : theta d s (boundaryPoint p) a i=theta d 0 (boundaryPoint p) a i := by
    simp only [theta,frame_outside d hd s _ hp,columns_outside d hd s _ hp]
  rw [←collar_zero d]
  apply Prod.ext <;> funext i k <;>
    simp only [correctionValue,collar,extendCovector,ht,omega_outside d hd s _ hp]

private theorem map_outside (d : Data) (hd : ValidData d) (s : Amplitude)
    (p : Point) (hp : boundaryPoint p∉window d) : collarMap d s p=p := by
  have he := sub_eq_zero.mp (displacement_zero_outside d hd s (boundaryPoint p) hp)
  simp only [collarMap,he]
  ext i; fin_cases i <;> rfl

private theorem inverse_outside (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (p : Point) (hp : boundaryPoint p∉window d) :
    Function.invFun (collarMap d s) p=p := by
  have he := Function.leftInverse_invFun hg.1.injective p
  rwa [map_outside d hd s p hp] at he

private theorem outside_open (d : Data) (hd : ValidData d) :
    IsOpen {p : Point | boundaryPoint p∉window d} := by
  apply (window_compact d hd).isClosed.isOpen_compl.preimage
  apply continuous_pi; intro i; fin_cases i <;> exact continuous_apply _

theorem physical_collar_outside (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (p : Point) (hp : boundaryPoint p∉window d) :
    correctionValue (physicalCollar d s) p=correctionValue (staticBackground d) p := by
  have hi : Function.invFun (collarMap d s) =ᶠ[𝓝 p] id :=
    (show ∀ᶠ q in 𝓝 p, boundaryPoint q∉window d from (outside_open d hd).mem_nhds hp).mono
      (fun q hq=>inverse_outside d hd s hg q hq)
  have hder : fderiv ℝ (Function.invFun (collarMap d s)) p=fderiv ℝ id p := hi.fderiv_eq
  have hval := inverse_outside d hd s hg p hp
  have he : correctionValue (physicalCollar d s) p=correctionValue (collar d s) p := by
    apply Prod.ext <;> funext i k <;>
      simp [correctionValue,physicalCollar,correctionPullback,oneFormPullback,hval,hder,
        coordinateVector,Pi.single_apply]
  exact he.trans (collar_outside d hd s p hp)

theorem approximation_outside (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (p : Point) (hp : boundaryPoint p∉window d) :
    correctionValue (approximation d s) p=correctionValue (staticBackground d) p := by
  have he := physical_collar_outside d hd s hg p hp
  have hA := congrArg Prod.fst he
  have hPhi := congrArg Prod.snd he
  dsimp only [correctionValue] at hA hPhi
  apply Prod.ext <;> funext i k <;>
    simp only [correctionValue,approximation,hA,hPhi,Pi.smul_apply,Pi.add_apply,smul_eq_mul] <;> ring


/-- Both actual physical fields are static on a neighborhood outside the fixed window. -/
theorem fields_near_outside (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (p : Point) (hp : boundaryPoint p∉window d) :
    (fun q=>correctionValue (physicalCollar d s) q) =ᶠ[𝓝 p]
      (fun q=>correctionValue (staticBackground d) q) ∧
    (fun q=>correctionValue (approximation d s) q) =ᶠ[𝓝 p]
      (fun q=>correctionValue (staticBackground d) q) := by
  have ho : ∀ᶠ q in 𝓝 p, boundaryPoint q∉window d := (outside_open d hd).mem_nhds hp
  exact ⟨ho.mono (fun q hq=>physical_collar_outside d hd s hg q hq),
    ho.mono (fun q hq=>approximation_outside d hd s hg q hq)⟩

/-- All seven actual source rows vanish outside the spatial window on the half-space. -/
theorem source_outside_zero (d : Data) (hd : ValidData d) (hs : ScalarSmooth d)
    (hS1 : S1 d) (s : Amplitude) (hg : ValidGeometry d s) (p : Point)
    (hy : p∈halfSpace) (hp : boundaryPoint p∉window d) : approximationSource d s p=0 := by
  have he : approximationSource d s p=source (staticBackground d) p :=
    KWTargetFermiCartesianResidual.source_congr_near _ _ p (fields_near_outside d hd s hg p hp).2
  rw [he,←approximation_zero d]
  exact approximationSource_zero d hs hS1 p hy

/-- The window is the actual compact, amplitude-independent BentSupport.window.
This assertion localizes support only; it does not assert finite weighted norm. -/
theorem spatial_support (d : Data) (hd : ValidData d) (hs : ScalarSmooth d)
    (hS1 : S1 d) (s : Amplitude) (hg : ValidGeometry d s) :
    Function.support (approximationSource d s) ∩ halfSpace ⊆
      {p : Point | boundaryPoint p∈window d} := by
  intro p hp
  by_contra h
  exact hp.1 (source_outside_zero d hd hs hS1 s hg p hp.2 h)

end KWTargetApproximationSpatialSupport
