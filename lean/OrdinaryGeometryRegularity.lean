import OrdinaryDirections
import JointApproximation
noncomputable section
namespace KWOrdinaryGeometryRegularity
open KWTargetApproximation KWTargetPerturbation KWOrdinaryDirections
open KWTargetJointApproximation KWTargetJointInverse
open Set KWMinimumTarget
open scoped ContDiff

/-- The actual inverse-frame directions and frame connection, at the actual
reference point. These definitions are meaningful and smooth also at y=0. -/
def coefficients (d : Data) (s : Amplitude) (p : Point) :=
  ((fun a : Fin 3=>direction d s p a),
    (fun a b k : Fin 3=>directionalOmega d s p a b k))

private theorem partial_smooth_at {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F → G} {s : E} {q : F}
    (hf : ContDiffAt ℝ (∞ : WithTop ℕ∞) (Function.uncurry f) (s,q)) :
    ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (fun z : E × F => fderiv ℝ (f z.1) z.2) (s,q) := by
  have ht : ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (fun z : (E × F) × F => f z.1.1 z.2) ((s,q),q) :=
    hf.comp ((s,q),q) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact ht.fderiv contDiffAt_snd (by simp)

private theorem boundary_smooth :
    ContDiff ℝ (∞ : WithTop ℕ∞) (boundaryPoint : Point → BoundaryPoint) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact contDiff_apply ℝ ℝ 0
  · exact contDiff_apply ℝ ℝ 1
  · exact contDiff_apply ℝ ℝ 2

private theorem coefficient_smooth_at (d : Data) (hd : ValidData d) (s : Amplitude)
    (p : Point) (hg : ValidGeometry d s)
    (hi : ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (fun z : Amplitude × Point => Function.invFun (collarMap d z.1) z.2)
        (s,collarMap d s p)) :
    ContDiffAt ℝ (∞ : WithTop ℕ∞) (Function.uncurry (coefficients d)) (s,p) := by
  have hb : ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (fun z : Amplitude × Point => (z.1,boundaryPoint z.2)) (s,p) :=
    contDiffAt_fst.prodMk (boundary_smooth.contDiffAt.comp _ contDiffAt_snd)
  have hF := (joint_collar_smooth d hd).contDiffAt (x := (s,p))
  have hpartial : ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (fun z : Amplitude × Point => fderiv ℝ (Function.invFun (collarMap d z.1)) z.2)
      (s,collarMap d s p) :=
    partial_smooth_at (f := fun s' p'=>Function.invFun (collarMap d s') p') hi
  have hL : ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (fun z : Amplitude × Point => fderiv ℝ (Function.invFun (collarMap d z.1))
        (collarMap d z.1 z.2)) (s,p) :=
    by
      have hh:=hpartial.comp (s,p) (contDiffAt_fst.prodMk hF)
      exact hh
  have hframe (a : Fin 3) : ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (fun z : Amplitude × Point => physicalFrame d z.1 z.2 a) (s,p) := by
    have hh := (frame_joint_smooth_at d hd s (boundaryPoint p) hg a).comp (s,p) hb
    apply contDiffAt_pi.mpr
    intro i
    fin_cases i
    · change ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun z : Amplitude × Point=>frame d z.1 (boundaryPoint z.2) a 0) (s,p)
      exact (contDiff_apply ℝ ℝ 0).contDiffAt.comp _ hh
    · change ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun z : Amplitude × Point=>frame d z.1 (boundaryPoint z.2) a 1) (s,p)
      exact (contDiff_apply ℝ ℝ 1).contDiffAt.comp _ hh
    · change ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun z : Amplitude × Point=>frame d z.1 (boundaryPoint z.2) a 2) (s,p)
      exact (contDiff_apply ℝ ℝ 2).contDiffAt.comp _ hh
    · exact contDiffAt_const
  have hE4 (a : Fin 3) : ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (fun z : Amplitude × Point => direction4 d z.1 z.2 a) (s,p) :=
    hL.clm_apply (hframe a)
  have hE (a : Fin 3) : ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (fun z : Amplitude × Point => direction d z.1 z.2 a) (s,p) :=
    boundary_smooth.contDiffAt.comp _ (hE4 a)
  have hW (a b k : Fin 3) : ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (fun z : Amplitude × Point => directionalOmega d z.1 z.2 a b k) (s,p) := by
    change ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (fun z : Amplitude × Point=>∑i:Fin 3,direction d z.1 z.2 k i*omega d z.1 (boundaryPoint z.2) a b i) (s,p)
    apply ContDiffAt.sum
    intro i _
    have hh:=(omega_joint_smooth_at d hd s (boundaryPoint p) hg a b i).comp (s,p) hb
    exact ((contDiff_apply ℝ ℝ i).contDiffAt.comp _ (hE k)).mul hh
  exact (contDiffAt_pi.mpr hE).prodMk
    (contDiffAt_pi.mpr (fun a=>contDiffAt_pi.mpr (fun b=>contDiffAt_pi.mpr (hW a b))))

/-- A radius chosen before amplitudes and points. No scalar, root exclusion,
positive-height or desired coefficient bound is assumed. -/
theorem small_joint_coefficients (d : Data) (hd : ValidData d) :
    ∃rho : ℝ, 0<rho ∧ ∀s : Amplitude, amplitudeSize s<rho → ∀p : Point,
      ContDiffAt ℝ (∞ : WithTop ℕ∞) (Function.uncurry (coefficients d)) (s,p) := by
  obtain ⟨rg,hrg,hg⟩:=KWTargetSmallBendGeometry.small_bend_geometry d hd
  obtain ⟨ri,hri,hi⟩:=small_joint_inverse d hd
  refine ⟨min rg ri,lt_min hrg hri,?_⟩
  intro s hs p
  exact coefficient_smooth_at d hd s p (hg s (hs.trans_le (min_le_left _ _))).1
    (hi s (hs.trans_le (min_le_right _ _)) (collarMap d s p))

/-- Actual reference derivatives also retain joint C-infinity regularity;
their amplitude derivatives are therefore continuous on the same open set. -/
theorem small_joint_reference_jets (d : Data) (hd : ValidData d) :
    ∃rho : ℝ, 0<rho ∧ ∀s : Amplitude, amplitudeSize s<rho → ∀p : Point,
      ContDiffAt ℝ (∞ : WithTop ℕ∞)
        (fun z : Amplitude × Point=>fderiv ℝ (coefficients d z.1) z.2) (s,p) := by
  obtain ⟨rho,hrho,h⟩:=small_joint_coefficients d hd
  exact ⟨rho,hrho,fun s hs p=>partial_smooth_at (h s hs p)⟩
end KWOrdinaryGeometryRegularity
