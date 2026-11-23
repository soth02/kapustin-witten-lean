import FrameSmoothness

/-! The actual frame connection is smooth through the root loci. Its fderiv
is differentiated from the constructed frame, not prescribed independently. -/
noncomputable section
namespace KWTargetFrameConnectionSmoothness
open KWTargetApproximation
open scoped ContDiff

private theorem frame_vector_smooth (d : Data) (hd : ValidData d)
    (s : Amplitude) (hg : ValidGeometry d s) (a : Fin 3) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun q => frame d s q a) := by
  have hf := KWTargetFrameSmoothness.frame_smooth d hd s
    (fun q => (hg.2.2.2.2.2.2 q).2)
  apply contDiff_pi.mpr
  intro i
  exact (contDiff_apply ℝ ℝ a).comp ((contDiff_apply ℝ (Fin 3 → ℝ) i).comp hf)

theorem omega_smooth (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (a b i : Fin 3) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun q => omega d s q a b i) := by
  have ha := frame_vector_smooth d hd s hg a
  have hb := frame_vector_smooth d hd s hg b
  have hdv : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun q => fderiv ℝ (fun z => frame d s z b) q (basis i)) :=
    (hb.fderiv_right (by simp)).clm_apply contDiff_const
  unfold omega dot
  apply ContDiff.sum
  intro j _
  exact ((contDiff_apply ℝ ℝ j).comp ha).mul ((contDiff_apply ℝ ℝ j).comp hdv)

theorem omega_continuous (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (a b i : Fin 3) :
    Continuous (fun q => omega d s q a b i) :=
  (omega_smooth d hd s hg a b i).continuous

end KWTargetFrameConnectionSmoothness
