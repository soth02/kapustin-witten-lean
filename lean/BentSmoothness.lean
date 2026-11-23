import TwoStrandApproximation
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Actual parameter-dependent smoothness of the two-strand construction.
All statements use the literal Fermi maps and height cutoffs; no derivative
jet or geometric-validity predicate is supplied. Inverse smoothness and
the uniform smallness estimate are separate obligations. -/
noncomputable section
namespace KWTargetBentSmoothness
open KWTargetApproximation KWTargetPerturbation
open scoped ContDiff

private theorem vec3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b c : E → ℝ} (ha : ContDiff ℝ (∞ : WithTop ℕ∞) a)
    (hb : ContDiff ℝ (∞ : WithTop ℕ∞) b) (hc : ContDiff ℝ (∞ : WithTop ℕ∞) c) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun x => ![a x,b x,c x]) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact ha
  · exact hb
  · exact hc

private theorem vec4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b c e : E → ℝ} (ha : ContDiff ℝ (∞ : WithTop ℕ∞) a)
    (hb : ContDiff ℝ (∞ : WithTop ℕ∞) b) (hc : ContDiff ℝ (∞ : WithTop ℕ∞) c)
    (he : ContDiff ℝ (∞ : WithTop ℕ∞) e) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun x => ![a x,b x,c x,e x]) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact ha
  · exact hb
  · exact hc
  · exact he

theorem alpha_pos (d : Data) (s : Amplitude) (j : Fin 2) (t : ℝ) :
    0 < alpha d s j t := by
  unfold alpha
  positivity

theorem joint_fermi_smooth (d : Data) (hd : ValidData d) (j : Fin 2) :
    ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun z : Amplitude × BoundaryPoint => fermiMap d z.1 j z.2) := by
  have hf := (hd.2.2.2.2.2.1 j).1
  have hdf : ContDiff ℝ (∞ : WithTop ℕ∞) (deriv (d.profile j)) :=
    (contDiff_infty_iff_deriv.mp hf).2
  have hs : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun z : Amplitude × BoundaryPoint => z.1 j) :=
    (contDiff_apply ℝ ℝ j).comp contDiff_fst
  have hq (i : Fin 3) : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun z : Amplitude × BoundaryPoint => z.2 i) :=
    (contDiff_apply ℝ ℝ i).comp contDiff_snd
  have hp := hf.comp (hq 0)
  have hv := hs.mul (hdf.comp (hq 0))
  have ha : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun z : Amplitude × BoundaryPoint => alpha d z.1 j (z.2 0)) := by
    unfold alpha
    exact (contDiff_const.add (hv.pow 2)).sqrt (fun z => by positivity)
  have hi : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun z : Amplitude × BoundaryPoint => (alpha d z.1 j (z.2 0))⁻¹) :=
    ha.inv (fun z => ne_of_gt (alpha_pos d z.1 j (z.2 0)))
  unfold fermiMap gamma normal
  exact ((vec3 (hq 0) contDiff_const (hs.mul hp)).add
    (((hq 1).sub contDiff_const).smul contDiff_const)).add
    ((hq 2).smul (hi.smul (vec3 (by simpa only [neg_mul] using hv.neg)
      contDiff_const contDiff_const)))

theorem joint_psi_smooth (d : Data) (hd : ValidData d) :
    ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun z : Amplitude × BoundaryPoint => psi d z.1 z.2) := by
  have hf := joint_fermi_smooth d hd
  have hcut (j : Fin 2) := (hd.2.2.2.2.2.2.1 j).1
  unfold psi
  apply contDiff_snd.add
  apply ContDiff.sum
  intro j _
  exact ((hcut j).comp (((contDiff_apply ℝ ℝ 1).comp contDiff_snd).prodMk
    ((contDiff_apply ℝ ℝ 2).comp contDiff_snd))).smul ((hf j).sub contDiff_snd)

theorem collar_smooth (d : Data) (hd : ValidData d) (s : Amplitude) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (collarMap d s) := by
  have hj := joint_psi_smooth d hd
  have hb : ContDiff ℝ (∞ : WithTop ℕ∞) (boundaryPoint : Point → BoundaryPoint) :=
    vec3 (contDiff_apply ℝ ℝ 0) (contDiff_apply ℝ ℝ 1) (contDiff_apply ℝ ℝ 2)
  have hc : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun p : Point => psi d s (boundaryPoint p)) := by
    exact hj.comp (contDiff_const.prodMk hb)
  unfold collarMap extendPoint
  exact vec4 ((contDiff_apply ℝ ℝ 0).comp hc) ((contDiff_apply ℝ ℝ 1).comp hc)
    ((contDiff_apply ℝ ℝ 2).comp hc) (contDiff_apply ℝ ℝ 3)

theorem alignment_smooth (d : Data) (hd : ValidData d) (s : Amplitude) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (alignment d s) := by
  have hj := joint_psi_smooth d hd
  have hh := hd.2.2.2.2.2.2.2.2.1
  have hb : ContDiff ℝ (∞ : WithTop ℕ∞) (boundaryPoint : Point → BoundaryPoint) :=
    vec3 (contDiff_apply ℝ ℝ 0) (contDiff_apply ℝ ℝ 1) (contDiff_apply ℝ ℝ 2)
  have hc : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun p : Point => psi d ((d.heightCutoff (p 3)) • s) (boundaryPoint p)) := by
    exact hj.comp (((hh.comp (contDiff_apply ℝ ℝ 3)).smul contDiff_const).prodMk hb)
  unfold alignment extendPoint
  exact vec4 ((contDiff_apply ℝ ℝ 0).comp hc) ((contDiff_apply ℝ ℝ 1).comp hc)
    ((contDiff_apply ℝ ℝ 2).comp hc) (contDiff_apply ℝ ℝ 3)

end KWTargetBentSmoothness
