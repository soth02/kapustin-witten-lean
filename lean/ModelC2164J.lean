import Main150J
import Laplacian490

set_option autoImplicit false
namespace KWModelC2164
open KWCoordinateLaplacian KWTargetApproximation KWEnergyStepC3AK083N361 KWF405Model150

def region (d : Data) (j : Fin 2) : Set Point :=
  {q : Point | 0 < q.2.2 ∧ Rp (center d j) q < d.a}

theorem planar_smooth (p : ℝ) : ContDiff ℝ 2 (planar2 p) := by
  exact (contDiff_fst.add contDiff_const).pow 2 |>.add (contDiff_fst.comp contDiff_snd |>.pow 2)

theorem radial_smooth (p : ℝ) : ContDiff ℝ 2 (radial2 p) := by
  exact ((contDiff_fst.sub contDiff_const).pow 2 |>.add
    (contDiff_fst.comp contDiff_snd |>.pow 2)).add
    (contDiff_snd.comp contDiff_snd |>.pow 2)

theorem radius_continuous (p : ℝ) : Continuous (Rp p) := by
  have he : Rp p = fun q => Real.sqrt (radial2 p q) := by
    funext q
    unfold Rp radial2 zeta
    congr 1
    simp [Complex.normSq_apply, pow_two]
  rw [he]
  exact (radial_smooth p).continuous.sqrt

theorem region_open (d : Data) (j : Fin 2) : IsOpen (region d j) := by
  exact (isOpen_lt continuous_const (continuous_snd.comp continuous_snd)).inter
    (isOpen_lt (radius_continuous (center d j)) continuous_const)

theorem planar_pos (d : Data) (ha : 0 < d.a) (j : Fin 2) (q : Point)
    (hq : q ∈ region d j) : 0 < planar2 (center d j) q := by
  rw [planar2_norm]
  exact sq_pos_of_pos (norm_pos_iff.mpr (other_factor_ne d j q ha hq.2))

theorem radial_pos (p : ℝ) (q : Point) (hy : 0 < q.2.2) : 0 < radial2 p q := by
  unfold radial2
  exact add_pos_of_nonneg_of_pos (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_pos_of_pos hy)

theorem model_contDiffOn (d : Data) (ha : 0 < d.a) (j : Fin 2) :
    ContDiffOn ℝ 2 (m d j) {q : Point | 0 < q.2.2 ∧ Rp (center d j) q < d.a} := by
  have hp : ContDiffOn ℝ 2 (fun q => Real.log (planar2 (center d j) q)) (region d j) :=
    (planar_smooth (center d j)).contDiffOn.log (fun q hq => ne_of_gt (planar_pos d ha j q hq))
  have hy : ContDiffOn ℝ 2 (fun q : Point => Real.log q.2.2) (region d j) :=
    (contDiff_snd.comp contDiff_snd).contDiffOn.log (fun q hq => ne_of_gt hq.1)
  have hr : ContDiffOn ℝ 2 (fun q => Real.log (radial2 (center d j) q)) (region d j) :=
    (radial_smooth (center d j)).contDiffOn.log (fun q hq => ne_of_gt (radial_pos _ q hq.1))
  have he : ContDiffOn ℝ 2 (expanded (center d j)) (region d j) :=
    ((contDiffOn_const.mul hp).add hy).add (contDiffOn_const.mul hr)
  exact he.congr (fun q hq => model_eq_expanded d j q hq.1)

theorem model_lap_ident (d : Data) (ha : 0 < d.a) (j : Fin 2) (q : Point)
    (hq : q ∈ region d j) :
    KWP7Ball459.lap (m d j ∘ KWIdent482.coords) (KWNamed454.vec q) = laplacian (m d j) q := by
  exact KWIdent490.lap_ident (m d j) q (region d j) (region_open d j) hq (model_contDiffOn d ha j)

end KWModelC2164
