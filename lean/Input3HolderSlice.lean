import Input3HolderRadial
import Mathlib.MeasureTheory.Function.L2Space

set_option autoImplicit false
open MeasureTheory Set CubeOrthogonality1160 Input3HolderRadial
namespace Input3HolderSlice

noncomputable def cube : Measure Space := volume.restrict (Q 3)
noncomputable def l2 (f : Space → ℝ) := (∫ x, f x ^ 2 ∂cube)^(1/2:ℝ)
noncomputable def factor : ℝ := (2:ℝ)^(1/3:ℝ) * (10*unitVolume)^(1/2:ℝ)

private theorem radial_nonneg {t : ℝ} (ht : 0 < t) (x : Space) : 0 ≤ radial t x :=
  Real.rpow_nonneg (le_max_of_le_left ht.le) _

private theorem radial_lp {t : ℝ} (ht : 0 < t) : MemLp (radial t) 2 cube := by
  have hc : Continuous (radial t) := (continuous_const.max continuous_norm).rpow_const
    (fun x => Or.inl (ht.trans_le (le_max_left _ ‖x‖)).ne')
  exact (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr (radial_sq ht).1.integrableOn

private theorem radial_l2 {t : ℝ} (ht : 0 < t) :
    l2 (radial t) ≤ (10*unitVolume)^(1/2:ℝ) * t^(-(1/6):ℝ) := by
  have hi := integral_mono_measure (μ := cube) (ν := volume)
    (f := fun x => radial t x ^ 2) Measure.restrict_le_self
    (Filter.Eventually.of_forall (fun x => sq_nonneg _)) (radial_sq ht).1
  rw [(radial_sq ht).2] at hi
  unfold l2
  apply (Real.rpow_le_rpow (integral_nonneg (fun _ => sq_nonneg _)) hi (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq
  rw [Real.mul_rpow (mul_nonneg (by norm_num) unitVolume_pos.le) (Real.rpow_nonneg ht.le _),
    ← Real.rpow_mul ht.le]
  norm_num

private theorem cauchy {f g : Space → ℝ} (hf : MemLp f 2 cube) (hg : MemLp g 2 cube)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) :
    ∫ x, f x * g x ∂cube ≤ l2 f * l2 g := by
  simpa [l2] using integral_mul_le_Lp_mul_Lq_of_nonneg (μ := cube) Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall hf0) (Filter.Eventually.of_forall hg0) (by norm_num; exact hf) (by norm_num; exact hg)

theorem point_bound {t : ℝ} (ht : 0 < t) (x : Space) :
    (‖x‖+t)^(1/3:ℝ) ≤ (2:ℝ)^(1/3:ℝ) * radial t x * (t^2 + ‖x‖^2) := by
  let m := max t ‖x‖
  have hm : 0 < m := ht.trans_le (le_max_left _ _)
  have hsum : ‖x‖+t ≤ 2*m := by linarith [le_max_left t ‖x‖,le_max_right t ‖x‖]
  have hsq : m^2 ≤ t^2 + ‖x‖^2 := by rcases le_total t ‖x‖ with h|h <;>
    simp only [m,max_eq_right h,max_eq_left h] <;> nlinarith [sq_nonneg t,sq_nonneg ‖x‖]
  have hr : m^(-(5/3):ℝ) * m^2 = m^(1/3:ℝ) := by
    rw [← Real.rpow_natCast,← Real.rpow_add hm]; norm_num
  calc
    _ ≤ (2*m)^(1/3:ℝ) := Real.rpow_le_rpow (by positivity) hsum (by norm_num)
    _ = (2:ℝ)^(1/3:ℝ) * radial t x * m^2 := by
      rw [Real.mul_rpow (by norm_num) hm.le, mul_assoc]
      change _ = _ * (m^(-(5/3):ℝ) * m^2)
      rw [hr]
    _ ≤ _ := mul_le_mul_of_nonneg_left hsq (mul_nonneg (by positivity) (radial_nonneg ht _))

noncomputable def moment (f : Space → ℝ) (x : Space) := ‖x‖^2 * f x

/-- A genuine cube integral bounded by the two physical L² norms; the
weight restores height integrability at the source. -/
theorem slice {t A B : ℝ} (ht : 0 < t) {f : Space → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hf : MemLp f 2 cube) (hm : MemLp (moment f) 2 cube)
    (ha : l2 f ≤ A * t^(-(5/2):ℝ)) (hb : l2 (moment f) ≤ B * t^(-(1/2):ℝ)) :
    Integrable (fun x => (‖x‖+t)^(1/3:ℝ) * f x) cube ∧
    (∫ x, (‖x‖+t)^(1/3:ℝ) * f x ∂cube) ≤ factor * (A+B) * t^(-(2/3):ℝ) := by
  let g := radial t
  let d := (2:ℝ)^(1/3:ℝ)
  have hd : 0 ≤ d := Real.rpow_nonneg (by norm_num) _
  have hz (x : Space) : 0 ≤ moment f x := mul_nonneg (sq_nonneg _) (hf0 _)
  have hg := radial_lp ht
  have hfg : Integrable (fun x => g x * f x) cube := hg.integrable_mul hf
  have hgm : Integrable (fun x => g x * moment f x) cube := hg.integrable_mul hm
  let M (x : Space) := d * (t^2 * (g x * f x) + g x * moment f x)
  have hM : Integrable M cube := ((hfg.const_mul (t^2)).add hgm).const_mul d
  have hl (x : Space) : (‖x‖+t)^(1/3:ℝ) * f x ≤ M x := by
    apply (mul_le_mul_of_nonneg_right (point_bound ht x) (hf0 x)).trans_eq
    unfold M d g moment
    ring
  have hn (x : Space) : 0 ≤ (‖x‖+t)^(1/3:ℝ) * f x := mul_nonneg
    (Real.rpow_nonneg (add_nonneg (norm_nonneg _) ht.le) _) (hf0 x)
  have hi : Integrable (fun x => (‖x‖+t)^(1/3:ℝ) * f x) cube :=
    hM.mono' (((continuous_norm.add continuous_const).measurable.pow_const (1/3:ℝ)).aestronglyMeasurable.mul
      hf.aestronglyMeasurable) (Filter.Eventually.of_forall (fun x => by
        rw [Real.norm_eq_abs,abs_of_nonneg (hn x)]; exact hl x))
  refine ⟨hi,(integral_mono hi hM hl).trans ?_⟩
  have hI : (∫ x, M x ∂cube) = d * (t^2 * (∫ x, g x * f x ∂cube) + ∫ x, g x * moment f x ∂cube) := by
    unfold M; rw [integral_const_mul,integral_add (hfg.const_mul _) hgm,integral_const_mul]
  rw [hI]
  have hpre (v : Space → ℝ) (hv : MemLp v 2 cube) (hv0 : ∀ x, 0 ≤ v x) (L : ℝ)
      (hL : l2 v ≤ L) : (∫ x, g x * v x ∂cube) ≤
        ((10*unitVolume)^(1/2:ℝ) * t^(-(1/6):ℝ)) * L :=
    (cauchy hg hv (radial_nonneg ht) hv0).trans
      (mul_le_mul (radial_l2 ht) hL (by exact Real.rpow_nonneg (integral_nonneg (fun _ => sq_nonneg _)) _)
        (mul_nonneg (Real.rpow_nonneg (mul_nonneg (by norm_num) unitVolume_pos.le) _)
          (Real.rpow_nonneg ht.le _)))
  apply (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (hpre f hf hf0 _ ha) (sq_nonneg t))
    (hpre (moment f) hm hz _ hb)) hd).trans_eq
  have e1 : t^2 * t^(-(5/2):ℝ) = t^(-(1/2):ℝ) := by
    rw [← Real.rpow_natCast,← Real.rpow_add ht]; norm_num
  have e2 : t^(-(1/6):ℝ) * t^(-(1/2):ℝ) = t^(-(2/3):ℝ) := by
    rw [← Real.rpow_add ht]; norm_num
  unfold d factor
  rw [← e2,← e1]
  ring

end Input3HolderSlice
