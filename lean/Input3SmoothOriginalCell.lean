import Input3FiniteDimg920
import Consumer368

open Set KWTargetPerturbation
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace Input3SineImage

theorem in_ball {p : Point} (hp : p ∈ KWMW268.Q0box 0) : p ∈ Metric.closedBall (0 : Point) 4 := by
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change ‖p 3‖ ≤ 4
    rw [Real.norm_eq_abs,abs_of_pos hp.2.1]; exact hp.2.2.le
  · have h := hp.1 j
    have ha : KWMW268.a 0 = 3 := by norm_num [KWMW268.a]
    rw [ha] at h
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [h.1,h.2]

/-- Global C¹ on this concrete bounded cell supplies the inclusive
scale-y Hölder bound, including all pairs at the allowed threshold. -/
theorem smooth_rho {f : Point → KWFmu370.St} (hf : ContDiff ℝ 1 f) :
    ∃ C : ℝ, 0 ≤ C ∧ KWFprime255.RhoBound C f := by
  let K := Metric.closedBall (0 : Point) 4
  obtain ⟨A,hA⟩ := (isCompact_closedBall (0:Point) 4).exists_bound_of_continuousOn hf.continuous.continuousOn
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:Point) 4).exists_bound_of_continuousOn
    (hf.continuous_fderiv le_rfl).continuousOn
  let C := max (max A 0) (4 * max B 0)
  have hc : 0 ≤ C := (le_max_right A 0).trans (le_max_left ..)
  refine ⟨C,hc,fun p hp => (hA p (in_ball hp)).trans ((le_max_left A 0).trans (le_max_left ..)),?_⟩
  intro p hp q hq hdist
  have he := (convex_closedBall (0:Point) (4:ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hf.differentiable le_rfl z) hB (in_ball hq) (in_ball hp)
  let t := dist p q / p 3
  have ht : 0 ≤ t := div_nonneg dist_nonneg hp.2.1.le
  have h1 : t ≤ 1 := (div_le_one hp.2.1).mpr (by linarith [hp.2.1])
  have hpow : t ≤ t^(1/3:ℝ) := Real.self_le_rpow_of_le_one ht h1 (by norm_num)
  have heq : t * p 3 = dist p q := div_mul_cancel₀ _ hp.2.1.ne'
  rw [← dist_eq_norm] at he
  exact he.trans (calc
    B * dist p q ≤ max B 0 * dist p q := mul_le_mul_of_nonneg_right (le_max_left ..) dist_nonneg
    _ = (max B 0 * p 3) * t := by rw [← heq]; ring
    _ ≤ (4*max B 0) * t := mul_le_mul_of_nonneg_right (by nlinarith [le_max_right B 0,hp.2.2]) ht
    _ ≤ C * t^(1/3:ℝ) := mul_le_mul (le_max_right ..) hpow ht hc)

theorem five_rho {f : Point → KWFmu370.St} (hf : ContDiff ℝ ∞ f) :
    ∃ C : ℝ, 0 ≤ C ∧ KWFprime255.RhoBound C f ∧
      ∀ i : Fin 4, KWFprime255.RhoBound C (KWXprimeU1.RhoD f i) := by
  have hr (i : Fin 4) : ContDiff ℝ 1 (KWXprimeU1.RhoD f i) :=
    (contDiff_apply ℝ ℝ 3).smul ((hf.fderiv_right (m:=1)
      (by exact WithTop.coe_le_coe.mpr (le_top : (1:ℕ∞)+1 ≤ ⊤))).clm_apply contDiff_const)
  obtain ⟨A,hA,fA⟩ := smooth_rho (hf.of_le (by exact WithTop.coe_le_coe.mpr (le_top : (1:ℕ∞) ≤ ⊤)))
  choose B hB fB using fun i => smooth_rho (hr i)
  have mono {C D : ℝ} {g : Point → KWFmu370.St} (hc : KWFprime255.RhoBound C g) (hcd : C ≤ D) :
      KWFprime255.RhoBound D g :=
    ⟨fun p hp => (hc.1 p hp).trans hcd, fun p hp q hq h => (hc.2 p hp q hq h).trans
      (mul_le_mul_of_nonneg_right hcd (Real.rpow_nonneg (div_nonneg dist_nonneg hp.2.1.le) _))⟩
  have hb := Finset.sum_nonneg (s:=Finset.univ) (fun i _ => hB i)
  exact ⟨A+∑ i,B i,add_nonneg hA hb,mono fA (by linarith),
    fun i => mono (fB i) (by linarith [Finset.single_le_sum (fun j _ => hB j) (Finset.mem_univ i)])⟩

end Input3SineImage
