import OneSided419
import Input3DefiningWeightDifference
import Input3WeightedFarMoment
open KWTargetPerturbation KWOneSided419 MeasureTheory Set
set_option autoImplicit false
noncomputable section
namespace Input3OneSidedFar

theorem radius_bounds {y : ℝ} (hy : 0<y) (h4 : y≤4) : y/4 ≤ rS1 y ∧ rS1 y ≤ y := by
  by_cases h : y≤1
  · rw [rS1_lo h]; exact ⟨by linarith,le_rfl⟩
  · refine ⟨by linarith [rS1_ge_one (lt_of_not_ge h).le],?_⟩
    unfold rS1
    nlinarith only [mul_nonneg (Real.smoothTransition.nonneg (y-1)) (sub_nonneg.mpr (lt_of_not_ge h).le)]

noncomputable def factor (μ : ℝ) (p q : Point) := (rS1 (q 3)/rS1 (p 3))^μ

theorem measurable_factor (μ : ℝ) (p : Point) : Measurable (factor μ p) :=
  (((rS1_contDiff (n:=1)).continuous.measurable.comp (measurable_pi_apply (3:Fin 4))).div_const _).pow_const _

theorem factor_mul (μ : ℝ) {p P q : Point} (hp : p∈KWMW272.Slab)
    (hP : P∈KWMW272.Slab) (hq : q∈KWMW272.Slab) :
    factor μ p q = factor μ p P * factor μ P q := by
  unfold factor
  rw [←Real.mul_rpow (div_pos (rS1_pos hP.1) (rS1_pos hp.1)).le (div_pos (rS1_pos hq.1) (rS1_pos hP.1)).le]
  congr 1
  field_simp [(rS1_pos hP.1).ne',(rS1_pos hp.1).ne']
  ring

theorem ratio_le {μ y s : ℝ} (hm : -1≤μ) (hm' : μ≤1) (hy : 0<y) (hs : 0<s)
    (hy4 : y≤4) (hs4 : s≤4) : (rS1 s/rS1 y)^μ ≤ 4*Input3WeightedFar.weight μ y s := by
  let b := (rS1 s / s) / (rS1 y / y)
  have by0 : 0<rS1 y/y := div_pos (rS1_pos hy) hy
  have bs0 : 0<rS1 s/s := div_pos (rS1_pos hs) hs
  have b0 : 0<b := div_pos bs0 by0
  have bounds (u : ℝ) (hu : 0<u) (h4 : u≤4) : 1/4≤rS1 u/u ∧ rS1 u/u≤1 :=
    ⟨(le_div_iff₀ hu).mpr (by linarith [(radius_bounds hu h4).1]), (div_le_one hu).mpr (radius_bounds hu h4).2⟩
  have byb := bounds y hy hy4
  have bsb := bounds s hs hs4
  have b4 : b≤4 := (div_le_iff₀ by0).mpr (by linarith [byb.1,bsb.2])
  have bmin : 1/4≤b := (le_div_iff₀ by0).mpr (by linarith [bsb.1,byb.2])
  have hb : b^μ ≤ 4 := by
    by_cases hz : 1≤b
    · exact (Real.rpow_le_rpow_of_exponent_le hz hm').trans (by simpa only [Real.rpow_one] using b4)
    · apply (Real.rpow_le_rpow_of_exponent_ge b0 (lt_of_not_ge hz).le hm).trans
      rw [Real.rpow_neg_one,←one_div]; exact (div_le_iff₀ b0).mpr (by linarith)
  have he : rS1 s/rS1 y = b*(s/y) := by dsimp [b]; field_simp [hy.ne',hs.ne',(rS1_pos hy).ne']; ring
  rw [he,Real.mul_rpow b0.le (div_pos hs hy).le,Input3WeightedFar.weight,max_eq_left hs.le]
  exact mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg (div_pos hs hy).le _)

theorem relative_change : ∃ C : ℝ, 0<C ∧ ∀ μ y s : ℝ, -1≤μ → μ≤1 →
    0<y → y≤4 → 0<s → s≤4 → 2*y/3≤s →
    |(rS1 s/rS1 y)^μ-1| ≤ C*(|s-y|/y) := by
  have hc := (rS1_contDiff (n:=2)).continuous_deriv (by norm_num)
  obtain ⟨B,hB⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=4)).bddAbove_image hc.norm.continuousOn
  let L := 1 + max 0 B
  have hL : 0<L := by dsimp [L]; linarith [le_max_left (0:ℝ) B]
  have H {y s : ℝ} (hy : y∈Icc (0:ℝ) 4) (hs : s∈Icc (0:ℝ) 4) :
      |rS1 s-rS1 y|≤L*|s-y| := by
    apply (convex_Icc (0:ℝ) 4).norm_image_sub_le_of_norm_deriv_le
      (fun x _ => (rS1_contDiff (n:=1)).differentiable (by norm_num) x) _ hy hs
    intro x hx
    exact (hB (mem_image_of_mem _ hx)).trans (by dsimp [L];linarith [le_max_right (0:ℝ) B])
  refine ⟨24*L,by positivity,?_⟩
  intro μ y s hm hm' hy hy4 hs hs4 hhalf
  have hsy := rS1_pos hy
  have hyB := radius_bounds hy hy4
  have hsB := radius_bounds hs hs4
  have hrat : 1/6≤rS1 s/rS1 y := (le_div_iff₀ hsy).mpr (by linarith [hsB.1,hyB.2])
  apply (Input3WeightedNear.rpow_difference hrat hm hm').trans
  rw [show rS1 s/rS1 y-1 = (rS1 s-rS1 y)/rS1 y by field_simp,abs_div,abs_of_pos hsy]
  have hratio : |rS1 s-rS1 y|/rS1 y ≤ 4*L*(|s-y|/y) := by
    rw [show 4*L*(|s-y|/y)=4*(L*|s-y|)/y by ring]
    apply (div_le_div_iff₀ hsy hy).mpr
    apply (mul_le_mul_of_nonneg_right (H ⟨hy.le,hy4⟩ ⟨hs.le,hs4⟩) hy.le).trans
    calc
      _ ≤ (L*|s-y|)*(4*rS1 y) := mul_le_mul_of_nonneg_left (by linarith [hyB.1]) (mul_nonneg hL.le (abs_nonneg _))
      _ = _ := by ring
  linarith only [hratio]

end Input3OneSidedFar