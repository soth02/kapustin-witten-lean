import Input3OneSidedRatios
import Input3HeightWeightedMotion
open Set KWOneSided419 KWTargetPerturbation KWFprime255 Input3OneSidedFar
set_option autoImplicit false
noncomputable section
namespace Input3OneSidedAction

def clip (y s : ℝ) := min (max (y/2) s) (2*y)
noncomputable def frozen (μ y s : ℝ) := (rS1 (clip y s)/rS1 y)^μ

theorem clip_fix {y s : ℝ} (h : y/2≤s) (H : s≤2*y) : clip y s=s := by simp [clip,max_eq_right h,min_eq_left H]

theorem clip_bounds {y s : ℝ} (hy : 0<y) (hy4 : y≤4) (hs4 : s≤4) :
    y/2≤clip y s ∧ clip y s≤2*y ∧ clip y s≤4 := by
  refine ⟨le_min (le_max_left ..) (by linarith),min_le_right ..,(min_le_left ..).trans ?_⟩
  exact max_le (by linarith) hs4

theorem clip_increment (y s t : ℝ) : |clip y s-clip y t|≤|s-t| := by
  have hl := (abs_le.mp le_rfl : -|s-t|≤s-t ∧ s-t≤|s-t|)
  unfold clip
  rw [abs_le]
  simp only [min_def,max_def]
  split_ifs <;> constructor <;> linarith [hl.1,hl.2,abs_nonneg (s-t)]

private theorem smooth_lip {g : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ x∈Icc a b, DifferentiableAt ℝ g x)
    (hc : ContinuousOn (deriv g) (Icc a b)) :
    ∃ L : ℝ, 0<L ∧ ∀ s∈Icc a b, ∀ t∈Icc a b, |g s-g t|≤L*|s-t| := by
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  let L := 1+max B 0
  refine ⟨L,by dsimp [L];linarith [le_max_right B 0],?_⟩
  intro s hs t ht
  exact (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le hd
    (fun z hz => (hB z hz).trans (by dsimp [L];linarith [le_max_left B (0:ℝ)])) ht hs

theorem frozen_laws (μ : ℝ) : ∃ C : ℝ, 0<C ∧ ∀ y : ℝ, 0<y → y≤4 →
    (∀ s : ℝ, 0<s → s≤4 → |frozen μ y s|≤C) ∧
    (∀ s t : ℝ, 0<s → s≤4 → 0<t → t≤4 →
      |frozen μ y s-frozen μ y t|≤C*(|s-t|/y)) := by
  let a : ℝ := 1/8
  let E := Icc a 8
  let f := fun u : ℝ => u^μ
  have deriv' (u : ℝ) (hu : 0<u) : HasDerivAt f (μ*u^(μ-1)) u :=
    Real.hasDerivAt_rpow_const (Or.inl hu.ne')
  have sint : ∀ u∈E, 0<u := fun u hu => (by norm_num [a] : 0<a).trans_le hu.1
  have df : ContinuousOn (deriv f) E := by
    have hpow' : ContinuousOn (fun u : ℝ => u^(μ-1)) E := fun u hu =>
      (Real.hasDerivAt_rpow_const (p:=μ-1) (Or.inl (sint u hu).ne')).continuousAt.continuousWithinAt
    exact (continuousOn_const.mul hpow').congr (fun u hu => (deriv' u (sint _ hu)).deriv)
  obtain ⟨P,hP,hpow⟩ := smooth_lip (fun u hu => (deriv' u (sint _ hu)).differentiableAt) df
  have fcont : ContinuousOn f E := fun u hu => (deriv' u (sint _ hu)).continuousAt.continuousWithinAt
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn fcont
  obtain ⟨L,hL,hLip⟩ := smooth_lip (a:=(0:ℝ)) (b:=4) (g:=rS1)
    (fun u _ => (rS1_contDiff (n:=1)).differentiable (by norm_num) u)
    ((rS1_contDiff (n:=2)).continuous_deriv (by norm_num)).continuousOn
  let C := 1+max M (4*P*L)
  have hC : 0<C := by dsimp [C];linarith [le_max_right M (4*P*L),mul_pos hP hL]
  have hCM : M≤C := by dsimp [C];linarith [le_max_left M (4*P*L)]
  have hCL : 4*P*L≤C := by dsimp [C];linarith [le_max_right M (4*P*L)]
  refine ⟨C,hC,?_⟩
  intro y hy hy4
  have hden := rS1_pos hy
  have hyb := radius_bounds hy hy4
  have xrange {s : ℝ} (hs : s≤4) : rS1 (clip y s)/rS1 y∈E := by
    obtain ⟨hl,hu,h4⟩ := clip_bounds hy hy4 hs
    have hb := radius_bounds (by linarith : 0<clip y s) h4
    exact ⟨(le_div_iff₀ hden).mpr (by dsimp [a];linarith [hb.1,hyb.2]),
      (div_le_iff₀ hden).mpr (by linarith [hb.2,hyb.1])⟩
  refine ⟨fun s _ hs => (hM _ (xrange hs)).trans hCM,?_⟩
  intro s t _ hs _ ht
  apply (hpow _ (xrange hs) _ (xrange ht)).trans
  rw [←sub_div,abs_div,abs_of_pos hden]
  have hsB := clip_bounds hy hy4 hs
  have htB := clip_bounds hy hy4 ht
  have hK := (hLip _ ⟨by linarith [hsB.1],hsB.2.2⟩ _ ⟨by linarith [htB.1],htB.2.2⟩).trans
    (mul_le_mul_of_nonneg_left (clip_increment y s t) hL.le)
  have hn : 0≤L*|s-t| := mul_nonneg hL.le (abs_nonneg _)
  calc
    _ ≤ P*(L*|s-t|/rS1 y) := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hK hden.le) hP.le
    _ ≤ P*(4*(L*|s-t|)/y) := by
      apply mul_le_mul_of_nonneg_left _ hP.le
      apply (div_le_div_iff₀ hden hy).mpr
      exact (mul_le_mul_of_nonneg_left (by linarith [hyb.1] : y≤4*rS1 y) hn).trans_eq (by ring)
    _ = (4*P*L)*(|s-t|/y) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hCL (div_nonneg (abs_nonneg _) hy.le)

end Input3OneSidedAction