import Input3OneSidedWeightScalars
open KWTargetPerturbation KWMW268 KWOneSided419 KWFmu370 KWFprime255 KWHmu396 KWCut443
open Input3NormTransport Set Filter
set_option autoImplicit false
noncomputable section
namespace Input3OneSidedCut

theorem covered {k : ℕ} {C D : ℝ} {U V : Point → St} (h : CutHeightBound k C U) (hCD : C≤D)
    (he : ∀ p ∈ Qcut k, U p=V p) : CutHeightBound k D V := by
  refine ⟨fun p hp h3 => ?_,fun p hp h3 q hq hq3 hd => ?_⟩
  · rw [←he p ⟨hp,h3⟩];exact (h.1 p hp h3).trans hCD
  · rw [←he p ⟨hp,h3⟩,←he q ⟨hq,hq3⟩]
    exact (h.2 p hp h3 q hq hq3 hd).trans (mul_le_mul_of_nonneg_right hCD
      (Real.rpow_nonneg (div_nonneg dist_nonneg hp.2.1.le) _))

theorem cut_sum {k : ℕ} {C D : ℝ} {U V : Point → St} (hu : CutHeightBound k C U)
    (hv : CutHeightBound k D V) : CutHeightBound k (C+D) (U+V) := by
  refine ⟨fun p hp h3 => (norm_add_le ..).trans (add_le_add (hu.1 p hp h3) (hv.1 p hp h3)),?_⟩
  intro p hp h3 q hq hq3 hd
  have e : (U+V) p-(U+V) q=(U p-U q)+(V p-V q) := by simp only [Pi.add_apply];abel
  rw [e,add_mul]
  exact (norm_add_le ..).trans (add_le_add (hu.2 p hp h3 q hq hq3 hd) (hv.2 p hp h3 q hq hq3 hd))

theorem scalar_product {g : ℝ→ℝ} {k : ℕ} {M L : ℝ} {U : Point → St}
    (hL : 0≤L) (hM : 0≤M) (hg : ∀ y∈Icc (0:ℝ) 3, |g y|≤L)
    (hLip : ∀ y∈Icc (0:ℝ) 3, ∀ z∈Icc (0:ℝ) 3, |g y-g z|≤L*|y-z|)
    (h : CutHeightBound k M U) :
    CutHeightBound k (4*L*M) (fun p => g (p 3) • U p) := by
  refine ⟨?_,?_⟩
  · intro p hp h3
    dsimp only;rw [norm_smul,Real.norm_eq_abs]
    apply (mul_le_mul (hg _ ⟨hp.2.1.le,h3⟩) (h.1 p hp h3) (norm_nonneg _) hL).trans
    nlinarith only [mul_nonneg hL hM]
  · intro p hp h3 q hq hq3 hdist
    let t := dist p q/p 3
    have ht : 0≤t := div_nonneg dist_nonneg hp.2.1.le
    have ht1 : t≤1 := (div_le_one hp.2.1).mpr (by linarith [hp.2.1])
    have hα : t≤t^(1/3:ℝ) := by simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_ge' ht ht1 (by norm_num : (0:ℝ)≤1/3) (by norm_num : (1/3:ℝ)≤1))
    have hcoord : |p 3-q 3| ≤ 3*t^(1/3:ℝ) := by
      apply (show |p 3-q 3| ≤ dist p q by simpa only [Real.dist_eq] using dist_le_pi_dist p q 3).trans
      calc
        _ = p 3*t := by dsimp [t]; field_simp [hp.2.1.ne']
        _ ≤ 3*t := mul_le_mul_of_nonneg_right h3 ht
        _ ≤ _ := by linarith
    have hh := (hLip _ ⟨hp.2.1.le,h3⟩ _ ⟨hq.2.1.le,hq3⟩).trans (mul_le_mul_of_nonneg_left hcoord hL)
    have he : g (p 3) • U p-g (q 3) • U q=g (p 3) • (U p-U q)+(g (p 3)-g (q 3)) • U q := by
      rw [smul_sub,sub_smul];abel
    dsimp only;rw [he]
    apply (norm_add_le ..).trans
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
    apply (add_le_add (mul_le_mul (hg _ ⟨hp.2.1.le,h3⟩) (h.2 p hp h3 q hq hq3 hdist) (norm_nonneg _) hL)
      (mul_le_mul hh (h.1 q hq hq3) (norm_nonneg _) (by positivity))).trans_eq
    dsimp [t];ring

theorem rS1_le_y (y : ℝ) : rS1 y≤y := by
  by_cases h : y≤1
  · rw [rS1_lo h]
  · unfold rS1; nlinarith only [mul_nonneg (Real.smoothTransition.nonneg (y-1)) (show 0≤y-1 by linarith)]

theorem cut_guard {k : ℕ} {M : ℝ} {U : Point → St} (hM : 0≤M) (h : CutHeightBound k M U) :
    C0BoundCut rS1 k (1/3) M U := by
  refine ⟨fun p hp => h.1 p hp.1 hp.2,?_⟩
  intro p hp q hq hd
  have hy := hp.1.2.1
  have hr := rS1_pos hy
  have hl := rS1_le_y (p 3)
  apply (h.2 p hp.1 hp.2 q hq.1 hq.2 (hd.trans (by linarith))).trans
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_nonneg dist_nonneg hy.le)
    (div_le_div_of_nonneg_left dist_nonneg hr hl) (by norm_num)) hM

end Input3OneSidedCut
