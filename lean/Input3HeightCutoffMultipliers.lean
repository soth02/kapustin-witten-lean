import Input3OneSidedRawForcing
open Set KWTargetPerturbation KWFprime255 KWOneSided419 Input3Shell Input3OneSidedAction
set_option autoImplicit false
noncomputable section
namespace Input3OneSidedRaw

/-- Uniform chart estimates for multiplication by a scalar height cutoff. -/
theorem multiplier {g : ℝ → ℝ} {A B : ℝ} (hA : 0≤A) (hB : 0≤B)
    (ha : ∀ s∈Ioo (0:ℝ) 4, |g s|≤A)
    (hb : ∀ s∈Ioo (0:ℝ) 4, ∀ t∈Ioo (0:ℝ) 4, |s-t|≤s/2 → |g s-g t|≤B*(|s-t|/s))
    {H : Point → KWFmu370.St} (hH : ChartBdd H) :
    ChartBdd (fun p => g (p 3) • H p) ∧ NN (fun p => g (p 3) • H p)≤(2*A+B)*NN H := by
  obtain ⟨hN,hR⟩ := bounds hH
  have val (p : Point) (hp : p∈KWMW268.Q0box 0) : ‖g (p 3) • H p‖≤A*NN H :=
    (norm_smul_le _ _).trans (mul_le_mul (ha _ hp.2) (hR.1 p hp) (norm_nonneg _) hA)
  have h := norm_of_bounds (mul_nonneg hA hN) (mul_nonneg (add_nonneg hA hB) hN) val (by
    intro p hp q hq hd hs
    let d := dist p q/p 3
    have hdist : |p 3-q 3|≤dist p q := (Real.dist_eq ..) ▸ dist_le_pi_dist p q 3
    have hd0 : 0≤d := div_nonneg hd.le hp.2.1.le
    have hd1 : d≤1 := (div_le_one hp.2.1).mpr (by linarith [hp.2.1])
    have hgap := (hb _ hp.2 _ hq.2 (hdist.trans hs)).trans (mul_le_mul_of_nonneg_left
      ((div_le_div_of_nonneg_right hdist hp.2.1.le).trans (Input3OneSidedFar.linear_to_holder hd0 hd1)) hB)
    rw [show g (p 3) • H p-g (q 3) • H q = g (p 3) • (H p-H q)+(g (p 3)-g (q 3)) • H q by
      rw [smul_sub,sub_smul];abel]
    apply (norm_add_le ..).trans
    apply (add_le_add (norm_smul_le _ _) (norm_smul_le _ _)).trans
    exact (add_le_add (mul_le_mul (ha _ hp.2) (hR.2 p hp q hq hs) (norm_nonneg _) hA)
      (mul_le_mul hgap (hR.1 q hq) (norm_nonneg _) (mul_nonneg hB (Real.rpow_nonneg hd0 _)))).trans_eq (by ring))
  exact ⟨h.1,h.2.trans_eq (by ring)⟩

theorem compact_multiplier {g : ℝ → ℝ} (hc : ContDiff ℝ 2 g)
    {H : Point → KWFmu370.St} (hH : ChartBdd H) : ChartBdd (fun p => g (p 3) • H p) := by
  have hs : ContinuousOn g (Icc (0:ℝ) 4) := hc.continuous.continuousOn
  have hs' : ContinuousOn (deriv g) (Icc (0:ℝ) 4) := (hc.continuous_deriv (by norm_num)).continuousOn
  obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn hs
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hs'
  let K := max B 0
  have hK : 0≤K := le_max_right .. 
  apply (multiplier (A:=max A 0) (B:=4*K) (le_max_right ..) (by positivity) ?_ ?_ hH).1
  · intro t ht;exact (hA t ⟨ht.1.le,ht.2.le⟩).trans (le_max_left ..)
  · intro s hs t ht _
    have e : |g s-g t|≤K*|s-t| := (convex_Icc (0:ℝ) 4).norm_image_sub_le_of_norm_deriv_le
      (fun u _ => hc.differentiable (by norm_num) u) (fun u hu => (hB u hu).trans (le_max_left ..))
      ⟨ht.1.le,ht.2.le⟩ ⟨hs.1.le,hs.2.le⟩
    apply e.trans
    rw [show 4*K*(|s-t|/s)=K*(4*|s-t|/s) by ring]
    apply mul_le_mul_of_nonneg_left _ hK
    exact (le_div_iff₀ hs.1).mpr ((mul_le_mul_of_nonneg_left hs.2.le (abs_nonneg (s-t))).trans_eq (by ring))

end Input3OneSidedRaw