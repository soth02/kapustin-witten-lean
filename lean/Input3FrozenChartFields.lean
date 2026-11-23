import Input3FrozenHeightScale
import Input3ChartShellTransfer
open Set KWOneSided419 KWTargetPerturbation KWFprime255 Input3Shell
set_option autoImplicit false
noncomputable section
namespace Input3OneSidedAction

noncomputable def freeze (μ y : ℝ) (H : Point → KWFmu370.St) (q : Point) :=
  frozen μ y (q 3) • H q

theorem freeze_cont {μ y : ℝ} (hy : 0<y) {H : Point → KWFmu370.St}
    (hc : ContinuousOn H KWMW272.Slab) : ContinuousOn (freeze μ y H) KWMW272.Slab := by
  apply ContinuousOn.smul _ hc
  intro q hq
  have hcl : Continuous (fun p : Point => clip y (p 3)) :=
    (continuous_const.max (continuous_apply (3:Fin 4))).min continuous_const
  have hcp : 0<clip y (q 3) := by
    unfold clip;exact lt_min (lt_of_lt_of_le (by linarith : 0<y/2) (le_max_left ..)) (by linarith)
  have hr : ContinuousAt (fun p : Point => rS1 (clip y (p 3))/rS1 y) q := ((rS1_contDiff (n:=1)).continuous.comp hcl).continuousAt.div_const (rS1 y)
  have hpw : ContinuousAt (fun t : ℝ => t^μ) (rS1 (clip y (q 3))/rS1 y) :=
    (Real.hasDerivAt_rpow_const (p:=μ) (Or.inl (div_pos (rS1_pos hcp) (rS1_pos hy)).ne')).continuousAt
  exact (hpw.comp (f:=fun p : Point => rS1 (clip y (p 3))/rS1 y) hr).continuousWithinAt

theorem freeze_periodic {μ y : ℝ} {H : Point → KWFmu370.St} (hP : KWGraph545.PeriodicInterior 0 H) :
    KWGraph545.PeriodicInterior 0 (freeze μ y H) := by
  intro p hp j
  have hn : (3:Fin 4) ≠ j.castSucc := Ne.symm (Fin.castSucc_ne_last j)
  simp only [freeze,Pi.add_apply,Pi.single_eq_of_ne hn,add_zero,hP p hp j]

theorem freeze_norm (μ : ℝ) : ∃ D : ℝ, 0<D ∧ ∀ (y : ℝ), 0<y → y≤4 →
    ∀ H : Point → KWFmu370.St, ChartBdd H → ChartBdd (freeze μ y H) ∧ NN (freeze μ y H)≤D*NN H := by
  obtain ⟨C,hC,HC⟩ := frozen_laws μ
  refine ⟨6*C,by positivity,?_⟩
  intro y hy hy4 H hb
  obtain ⟨N0,HR⟩ := bounds hb
  obtain ⟨hv,hv'⟩ := HC y hy hy4
  have hF (p : Point) (hp : p∈KWMW268.Q0box 0) : ‖freeze μ y H p‖≤C*NN H := by
    apply (norm_smul_le (frozen μ y (p 3)) (H p)).trans
    exact mul_le_mul (hv _ hp.2.1 hp.2.2.le) (HR.1 p hp) (norm_nonneg _) hC.le
  have hM (p : Point) (hp : p∈KWMW268.Q0box 0) (q : Point) (hq : q∈KWMW268.Q0box 0)
      (hd : 0<dist p q) (hs : dist p q≤p 3/2) :
      ‖freeze μ y H p-freeze μ y H q‖≤(5*C*NN H)*(dist p q/p 3)^(1/3:ℝ) := by
    let d := dist p q/p 3
    have hd' : 0<d := div_pos hd hp.2.1
    have hd1 : d≤1 := (div_le_one hp.2.1).mpr (by linarith [hp.2.1])
    have hrad : |p 3-q 3|≤dist p q := (Real.dist_eq ..) ▸ dist_le_pi_dist p q 3
    have hdif : |frozen μ y (p 3)-frozen μ y (q 3)|≤4*C*d^(1/3:ℝ) := by
      by_cases hz : 4*y≤p 3
      · have hq2 : 2*y≤q 3 := by linarith [(abs_le.mp hrad).2]
        have he {s : ℝ} (hm : 2*y≤s) : clip y s=2*y := min_eq_right (hm.trans (le_max_right ..))
        rw [frozen,frozen,he (by linarith : 2*y≤p 3),he hq2,sub_self,abs_zero]
        positivity
      have hleft := (hv' _ _ hp.2.1 hp.2.2.le hq.2.1 hq.2.2.le).trans (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hrad hy.le) hC.le)
      have hh : dist p q / y ≤ 4*d := by
        rw [show 4*d=4*dist p q/p 3 by ring]
        apply (div_le_div_iff₀ hy hp.2.1).mpr
        exact (mul_le_mul_of_nonneg_left (lt_of_not_ge hz).le hd.le).trans_eq (by ring)
      exact hleft.trans ((mul_le_mul_of_nonneg_left hh hC.le).trans ((by ring : C*(4*d)=4*C*d).le.trans
        (mul_le_mul_of_nonneg_left (Input3OneSidedFar.linear_to_holder hd'.le hd1) (by positivity))))
    let w := frozen μ y (p 3)
    let z := frozen μ y (q 3)
    have eq : freeze μ y H p-freeze μ y H q=w • (H p-H q)+(w-z) • H q := by
      dsimp [freeze,w,z];rw [smul_sub,sub_smul];abel
    rw [eq]
    apply (norm_add_le ..).trans
    apply (add_le_add (norm_smul_le w (H p-H q)) (norm_smul_le (w-z) (H q))).trans
    apply (add_le_add (mul_le_mul (hv _ hp.2.1 hp.2.2.le) (HR.2 p hp q hq hs) (norm_nonneg _) hC.le)
      (mul_le_mul hdif (HR.1 q hq) (norm_nonneg _) (by positivity : 0≤4*C*d^(1/3:ℝ)))).trans_eq
    change C*(NN H*d^(1/3:ℝ)) + 4*C*d^(1/3:ℝ)*NN H = _
    ring
  have h := norm_of_bounds (mul_nonneg hC.le N0) (by positivity : 0≤5*C*NN H) hF hM
  exact ⟨h.1,h.2.trans_eq (by ring)⟩

end Input3OneSidedAction