import Input3ProjectionSamples
import Input3ZeroDimg920

open KWTargetPerturbation Set Filter KWXprimeU1 Input3ImageData
open MWLitSpModeContract784 MWLitSpModeOdeIffLphysSlabLean805 MWLitLprimePhysicalLinearMap772
open Input3PhysicalKernel (pt pt_height)
open scoped Matrix Topology
set_option autoImplicit false
noncomputable section
namespace Input3FiniteChart

theorem sample_differentiable (u : Xprime) {t : Space} (ht : t ∈ CubeOrthogonality1160.Q 3)
    {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 4) : DifferentiableAt ℝ (sampleProfile (chart u) t) s := by
  have hd (x : Space) (hx : x ∈ CubeOrthogonality1160.Q 3) :
      DifferentiableAt ℝ (fun y => KWXprimeU0.flat (chart u (pt x y))) s := by
    have hv : DifferentiableAt ℝ (pt x) s := by
      apply differentiableAt_pi.mpr
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · change DifferentiableAt ℝ (fun y => pt x y 3) s
        simp only [pt_height]
        exact differentiableAt_id
      · simp [pt,Fin.snoc_castSucc]
    exact (KWXprimeU0.flat.toLinearMap.toContinuousLinearMap.differentiableAt.comp s
      ((diff_chart u (chart_pt hs hx)).comp s hv))
  apply differentiableAt_pi.mpr
  intro i
  fin_cases i
  · exact hd 0 (fun _ => by norm_num)
  · exact hd t ht

theorem phase_pt (n : Fin 3 → ℤ) (x : Space) (y : ℝ) : phase n (pt x y) = angle n x := by
  simp only [phase,angle,pt,Fin.snoc_castSucc]

theorem sampled_physics (u : Xprime) {F : Point → KWFmu370.St} (he : ImageEq F u)
    {n : Fin 3 → ℤ} (hn : n ≠ 0) {t : Space} (htQ : t ∈ CubeOrthogonality1160.Q 3)
    (ht : angle n t = Real.pi/2)
    (hu : EqOn (chart u) (embedModeProfile n (sampleProfile (chart u) t)) (KWMW268.Q0box 0)) :
    let w := sampleProfile (chart u) t
    let g := sampleProfile F t
    (∀ s ∈ Ioo (0:ℝ) 4, DifferentiableAt ℝ w s) ∧
    EqOn F (embedModeProfile n g) (KWMW268.Q0box 0) ∧
    ∀ p ∈ KWMW268.Q0box 0, lphysSlab (embedModeProfile n w) p = Jop (embedModeProfile n g p) := by
  intro w g
  have hw : ∀ s ∈ Ioo (0:ℝ) 4, DifferentiableAt ℝ w s := fun _ hs => sample_differentiable u htQ hs
  have hF (p : Point) (hp : p ∈ KWMW268.Q0box 0) : lphysSlab (embedModeProfile n w) p = F p := by
    exact (lphysSlab_eqOn_Q0box hu.symm hp).trans (he hp).symm
  have h0 : angle n 0 = 0 := by simp [angle]
  have eg0 (y : ℝ) : embedModeProfile n g (pt 0 y) = F (pt 0 y) := by
    simp [embedModeProfile,phase_pt,h0,g,sampleProfile,pt_height]
  have egt (y : ℝ) : embedModeProfile n g (pt t y) = F (pt t y) := by
    simp [embedModeProfile,phase_pt,ht,g,sampleProfile,pt_height]
  have hode (y : ℝ) (hy : y ∈ Ioo (0:ℝ) 4) :
      deriv w y = (y⁻¹ • Amode + Hmode n) (w y) + M3Tmode (g y) := by
    let r := deriv w y - ((y⁻¹ • Amode + Hmode n) (w y) + M3Tmode (g y))
    have eq0 := residual_identity n w g (pt 0 y) (by rw [pt_height]; exact hw y hy)
    rw [hF _ (chart_zero hy),Jop_apply,eg0,sub_self,map_zero,pt_height,phase_pt,h0,
      Real.cos_zero,Real.sin_zero,one_smul,zero_smul,add_zero] at eq0
    have eq1 := residual_identity n w g (pt t y) (by rw [pt_height]; exact hw y hy)
    rw [hF _ (chart_pt hy htQ),Jop_apply,egt,sub_self,map_zero,pt_height,phase_pt,ht,
      Real.cos_pi_div_two,Real.sin_pi_div_two,zero_smul,one_smul,zero_add] at eq1
    have r0 : r 0 = 0 := M3_mulVec_eq_zero eq0.symm
    have r1 : r 1 = 0 := M3_mulVec_eq_zero eq1.symm
    apply sub_eq_zero.mp
    change r = 0
    funext i
    fin_cases i
    · exact r0
    · exact r1
  have hsl := (MWLitSpModeOdeIffLphysSlabLean805.mode_ode_iff_lphys_slab n w g (fun h => (hn h).elim) (fun h => (hn h).elim) hw).mp hode
  exact ⟨hw,fun _ hp => (hF _ hp).symm.trans ((hsl _ hp).trans (Jop_apply _)),hsl⟩

end Input3FiniteChart
