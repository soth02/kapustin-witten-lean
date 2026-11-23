import Input3ChartShellTransfer
import Input3PhysicalActionSplit

open MeasureTheory Set Filter KWTargetPerturbation KWFprime255 Input3PhysicalKernel Input3SourceCutoffs
open MWLitSmoothCutoffAdmissibility1197
set_option autoImplicit false
noncomputable section
namespace Input3Shell

/-- Far contribution of the physical kernel in the 920 action, estimated in
the original 255 maximum and Hölder norms from its two physical far moments. -/
theorem far_norm {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ) {B : ℝ} (hF : FarMoments ζ B)
    (i : Fin 5) (H : Point → KWFmu370.St) (hc : ContinuousOn H KWMW272.Slab)
    (hP : KWGraph545.PeriodicInterior 0 H) (hb : ChartBdd H) :
    ChartBdd (part (far ζ i) H) ∧ NN (part (far ζ i) H) ≤ 78 * B * NN H := by
  let K := far ζ i
  let N := NN H
  obtain ⟨hN,hR⟩ := bounds hb
  have hB := hF.1
  have two (p : Point) (hp : p ∈ KWMW268.Q0box 0) (q : Point) (hq : q ∈ KWMW268.Q0box 0) :
      ‖H q-H p‖ ≤ 2*N := (norm_sub_le ..).trans (by linarith [hR.1 p hp,hR.1 q hq])
  have hvalue (p : Point) (hp : p ∈ KWMW268.Q0box 0) : ‖part K H p‖ ≤ 2*B*N := by
    obtain ⟨hi,hv⟩ := (hF.2 i p hp.2).1
    have ha : ∀ᵐ q ∂sourceMeasure, ‖applyKernel K H p q‖ ≤ ‖K p q‖*(2*N) := by
      filter_upwards [Input3FiniteDimg.ae_cell] with q hq
      exact ((K p q).le_opNorm _).trans (mul_le_mul_of_nonneg_left (two p hp q hq) (norm_nonneg _))
    have h := norm_integral_le_of_norm_le (hi.mul_const (2*N)) ha
    rw [integral_mul_const] at h
    exact h.trans (by dsimp [K] at *; nlinarith [mul_le_mul_of_nonneg_right hv (show 0 ≤ N by exact hN)])
  have htrans := chart_transfer (part K H) (v:=2*B*N) (w:=6*B*N)
    (by dsimp [N]; positivity) (by dsimp [N]; positivity) hvalue (by
    intro p hp p' hp' hraw hd hsmall
    have ⟨hl,hu⟩ := (hF.2 i p hp.2).2 p' hp'.2 hd (by linarith)
    have ⟨hi,hi'⟩ := (hF.2 i p' hp'.2).1
    let d := (rT p p' / p 3)^(1/3:ℝ)
    have hn : 0 ≤ d := Real.rpow_nonneg (div_nonneg hd.le hp.2.1.le) _
    have hy4 := hp.2.2
    have hr := (small_radius p p' (by linarith)).1
    have he : ‖H p'-H p‖ ≤ N*d := by
      rw [norm_sub_rev]
      exact (hR.2 p hp p' hp' (by linarith [hp.2.1])).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (div_nonneg dist_nonneg hp.2.1.le) (div_le_div_of_nonneg_right hr hp.2.1.le) (by norm_num)) hN)
    have hab : ∀ᵐ q ∂sourceMeasure, ‖applyKernel K H p q - applyKernel K H p' q‖ ≤
        ‖K p q-K p' q‖*(2*N) + ‖K p' q‖*(N*d) := by
      filter_upwards [Input3FiniteDimg.ae_cell] with q hq
      have eq : applyKernel K H p q - applyKernel K H p' q =
          (K p q-K p' q) (H q-H p) + K p' q (H p'-H p) := by
        simp only [applyKernel,ContinuousLinearMap.sub_apply,map_sub]
        abel
      rw [eq]
      exact (norm_add_le ..).trans (add_le_add
        (((K p q-K p' q).le_opNorm _).trans (mul_le_mul_of_nonneg_left (two p hp q hq) (norm_nonneg _)))
        (((K p' q).le_opNorm _).trans (mul_le_mul_of_nonneg_left he (norm_nonneg _))))
    have hint := norm_integral_le_of_norm_le ((hl.mul_const (2*N)).add (hi.mul_const (N*d))) hab
    simp only [Pi.add_apply] at hint
    rw [integral_add (hl.mul_const (2*N)) (hi.mul_const (N*d)),integral_mul_const,integral_mul_const] at hint
    rw [part,part,← integral_sub (split_integrable hζ i H hc hP hb hp).2.1 (split_integrable hζ i H hc hP hb hp').2.1]
    apply hint.trans
    have e1 := mul_le_mul_of_nonneg_right hu (show 0 ≤ 2*N by dsimp [N]; positivity)
    have e2 := mul_le_mul_of_nonneg_right hi' (mul_nonneg hN hn)
    change _ ≤ 6*B*N*d
    change _ ≤ (B*d)*(2*N) at e1
    nlinarith [e1,e2,mul_nonneg (mul_nonneg hB hN) hn])
  exact ⟨htrans.1,htrans.2.trans_eq (by dsimp [N]; ring)⟩

end Input3Shell
