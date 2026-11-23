import Input3ModeRangeTransfer

open Set
open MWLitSpModeContract784 (ModeState ModeProfileRhoBound Amode Hmode M3Tmode)
open Input3OriginalProjectors (Label band)
set_option autoImplicit false
noncomputable section
namespace Input3ModeSurjectivity

theorem relative_le {s t : ℝ} (hs : s ∈ band) (h : |s-t| ≤ s/2) :
    |s-t|/s ≤ (|s-t|/s)^(1/3:ℝ) := Real.self_le_rpow_of_le_one
      (div_nonneg (abs_nonneg _) hs.1.le) ((div_le_one hs.1).2 (by linarith [hs.1])) (by norm_num)

theorem regular_of_deriv_bound {w : ℝ → ModeState} {A B : ℝ} (hB : 0≤B)
    (hd : ∀ s ∈ band, DifferentiableAt ℝ w s) (hw : ∀ s ∈ band, ‖w s‖ ≤ A)
    (hD : ∀ s ∈ band, ‖s • deriv w s‖ ≤ B) : ModeProfileRhoBound (max A (2*B)) w := by
  refine ⟨fun s hs => (hw s hs).trans (le_max_left _ _),fun s hs t ht hst => ?_⟩
  let I := band ∩ Ici (s/2)
  have hI : Convex ℝ I := (convex_Ioo 0 4).inter (convex_Ici _)
  have hbound (z : ℝ) (hz : z ∈ I) : ‖deriv w z‖ ≤ B / (s/2) := by
    rw [le_div_iff₀ (half_pos hs.1)]
    have H := hD z hz.1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hz.1.1] at H
    exact (mul_le_mul_of_nonneg_left hz.2 (norm_nonneg (deriv w z))).trans
      ((mul_comm _ _).le.trans H)
  have H := hI.norm_image_sub_le_of_norm_deriv_le (fun z hz => hd z hz.1) hbound
    (x := t) (y := s) ⟨ht,show s/2≤t by have := le_abs_self (s-t); linarith⟩ ⟨hs,show s/2≤s by linarith [hs.1]⟩
  rw [Real.norm_eq_abs,show B/(s/2)*|s-t|=(2*B)*(|s-t|/s) by ring] at H
  exact H.trans ((mul_le_mul_of_nonneg_left (relative_le hs hst) (by positivity)).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (div_nonneg (abs_nonneg _) hs.1.le) _)))

theorem scaled_profile {C : ℝ} (hC : 0≤C) {w : ℝ → ModeState} (h : ModeProfileRhoBound C w) :
    ModeProfileRhoBound (8*C) (fun s => s • w s) := by
  refine ⟨fun s hs => ?_,fun s hs t ht hst => ?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs.1]
    calc s*‖w s‖ ≤ 4*C := mul_le_mul hs.2.le (h.1 _ hs) (norm_nonneg _) (by norm_num)
      _ ≤ _ := by linarith
  · let R := (|s-t|/s)^(1/3:ℝ)
    have hR : 0≤R := Real.rpow_nonneg (div_nonneg (abs_nonneg _) hs.1.le) _
    have d : |s-t|≤4*R := by
      calc |s-t| = (|s-t|/s)*s := (div_mul_cancel₀ _ hs.1.ne').symm
        _ ≤ R*4 := mul_le_mul (relative_le hs hst) hs.2.le hs.1.le hR
        _ = _ := mul_comm _ _
    have he : s • w s - t • w t = s • (w s-w t) + (s-t) • w t := by module
    rw [he]
    apply (norm_add_le _ _).trans
    simp only [norm_smul,Real.norm_eq_abs,abs_of_pos hs.1]
    exact ((add_le_add (mul_le_mul hs.2.le (h.2 s hs t ht hst) (norm_nonneg _) (by norm_num))
      (mul_le_mul d (h.1 t ht) (norm_nonneg _) (by positivity))).trans_eq (by dsimp only [R];ring))

theorem mapped (L : ModeState →L[ℝ] ModeState) {w : ℝ → ModeState} {C : ℝ}
    (h : ModeProfileRhoBound C w) : ModeProfileRhoBound (‖L‖*C) (fun s => L (w s)) := by
  exact ⟨fun s hs => (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (h.1 s hs) (norm_nonneg _)),
    fun s hs t ht hst => by
      rw [← map_sub]
      exact (L.le_opNorm _).trans ((mul_le_mul_of_nonneg_left (h.2 s hs t ht hst) (norm_nonneg _)).trans_eq (by ring))⟩

theorem summed {f g : ℝ → ModeState} {A B : ℝ} (hf : ModeProfileRhoBound A f) (hg : ModeProfileRhoBound B g) :
    ModeProfileRhoBound (A+B) (fun s => f s + g s) := by
  refine ⟨fun s hs => (norm_add_le _ _).trans (add_le_add (hf.1 s hs) (hg.1 s hs)),fun s hs t ht hst => ?_⟩
  rw [show f s + g s - (f t+g t) = (f s-f t)+(g s-g t) by abel,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hf.2 s hs t ht hst) (hg.2 s hs t ht hst))

theorem regular_ode (n : Label) (g w : ℝ → ModeState) {C B : ℝ} (hC : 0≤C) (hB : 0≤B)
    (hg : ModeProfileRhoBound C (fun s => s • g s)) (hb : ∀ s ∈ band, ‖w s‖ ≤ B)
    (hode : ∀ s ∈ band, HasDerivAt w ((s⁻¹ • Amode + Hmode n) (w s) + M3Tmode (g s)) s) :
    ∃ A : ℝ, 0≤A ∧ ModeProfileRhoBound A w ∧ ModeProfileRhoBound A (fun s => s • deriv w s) := by
  let D := ‖Amode‖*B + ‖Hmode n‖*(4*B) + ‖M3Tmode‖*C
  have hD : 0≤D := by dsimp [D]; positivity
  have he (s : ℝ) (hs : s ∈ band) : s • deriv w s =
      Amode (w s) + Hmode n (s • w s) + M3Tmode (s • g s) := by
    rw [(hode s hs).deriv]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_add,
      smul_inv_smul₀ hs.1.ne',map_smul]
  have hd (s : ℝ) (hs : s ∈ band) : ‖s • deriv w s‖ ≤ D := by
    rw [he s hs]
    apply (norm_add_le _ _).trans
    apply add_le_add ((norm_add_le _ _).trans (add_le_add ((Amode.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hb s hs) (norm_nonneg _))) (((Hmode n).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))))) ((M3Tmode.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hg.1 s hs) (norm_nonneg _)))
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs.1]
    exact mul_le_mul hs.2.le (hb s hs) (norm_nonneg _) (by norm_num)
  let W := max B (2*D)
  have hW : 0≤W := hB.trans (le_max_left _ _)
  have hw : ModeProfileRhoBound W w := regular_of_deriv_bound hD (fun s hs => (hode s hs).differentiableAt) hb hd
  have hr := summed (summed (mapped Amode hw) (mapped (Hmode n) (scaled_profile hW hw))) (mapped M3Tmode hg)
  let J := ‖Amode‖*W + ‖Hmode n‖*(8*W) + ‖M3Tmode‖*C
  have hm {a b : ℝ} (hab : a≤b) {f : ℝ → ModeState} (hf : ModeProfileRhoBound a f) : ModeProfileRhoBound b f :=
    ⟨fun s hs => (hf.1 _ hs).trans hab,fun s hs t ht hst => (hf.2 s hs t ht hst).trans
      (mul_le_mul_of_nonneg_right hab (Real.rpow_nonneg (div_nonneg (abs_nonneg _) hs.1.le) _))⟩
  refine ⟨max W J,hW.trans (le_max_left _ _),hm (le_max_left _ _) hw,hm (a := J) (le_max_right _ _) ?_⟩
  constructor
  · intro s hs
    change ‖s • deriv w s‖ ≤ J
    rw [he s hs]; exact hr.1 s hs
  · intro s hs t ht hst
    change ‖s • deriv w s - t • deriv w t‖ ≤ _
    rw [he s hs,he t ht]; exact hr.2 s hs t ht hst

end Input3ModeSurjectivity
