import Input3BoundedODERegularity

open Set
open Input3OriginalProjectors (band)
set_option autoImplicit false
noncomputable section
namespace Input3AllPeriodRegularity

def Profile {E : Type*} [NormedAddCommGroup E] (C : ℝ) (w : ℝ → E) : Prop :=
  (∀ y ∈ band, ‖w y‖ ≤ C) ∧ (∀ s ∈ band, ∀ t ∈ band, |s-t|≤s/2 →
    ‖w s-w t‖ ≤ C*(|s-t|/s)^(1/3:ℝ))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem regular_of_deriv_bound {w : ℝ → E} {A B : ℝ} (hB : 0≤B)
    (hd : ∀ s ∈ band, DifferentiableAt ℝ w s) (hw : ∀ s ∈ band, ‖w s‖ ≤ A)
    (hD : ∀ s ∈ band, ‖s • deriv w s‖ ≤ B) : Profile (max A (2*B)) w := by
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
  exact H.trans ((mul_le_mul_of_nonneg_left (Input3ModeSurjectivity.relative_le hs hst) (by positivity)).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (div_nonneg (abs_nonneg _) hs.1.le) _)))

theorem scaled_profile {C : ℝ} (hC : 0≤C) {w : ℝ → E} (h : Profile C w) :
    Profile (8*C) (fun s => s • w s) := by
  refine ⟨fun s hs => ?_,fun s hs t ht hst => ?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs.1]
    calc s*‖w s‖ ≤ 4*C := mul_le_mul hs.2.le (h.1 _ hs) (norm_nonneg _) (by norm_num)
      _ ≤ _ := by linarith
  · let R := (|s-t|/s)^(1/3:ℝ)
    have hR : 0≤R := Real.rpow_nonneg (div_nonneg (abs_nonneg _) hs.1.le) _
    have d : |s-t|≤4*R := by
      calc |s-t| = (|s-t|/s)*s := (div_mul_cancel₀ _ hs.1.ne').symm
        _ ≤ R*4 := mul_le_mul (Input3ModeSurjectivity.relative_le hs hst) hs.2.le hs.1.le hR
        _ = _ := mul_comm _ _
    have he : s • w s - t • w t = s • (w s-w t) + (s-t) • w t := by module
    rw [he]
    apply (norm_add_le _ _).trans
    simp only [norm_smul,Real.norm_eq_abs,abs_of_pos hs.1]
    exact ((add_le_add (mul_le_mul hs.2.le (h.2 s hs t ht hst) (norm_nonneg _) (by norm_num))
      (mul_le_mul d (h.1 t ht) (norm_nonneg _) (by positivity))).trans_eq (by dsimp only [R];ring))

theorem mapped {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {w : ℝ → E} {C : ℝ}
    (h : Profile C w) : Profile (‖L‖*C) (fun s => L (w s)) := by
  exact ⟨fun s hs => (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (h.1 s hs) (norm_nonneg _)),
    fun s hs t ht hst => by
      rw [← map_sub]
      exact (L.le_opNorm _).trans ((mul_le_mul_of_nonneg_left (h.2 s hs t ht hst) (norm_nonneg _)).trans_eq (by ring))⟩

omit [NormedSpace ℝ E] in
theorem summed {f g : ℝ → E} {A B : ℝ} (hf : Profile A f) (hg : Profile B g) :
    Profile (A+B) (fun s => f s + g s) := by
  refine ⟨fun s hs => (norm_add_le _ _).trans (add_le_add (hf.1 s hs) (hg.1 s hs)),fun s hs t ht hst => ?_⟩
  rw [show f s + g s - (f t+g t) = (f s-f t)+(g s-g t) by abel,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hf.2 s hs t ht hst) (hg.2 s hs t ht hst))

theorem regular_ode (A H : E →L[ℝ] E) (g w : ℝ → E) {C B : ℝ} (hC : 0≤C) (hB : 0≤B)
    (hg : Profile C g) (hb : ∀ s ∈ band, ‖w s‖ ≤ B)
    (hode : ∀ s ∈ band, HasDerivAt w ((s⁻¹ • A + H) (w s) + s⁻¹ • g s) s) :
    ∃ A : ℝ, 0≤A ∧ Profile A w ∧ Profile A (fun s => s • deriv w s) := by
  let D := ‖A‖*B + ‖H‖*(4*B) + C
  have hD : 0≤D := by dsimp [D]; positivity
  have he (s : ℝ) (hs : s ∈ band) : s • deriv w s =
      A (w s) + H (s • w s) + g s := by
    rw [(hode s hs).deriv]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_add,
      smul_inv_smul₀ hs.1.ne',map_smul]
  have hd (s : ℝ) (hs : s ∈ band) : ‖s • deriv w s‖ ≤ D := by
    rw [he s hs]
    apply (norm_add_le _ _).trans
    apply add_le_add ((norm_add_le _ _).trans (add_le_add ((A.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hb s hs) (norm_nonneg _))) ((H.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))))) (hg.1 s hs)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs.1]
    exact mul_le_mul hs.2.le (hb s hs) (norm_nonneg _) (by norm_num)
  let W := max B (2*D)
  have hW : 0≤W := hB.trans (le_max_left _ _)
  have hw : Profile W w := regular_of_deriv_bound hD (fun s hs => (hode s hs).differentiableAt) hb hd
  have hr := summed (summed (mapped A hw) (mapped H (scaled_profile hW hw))) hg
  let J := ‖A‖*W + ‖H‖*(8*W) + C
  have hm {a b : ℝ} (hab : a≤b) {f : ℝ → E} (hf : Profile a f) : Profile b f :=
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


end Input3AllPeriodRegularity
