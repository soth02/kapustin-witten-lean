import Witness268
/-! Job 268 C2: a nonzero element of the scaled `X_λ` (k = 0): the extension of the M3 witness
(BProp clause 1 at the 264 datum), realized back to the witness itself by the local `T`. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Classical

namespace KWMW268N
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW268W

theorem equivIco_coe (k : ℕ) {x : ℝ} (hx : x ∈ Ico (-a k) (-a k + 2 * a k)) :
    AddCircle.equivIco (2 * a k) (-a k) (x : AddCircle (2 * a k)) = ⟨x, hx⟩ := by
  rw [Equiv.apply_eq_iff_eq_symm_apply]; rfl

theorem chart_proj (k : ℕ) {p : Point} (hp : p ∈ Q0box k) : chart k (proj k p (Q0box_y hp)) = p := by
  funext i
  unfold chart proj
  by_cases hi : (i : ℕ) < 3
  · rw [dif_pos hi]
    have hj := hp.1 ⟨i, hi⟩
    have hx : p (Fin.castSucc ⟨i, hi⟩) ∈ Ico (-a k) (-a k + 2 * a k) := ⟨hj.1.le, by linarith [hj.2]⟩
    have hci : (Fin.castSucc ⟨(i : ℕ), hi⟩ : Fin 4) = i := Fin.ext rfl
    show ((AddCircle.equivIco (2 * a k) (-a k) ((p (Fin.castSucc ⟨i, hi⟩) : ℝ) : AddCircle (2 * a k)) : ℝ)) = p i
    rw [equivIco_coe k hx]
    show p (Fin.castSucc ⟨i, hi⟩) = p i
    rw [hci]
  · rw [dif_neg hi]
    have : i = 3 := Fin.ext (by have := i.isLt; simp at hi ⊢; omega)
    subst this; rfl

theorem c0_cast (j : Fin 3) : c0 (Fin.castSucc j) = 0 := by
  unfold c0; rw [if_neg]; intro h; have := congrArg Fin.val h; simp at this; omega

theorem ball_in_Q0 {p : Point} (hb : p ∈ closedBall c0 (1/40)) : p ∈ Q0box 0 := by
  have h3 := y_near hb
  have h3' := coord_near hb 3
  have e3 : c0 3 = 11/30 := by unfold c0; rw [if_pos rfl]
  rw [e3, abs_le] at h3'
  have ha : a 0 = 3 := by simp [a]
  refine ⟨fun j => ?_, by linarith, by linarith [h3'.2]⟩
  have hj := coord_near hb (Fin.castSucc j)
  rw [c0_cast, sub_zero, abs_le] at hj
  rw [ha]; constructor <;> linarith [hj.1, hj.2]

/-- The witness field as a `Point → State` map. -/
noncomputable def F : Point → KWA1BackgroundInteraction.State := correctionValue wit

theorem T_ext_wit : T268 0 (ext268 0 (KWReal196.cutR halfSpace (fun _ => (1 : ℝ)) F)) = F := by
  funext p
  by_cases hp : p ∈ Q0box 0
  · simp only [T268, TV, LinearMap.coe_mk, AddHom.coe_mk, dif_pos hp, ext268, extV,
      LinearMap.comp_apply, LinearMap.funLeft_apply]
    rw [chart_proj 0 hp]
    have hh : p ∈ halfSpace := hp.2.1
    simp [KWReal196.cutR, if_pos hh]
  · rw [show T268 0 _ p = 0 from TV_off 0 _ hp]
    exact (cv_zero (fun hb => hp (ball_in_Q0 hb))).symm

theorem F_contDiff : ContDiff ℝ 1 F := by
  show ContDiff ℝ 1 (fun p => (bump p • E, (0 : Field) p))
  exact (bump.contDiff.smul contDiff_const).prodMk contDiff_const

theorem F_tsupport : tsupport F ⊆ closedBall c0 (1/40) :=
  closure_minimal (fun p hp => by
    by_contra hb; exact hp (cv_zero hb)) isClosed_ball

noncomputable def J2 (p : Point) : ℝ := scaledJet F p

theorem J2_zero {p : Point} (h : p ∉ closedBall c0 (1/40)) : J2 p = 0 := by
  have h1 : F p = 0 := cv_zero h
  have h2 : fderiv ℝ F p = 0 := by
    by_contra hne; exact h (F_tsupport (support_fderiv_subset ℝ hne))
  simp [J2, scaledJet, h1, h2]

theorem J2_cont : Continuous J2 := by
  have hc := F_contDiff.continuous
  have hd : Continuous (fderiv ℝ F) := F_contDiff.continuous_fderiv le_rfl
  have hr : Continuous fun p : Point => rS (p 3) := (rS_contDiff (n := 0)).continuous.comp (continuous_apply 3)
  unfold J2 scaledJet
  exact (hc.norm.pow 2).add (continuous_finset_sum _ fun axis _ =>
    ((hr.smul (hd.clm_apply continuous_const)).norm.pow 2))

theorem density_eq (lam : ℝ) (p : Point) :
    weightedDensity lam F p = (max (p 3) (1/4)) ^ (-2 * lam - 1) * J2 p := by
  unfold weightedDensity
  by_cases h : p ∈ closedBall c0 (1/40)
  · have hy := y_near h
    have hy2 : p 3 ≤ 2 := by
      have h3' := coord_near h 3
      have e3 : c0 3 = 11/30 := by unfold c0; rw [if_pos rfl]
      rw [e3, abs_le] at h3'; linarith [h3'.2]
    rw [rS_lo hy2, max_eq_left hy]; rfl
  · rw [J2_zero h, show scaledJet F p = J2 p from rfl, J2_zero h]; simp

/-- C2 for `X_λ`: the extension of the nonzero M3 witness lies in the scaled `X_λ` (k = 0). -/
theorem wit_in_Xlam (lam : ℝ) :
    ext268 0 (KWReal196.cutR halfSpace (fun _ => (1 : ℝ)) F) ∈ Xlam 0 lam := by
  refine ⟨?_, ?_⟩
  · rw [T_ext_wit]; exact (F_contDiff.differentiable le_rfl).differentiableOn
  · rw [T_ext_wit]
    simp only [density_eq]
    have hw : Continuous fun p : Point => (max (p 3) (1/4)) ^ (-2 * lam - 1) :=
      ((continuous_apply 3).max continuous_const).rpow_const fun p =>
        Or.inl (ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_right _ _)))
    have hcpt : HasCompactSupport J2 :=
      HasCompactSupport.intro (isCompact_closedBall c0 (1/40)) fun p hp => J2_zero hp
    have hi : Integrable (fun p : Point => (max (p 3) (1/4)) ^ (-2 * lam - 1) * J2 p) :=
      (hw.mul J2_cont).integrable_of_hasCompactSupport hcpt.mul_left
    exact lt_of_le_of_lt (setLIntegral_le_lintegral _ _) hi.lintegral_lt_top

/-- The element is nonzero at an interior point (not a boundary-slice artifact, 257 F1). -/
theorem wit_Xlam_nonzero :
    T268 0 (ext268 0 (KWReal196.cutR halfSpace (fun _ => (1 : ℝ)) F)) c0 ≠ 0 := by
  rw [T_ext_wit]; exact wit_nonzero

end KWMW268N

#print axioms KWMW268N.wit_in_Xlam
#print axioms KWMW268N.wit_Xlam_nonzero
#print axioms KWMW268N.T_ext_wit
