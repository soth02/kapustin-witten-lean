import First385
import Review367
/-! Job 385: MISS-XBAR row (c) at carrier level. The explicit field `v = r^mu • s` on `M`
(`fieldV`, cutoff factor ≡ 1 because `rS` already vanishes at both faces y = 0, 4) lies in
`HmuS k mu` (for every `mu`) and in `XlamS k lam` for `lam < mu`; its class in `XlamBar k lam`
(review-367 completion) is `embXS` of it, with norm `wN`, and is nonzero when `s ≠ 0`
(reviewer R1 kernel `KWMW367R.embXS_eq_zero_iff`). The product integral over `Q0box` is bounded by a
coordinate product majorant (`Integrable.fintype_prod`). Import only; no accepted module is edited. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace KWMW385
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWMW343 KWMW367 KWMW385F

abbrev St : Type := KWA1BackgroundInteraction.State

/-- The explicit field `v(m) = rS(y(m))^mu • s` on `M`. -/
def fieldV (k : ℕ) (mu : ℝ) (s : St) : MState k := fun m => rS (m.2 : ℝ) ^ mu • s

/-- Its chart expression on `Point`. -/
def Phi (mu : ℝ) (s : St) (q : Point) : St := rS (q 3) ^ mu • s

theorem T_eq {k : ℕ} {mu : ℝ} {s : St} {p : Point} (hp : p ∈ Q0box k) :
    T268 k (fieldV k mu s) p = Phi mu s p := by
  show TV k _ (fieldV k mu s) p = _
  simp only [TV, LinearMap.coe_mk, AddHom.coe_mk, dif_pos hp]
  rfl

theorem T_ev {k : ℕ} {mu : ℝ} {s : St} {p : Point} (hp : p ∈ Q0box k) :
    T268 k (fieldV k mu s) =ᶠ[𝓝 p] Phi mu s :=
  Filter.mem_of_superset ((Q0box_open k).mem_nhds hp) fun _ hq => T_eq hq

theorem lift_eq {k : ℕ} {mu : ℝ} {s : St} {p : Point} (hp : p ∈ Slab) :
    lift k (fieldV k mu s) p = Phi mu s p := by
  simp only [lift, dif_pos (show p 3 ∈ Icc (0:ℝ) 4 from ⟨hp.1.le, hp.2.le⟩)]
  rfl

theorem hasDerivAt_prof (mu : ℝ) {y : ℝ} (h0 : 0 < y) (h4 : y < 4) :
    HasDerivAt (fun y => rS y ^ mu) (deriv rS y * mu * rS y ^ (mu - 1)) y :=
  ((rS_contDiff (n := 1)).differentiable le_rfl y).hasDerivAt.rpow_const (Or.inl (rS_pos h0 h4).ne')

/-- The derivative of the chart expression: only the height direction. -/
def dPhi (mu : ℝ) (s : St) (p : Point) : Point →L[ℝ] St :=
  ((deriv rS (p 3) * mu * rS (p 3) ^ (mu - 1)) •
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3).smulRight s

theorem hasFDerivAt_Phi (mu : ℝ) (s : St) {p : Point} (h0 : 0 < p 3) (h4 : p 3 < 4) :
    HasFDerivAt (Phi mu s) (dPhi mu s p) p := by
  have h1 : HasFDerivAt (fun q : Point => q 3)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3) p := hasFDerivAt_apply 3 p
  exact ((hasDerivAt_prof mu h0 h4).comp_hasFDerivAt p h1).smul_const s

theorem T_diffOn (k : ℕ) (mu : ℝ) (s : St) : DifferentiableOn ℝ (T268 k (fieldV k mu s)) (Q0box k) :=
  fun _ hp => ((hasFDerivAt_Phi mu s hp.2.1 hp.2.2).differentiableAt.congr_of_eventuallyEq
    (T_ev hp)).differentiableWithinAt

theorem lift_diffOn (k : ℕ) (mu : ℝ) (s : St) : DifferentiableOn ℝ (lift k (fieldV k mu s)) Slab :=
  fun _ hp => ((hasFDerivAt_Phi mu s hp.1 hp.2).differentiableAt.congr_of_eventuallyEq
    (Filter.mem_of_superset (Slab_open.mem_nhds hp) fun _ hq => lift_eq hq)).differentiableWithinAt

/-! ## (a1) `fieldV k mu s ∈ HmuS k mu`: `rS^(-mu) • T v` is the constant `s` on the chart cube. -/

theorem F_eq {k : ℕ} {mu : ℝ} {s : St} {p : Point} (hp : p ∈ Q0box k) :
    rS (p 3) ^ (-mu) • T268 k (fieldV k mu s) p = s := by
  have hr := rS_pos hp.2.1 hp.2.2
  rw [T_eq hp, Phi, smul_smul, Real.rpow_neg hr.le,
    inv_mul_cancel₀ (Real.rpow_pos_of_pos hr mu).ne', one_smul]

theorem F_ev {k : ℕ} {mu : ℝ} {s : St} {p : Point} (hp : p ∈ Q0box k) :
    (fun q : Point => rS (q 3) ^ (-mu) • T268 k (fieldV k mu s) q) =ᶠ[𝓝 p] fun _ => s :=
  Filter.mem_of_superset ((Q0box_open k).mem_nhds hp) fun _ hq => F_eq hq

theorem dF_zero {k : ℕ} {mu : ℝ} {s : St} {p : Point} (hp : p ∈ Q0box k) :
    fderiv ℝ (fun q : Point => rS (q 3) ^ (-mu) • T268 k (fieldV k mu s) q) p = 0 :=
  (F_ev hp).fderiv_eq.trans (fderiv_const_apply s)

theorem HmuS_mem (k : ℕ) (mu : ℝ) (s : St) : fieldV k mu s ∈ HmuS k mu := by
  simp only [HmuS, HmuGS, HmuG, C0Bound, Set.mem_setOf_eq]
  refine ⟨lift_diffOn k mu s, fun p hp => ?_, ‖s‖, norm_nonneg s,
    ⟨fun p hp => ?_, fun p hp q hq _ => ?_⟩, fun i => ⟨fun p hp => ?_, fun p hp q hq _ => ?_⟩⟩
  · exact ((differentiableAt_const s).congr_of_eventuallyEq (F_ev hp)).differentiableWithinAt
  · rw [F_eq hp]
  · rw [F_eq hp, F_eq hq, sub_self, norm_zero]
    exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (div_nonneg dist_nonneg (rS_nonneg_box hp)) _)
  · rw [dF_zero hp, ContinuousLinearMap.zero_apply, smul_zero, norm_zero]; exact norm_nonneg _
  · simp only [dF_zero hp, dF_zero hq, ContinuousLinearMap.zero_apply, smul_zero, sub_self, norm_zero]
    exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (div_nonneg dist_nonneg (rS_nonneg_box hp)) _)

/-! ## (a2) `fieldV k mu s ∈ XlamS k lam` for `lam < mu`. -/

theorem fderiv_T {k : ℕ} {mu : ℝ} {s : St} {p : Point} (hp : p ∈ Q0box k) :
    fderiv ℝ (T268 k (fieldV k mu s)) p = dPhi mu s p :=
  (T_ev hp).fderiv_eq.trans (hasFDerivAt_Phi mu s hp.2.1 hp.2.2).fderiv

theorem single_sq_le (axis : Fin 4) : ((Pi.single axis (1:ℝ) : Fin 4 → ℝ) 3) ^ 2 ≤ 1 := by
  by_cases h : axis = 3
  · subst h; simp
  · rw [Pi.single_apply, if_neg (Ne.symm h)]; norm_num

/-- Pointwise density bound on the chart cube. -/
theorem dens_le {k : ℕ} {lam mu B : ℝ} {s : St} {p : Point}
    (hB : ∀ y ∈ Icc (0:ℝ) 4, ‖deriv rS y‖ ≤ B) (hp : p ∈ Q0box k) :
    weightedDensity lam (T268 k (fieldV k mu s)) p ≤
      (‖s‖ ^ 2 * (1 + 4 * (B * mu) ^ 2)) * rS (p 3) ^ (2 * (mu - lam) - 1) := by
  have hr := rS_pos hp.2.1 hp.2.2
  set r := rS (p 3) with hrdef
  set R := r ^ mu with hRdef
  set d := deriv rS (p 3) with hd
  have hR : 0 < R := Real.rpow_pos_of_pos hr mu
  have hdB : d ^ 2 ≤ B ^ 2 := by
    have := hB (p 3) ⟨hp.2.1.le, hp.2.2.le⟩
    rw [Real.norm_eq_abs] at this
    have h0 : 0 ≤ B := (abs_nonneg _).trans this
    rw [← sq_abs d]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have hrg : r * (d * mu * r ^ (mu - 1)) = d * mu * R := by
    rw [hRdef, Real.rpow_sub_one hr.ne']; field_simp
  have hax : ∀ axis : Fin 4, ‖r • dPhi mu s p (Pi.single axis 1)‖ ^ 2 ≤
      (B * mu) ^ 2 * (R ^ 2 * ‖s‖ ^ 2) := by
    intro axis
    have he := single_sq_le axis
    have hval : ‖r • dPhi mu s p (Pi.single axis 1)‖ ^ 2 =
        d ^ 2 * ((Pi.single axis (1:ℝ) : Fin 4 → ℝ) 3) ^ 2 * (mu ^ 2 * (R ^ 2 * ‖s‖ ^ 2)) := by
      simp only [dPhi, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, smul_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      rw [← hrdef, ← hd]
      have hrr : r * r ^ (mu - 1) = R := by rw [hRdef, Real.rpow_sub_one hr.ne']; field_simp
      have hsq : r ^ 2 * (r ^ (mu - 1)) ^ 2 = R ^ 2 := by rw [← mul_pow, hrr]
      linear_combination (d ^ 2 * mu ^ 2 * ((Pi.single axis (1:ℝ) : Fin 4 → ℝ) 3) ^ 2 * ‖s‖ ^ 2) * hsq
    rw [hval]
    have hA : 0 ≤ mu ^ 2 * (R ^ 2 * ‖s‖ ^ 2) := by positivity
    have : d ^ 2 * ((Pi.single axis (1:ℝ) : Fin 4 → ℝ) 3) ^ 2 ≤ B ^ 2 :=
      (mul_le_mul hdB he (sq_nonneg _) (sq_nonneg _)).trans (by rw [mul_one])
    calc d ^ 2 * ((Pi.single axis (1:ℝ) : Fin 4 → ℝ) 3) ^ 2 * (mu ^ 2 * (R ^ 2 * ‖s‖ ^ 2))
        ≤ B ^ 2 * (mu ^ 2 * (R ^ 2 * ‖s‖ ^ 2)) := mul_le_mul_of_nonneg_right this hA
      _ = (B * mu) ^ 2 * (R ^ 2 * ‖s‖ ^ 2) := by ring
  have hsum : ∑ axis : Fin 4, ‖r • dPhi mu s p (Pi.single axis 1)‖ ^ 2 ≤
      4 * ((B * mu) ^ 2 * (R ^ 2 * ‖s‖ ^ 2)) := by
    refine (Finset.sum_le_sum fun axis _ => hax axis).trans ?_
    simp
  have hval0 : ‖Phi mu s p‖ ^ 2 = R ^ 2 * ‖s‖ ^ 2 := by
    rw [Phi, norm_smul, Real.norm_eq_abs, abs_of_pos hR, mul_pow]
  have hjet : scaledJet (T268 k (fieldV k mu s)) p ≤ R ^ 2 * (‖s‖ ^ 2 * (1 + 4 * (B * mu) ^ 2)) := by
    unfold scaledJet
    rw [T_eq hp, fderiv_T hp, hval0]
    nlinarith [hsum]
  have hw : 0 ≤ r ^ (-2 * lam - 1) := Real.rpow_nonneg hr.le _
  unfold weightedDensity
  rw [← hrdef]
  calc r ^ (-2 * lam - 1) * scaledJet (T268 k (fieldV k mu s)) p
      ≤ r ^ (-2 * lam - 1) * (R ^ 2 * (‖s‖ ^ 2 * (1 + 4 * (B * mu) ^ 2))) :=
        mul_le_mul_of_nonneg_left hjet hw
    _ = (‖s‖ ^ 2 * (1 + 4 * (B * mu) ^ 2)) * (r ^ (-2 * lam - 1) * R ^ 2) := by ring
    _ = (‖s‖ ^ 2 * (1 + 4 * (B * mu) ^ 2)) * r ^ (2 * (mu - lam) - 1) := by
        rw [hRdef, KWMW367E.value_exp lam mu hr]

/-- Coordinate factors of the product majorant. -/
def fac (k : ℕ) (K e : ℝ) (i : Fin 4) : ℝ → ℝ :=
  if i = 3 then (Ioo (0:ℝ) 4).indicator (fun y => K * (y ^ e + (4 - y) ^ e + (4:ℝ) ^ e))
  else (Ioo (-a k) (a k)).indicator (fun _ => (1:ℝ))

theorem fac_integrable (k : ℕ) (K : ℝ) {e : ℝ} (he : -1 < e) (i : Fin 4) : Integrable (fac k K e i) := by
  unfold fac
  split_ifs
  · have hI : IntegrableOn (fun y : ℝ => K * (y ^ e + (4 - y) ^ e + (4:ℝ) ^ e)) (Ioo (0:ℝ) 4) :=
      (majorant_integrableOn he).const_mul K
    exact hI.integrable_indicator measurableSet_Ioo
  · have hI : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioo (-a k) (a k)) :=
      integrableOn_const.2 (Or.inr measure_Ioo_lt_top)
    exact hI.integrable_indicator measurableSet_Ioo

theorem prod_fac_eq {k : ℕ} (K e : ℝ) {p : Point} (hp : p ∈ Q0box k) :
    ∏ i, fac k K e i (p i) = K * (p 3 ^ e + (4 - p 3) ^ e + (4:ℝ) ^ e) := by
  have h1 : ∀ j : Fin 3, (Ioo (-a k) (a k)).indicator (fun _ => (1:ℝ)) (p (Fin.castSucc j)) = 1 :=
    fun j => Set.indicator_of_mem (show p (Fin.castSucc j) ∈ Ioo (-a k) (a k) from hp.1 j) _
  have h3 : (Ioo (0:ℝ) 4).indicator (fun y => K * (y ^ e + (4 - y) ^ e + (4:ℝ) ^ e)) (p 3) =
      K * (p 3 ^ e + (4 - p 3) ^ e + (4:ℝ) ^ e) :=
    Set.indicator_of_mem (show p 3 ∈ Ioo (0:ℝ) 4 from ⟨hp.2.1, hp.2.2⟩) _
  rw [Fin.prod_univ_four]
  simp only [fac, show (0 : Fin 4) ≠ 3 by decide, show (1 : Fin 4) ≠ 3 by decide,
    show (2 : Fin 4) ≠ 3 by decide, if_true, if_false]
  have e0 := h1 0; have e1 := h1 1; have e2 := h1 2
  simp only [Fin.castSucc_zero, Fin.castSucc_one] at e0 e1
  have e2' : (Ioo (-a k) (a k)).indicator (fun _ => (1:ℝ)) (p 2) = 1 := e2
  rw [e0, e1, e2', h3]; ring

theorem prod_fac_integrable (k : ℕ) (K : ℝ) {e : ℝ} (he : -1 < e) :
    Integrable (fun p : Point => ∏ i, fac k K e i (p i)) (volume : Measure Point) :=
  Integrable.fintype_prod (fac_integrable k K he)

/-- (a2) core: with a bound `B` on `|rS'|`, the weighted Q0box integral is finite for `lam < mu`. -/
theorem wI_fieldV_lt_top_of_bound (k : ℕ) {lam mu B : ℝ} (h : lam < mu) (s : St)
    (hB : ∀ y ∈ Icc (0:ℝ) 4, ‖deriv rS y‖ ≤ B) :
    ∫⁻ p in Q0box k, ENNReal.ofReal (weightedDensity lam (T268 k (fieldV k mu s)) p) < ⊤ := by
  have he : -1 < 2 * (mu - lam) - 1 := by linarith
  have hK0 : 0 ≤ ‖s‖ ^ 2 * (1 + 4 * (B * mu) ^ 2) := by positivity
  have hG := prod_fac_integrable k (‖s‖ ^ 2 * (1 + 4 * (B * mu) ^ 2)) he
  have hmono : ∀ p ∈ Q0box k, ENNReal.ofReal (weightedDensity lam (T268 k (fieldV k mu s)) p) ≤
      ENNReal.ofReal (∏ i, fac k (‖s‖ ^ 2 * (1 + 4 * (B * mu) ^ 2)) (2 * (mu - lam) - 1) i (p i)) := by
    intro p hp
    refine ENNReal.ofReal_le_ofReal ?_
    rw [prod_fac_eq _ _ hp]
    exact (dens_le hB hp).trans (mul_le_mul_of_nonneg_left (rS_rpow_le _ hp.2.1 hp.2.2) hK0)
  exact ((setLIntegral_mono' (Q0box_meas k) hmono).trans (setLIntegral_le_lintegral _ _)).trans_lt
    hG.lintegral_lt_top

theorem deriv_rS_bound : ∃ B : ℝ, ∀ y ∈ Icc (0:ℝ) 4, ‖deriv rS y‖ ≤ B :=
  (isCompact_Icc (a := (0:ℝ)) (b := 4)).exists_bound_of_continuousOn
    ((rS_contDiff (n := 1)).continuous_deriv le_rfl).continuousOn

/-- (a2) The weighted Q0box integral of the field is finite for `lam < mu`. -/
theorem wI_fieldV_lt_top (k : ℕ) {lam mu : ℝ} (h : lam < mu) (s : St) :
    ∫⁻ p in Q0box k, ENNReal.ofReal (weightedDensity lam (T268 k (fieldV k mu s)) p) < ⊤ := by
  obtain ⟨B, hB⟩ := deriv_rS_bound
  exact wI_fieldV_lt_top_of_bound k h s hB

theorem XlamS_mem (k : ℕ) {lam mu : ℝ} (h : lam < mu) (s : St) : fieldV k mu s ∈ XlamS k lam :=
  ⟨lift_diffOn k mu s, T_diffOn k mu s, wI_fieldV_lt_top k h s⟩

/-! ## (b) The class of the field in `XlamBar k lam` (on the T268-image; `embXS` has kernel R1). -/

/-- The field as an element of `XS k lam`. -/
def vXS (k : ℕ) {lam mu : ℝ} (h : lam < mu) (s : St) : XS k lam :=
  (⟨fieldV k mu s, XlamS_mem k h s⟩ : ↥(XlamSSub k lam))

theorem vXS_val (k : ℕ) {lam mu : ℝ} (h : lam < mu) (s : St) : XS.val (vXS k h s) = fieldV k mu s := rfl

theorem norm_emb_vXS (k : ℕ) {lam mu : ℝ} (h : lam < mu) (s : St) :
    ‖embXS k lam (vXS k h s)‖ = wN k lam (fieldV k mu s) := norm_embXS _

/-- Non-vacuity: for `s ≠ 0` the class is nonzero (the field is not in the R1 kernel). -/
theorem emb_vXS_ne_zero (k : ℕ) {lam mu : ℝ} (h : lam < mu) {s : St} (hs : s ≠ 0) :
    embXS k lam (vXS k h s) ≠ 0 := by
  intro h0
  have hz := (KWMW367R.embXS_eq_zero_iff (vXS k h s)).1 h0
  let p0 : Point := fun i => if i = 3 then 1 else 0
  have hp0 : p0 ∈ Q0box k := by
    refine ⟨fun j => ?_, by norm_num [p0], by norm_num [p0]⟩
    have ha := a_pos k
    have hj : (Fin.castSucc j : Fin 4) ≠ 3 := by
      intro hc; exact absurd (congrArg Fin.val hc) (by simp; omega)
    simp only [p0, if_neg hj]; constructor <;> linarith
  have := hz p0 hp0
  rw [vXS_val, T_eq hp0, Phi] at this
  have hr := rS_pos hp0.2.1 hp0.2.2
  exact hs ((smul_eq_zero.1 this).resolve_left (Real.rpow_pos_of_pos hr mu).ne')

/-- Card row (c), bundled: for `lam < mu` the explicit field is in `HmuS k mu` and `XlamS k lam`,
and its class in `XlamBar k lam` has norm `wN` and is nonzero for `s ≠ 0`. -/
theorem MISS_XBAR_row_c (k : ℕ) {lam mu : ℝ} (h : lam < mu) {s : St} (hs : s ≠ 0) :
    fieldV k mu s ∈ HmuS k mu ∧ fieldV k mu s ∈ XlamS k lam ∧
      ‖embXS k lam (vXS k h s)‖ = wN k lam (fieldV k mu s) ∧ embXS k lam (vXS k h s) ≠ 0 :=
  ⟨HmuS_mem k mu s, XlamS_mem k h s, norm_emb_vXS k h s, emb_vXS_ne_zero k h hs⟩

end KWMW385
