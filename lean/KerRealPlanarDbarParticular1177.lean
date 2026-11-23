import KerRealCenteredPompeiu845
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
namespace KerRealPlanarDbarParticular1177

/-- Complex conjugation, written as the literal real map `z ↦ conj z`, has dbar equal to one. -/
theorem conj_dbar (w : ℂ) :
    (fderiv ℝ (fun z : ℂ => (starRingEnd ℂ) z) w 1 +
      Complex.I * fderiv ℝ (fun z : ℂ => (starRingEnd ℂ) z) w Complex.I) / 2 = 1 := by
  have hc : (fun z : ℂ => (starRingEnd ℂ) z) = ⇑Complex.conjCLE := by
    funext z; rfl
  rw [hc, ContinuousLinearEquiv.fderiv]
  simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_one, Complex.conj_I]
  linear_combination (-1/2 : ℂ) * Complex.I_sq

theorem conj_contDiff : ContDiff ℝ 1 (fun z : ℂ => (starRingEnd ℂ) z) := by
  have hc : (fun z : ℂ => (starRingEnd ℂ) z) = ⇑Complex.conjCLE := by
    funext z; rfl
  rw [hc]
  exact Complex.conjCLE.contDiff

/-- The Cauchy kernel is integrable on every centered ball: the 845 integrability clause at `Q = conj`. -/
theorem inv_integrableOn_ball (B : ℝ) (hB : 0 < B) :
    IntegrableOn (fun w : ℂ => w⁻¹) (Metric.ball (0 : ℂ) B) := by
  have h := (KerRealCenteredPompeiu845.centered_pompeiu
    (fun z : ℂ => (starRingEnd ℂ) z) conj_contDiff 0 B hB).1
  simp only [sub_zero, conj_dbar, mul_one] at h
  exact h

theorem inv_locallyIntegrable : LocallyIntegrable (fun w : ℂ => w⁻¹) volume := by
  intro x
  refine ⟨Metric.ball (0 : ℂ) (‖x‖ + 1), Metric.isOpen_ball.mem_nhds ?_,
    inv_integrableOn_ball _ (by positivity)⟩
  rw [mem_ball_zero_iff]
  linarith

theorem kernel_locallyIntegrable : LocallyIntegrable (fun t : ℂ => -(t⁻¹)) volume :=
  inv_locallyIntegrable.neg

/-- The (totalized) Cauchy transform as a convolution with `t ↦ -t⁻¹`. -/
theorem cauchy_eq_convolution (g : ℂ → ℂ) (ζ : ℂ) :
    (∫ η : ℂ, g (ζ + η) / η) =
      convolution (fun t : ℂ => -(t⁻¹)) g (ContinuousLinearMap.mul ℝ ℂ) volume ζ := by
  rw [convolution_def, ← integral_neg_eq_self (fun η : ℂ => g (ζ + η) / η) volume]
  congr 1
  funext t
  simp only [ContinuousLinearMap.mul_apply', sub_eq_add_neg, div_eq_mul_inv, inv_neg]
  ring

theorem psi_eq (h : ℂ → ℂ) :
    (fun ζ : ℂ => -((Real.pi : ℂ)⁻¹) * ∫ η : ℂ, h (ζ + η) / η) =
      fun ζ => -((Real.pi : ℂ)⁻¹) *
        convolution (fun t : ℂ => -(t⁻¹)) h (ContinuousLinearMap.mul ℝ ℂ) volume ζ := by
  funext ζ
  rw [cauchy_eq_convolution]

/-- Translation of the Cauchy transform to the `w - ζ` form. -/
theorem cauchy_translate (G : ℂ → ℂ) (ζ : ℂ) :
    (∫ η : ℂ, G (ζ + η) / η) = ∫ w : ℂ, G w / (w - ζ) := by
  have h := integral_add_left_eq_self (μ := (volume : Measure ℂ))
    (fun w : ℂ => G w / (w - ζ)) ζ
  simp only [add_sub_cancel_left] at h
  exact h

theorem one_le_top : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
  WithTop.coe_le_coe.mpr le_top

/-- (P0) Exact compact-support Cauchy–Pompeiu formula (1174 PROOF Lemma 4). -/
theorem pompeiu_compactSupport1177 (h : ℂ → ℂ) (hh : ContDiff ℝ (↑(⊤ : ℕ∞)) h)
    (hc : HasCompactSupport h) : ∀ ζ : ℂ, h ζ = -((Real.pi : ℂ)⁻¹) * ∫ w : ℂ,
      ((fderiv ℝ h w 1 + Complex.I * fderiv ℝ h w Complex.I) / 2) / (w - ζ) := by
  intro ζ
  obtain ⟨B, hB, hsub⟩ := hc.isCompact.isBounded.subset_ball_lt 0 ζ
  have h1 : ContDiff ℝ 1 h := hh.of_le one_le_top
  obtain ⟨-, heq⟩ := KerRealCenteredPompeiu845.centered_pompeiu h h1 ζ B hB
  have hcirc : (fun θ : ℝ => h (ζ + (B : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) =
      fun _ => 0 := by
    funext θ
    apply image_eq_zero_of_nmem_tsupport
    intro hmem
    have hb := hsub hmem
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hB] at hb
    exact lt_irrefl _ hb
  have hball : (∫ w : ℂ in Metric.ball ζ B, (w - ζ)⁻¹ *
      ((fderiv ℝ h w 1 + Complex.I * fderiv ℝ h w Complex.I) / 2)) =
      ∫ w : ℂ, (w - ζ)⁻¹ * ((fderiv ℝ h w 1 + Complex.I * fderiv ℝ h w Complex.I) / 2) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro w hw
    have hnot : w ∉ tsupport h := fun hm => hw (hsub hm)
    have hd : fderiv ℝ h w = 0 := by
      by_contra hne
      exact hnot (support_fderiv_subset ℝ (Function.mem_support.mpr hne))
    simp [hd]
  rw [hcirc, hball, intervalIntegral.integral_zero, mul_zero, zero_sub] at heq
  have hint : (∫ w : ℂ, ((fderiv ℝ h w 1 + Complex.I * fderiv ℝ h w Complex.I) / 2) / (w - ζ)) =
      ∫ w : ℂ, (w - ζ)⁻¹ * ((fderiv ℝ h w 1 + Complex.I * fderiv ℝ h w Complex.I) / 2) := by
    congr 1
    funext w
    exact div_eq_inv_mul _ _
  rw [hint, neg_mul]
  exact heq

/-- (P1) The particular solution is smooth. -/
theorem dbar_particular_smooth1177 (h : ℂ → ℂ) (hh : ContDiff ℝ (↑(⊤ : ℕ∞)) h)
    (hc : HasCompactSupport h) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (fun ζ : ℂ => -((Real.pi : ℂ)⁻¹) * ∫ η : ℂ, h (ζ + η) / η) := by
  rw [psi_eq]
  exact contDiff_const.mul
    (hc.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℂ) kernel_locallyIntegrable hh)

/-- dbar commutes with the convolution: the linear-combination step. -/
theorem conv_dbar (h : ℂ → ℂ) (h1 : ContDiff ℝ 1 h) (hc : HasCompactSupport h) (ζ : ℂ) :
    (convolution (fun t : ℂ => -(t⁻¹)) (fun a => fderiv ℝ h a 1)
        (ContinuousLinearMap.mul ℝ ℂ) volume ζ +
      Complex.I * convolution (fun t : ℂ => -(t⁻¹)) (fun a => fderiv ℝ h a Complex.I)
        (ContinuousLinearMap.mul ℝ ℂ) volume ζ) / 2 =
      convolution (fun t : ℂ => -(t⁻¹))
        (fun a => (fderiv ℝ h a 1 + Complex.I * fderiv ℝ h a Complex.I) / 2)
        (ContinuousLinearMap.mul ℝ ℂ) volume ζ := by
  have hcont := h1.continuous_fderiv le_rfl
  have hcs := hc.fderiv ℝ
  have c1 : Continuous (fun a => fderiv ℝ h a 1) := hcont.clm_apply continuous_const
  have c2 : Continuous (fun a => fderiv ℝ h a Complex.I) := hcont.clm_apply continuous_const
  have s1 : HasCompactSupport (fun a => fderiv ℝ h a 1) :=
    hcs.comp_left (g := fun A : ℂ →L[ℝ] ℂ => A 1) (by simp)
  have s2 : HasCompactSupport (fun a => fderiv ℝ h a Complex.I) :=
    hcs.comp_left (g := fun A : ℂ →L[ℝ] ℂ => A Complex.I) (by simp)
  have i1 : Integrable (fun t : ℂ => -(t⁻¹) * fderiv ℝ h (ζ - t) 1) volume :=
    s1.convolutionExists_right (ContinuousLinearMap.mul ℝ ℂ) kernel_locallyIntegrable c1 ζ
  have i2 : Integrable (fun t : ℂ => -(t⁻¹) * fderiv ℝ h (ζ - t) Complex.I) volume :=
    s2.convolutionExists_right (ContinuousLinearMap.mul ℝ ℂ) kernel_locallyIntegrable c2 ζ
  simp only [convolution_def, ContinuousLinearMap.mul_apply']
  calc ((∫ t : ℂ, -(t⁻¹) * fderiv ℝ h (ζ - t) 1) +
        Complex.I * ∫ t : ℂ, -(t⁻¹) * fderiv ℝ h (ζ - t) Complex.I) / 2
      = ((∫ t : ℂ, -(t⁻¹) * fderiv ℝ h (ζ - t) 1) +
        ∫ t : ℂ, Complex.I * (-(t⁻¹) * fderiv ℝ h (ζ - t) Complex.I)) / 2 := by
        rw [integral_const_mul]
    _ = (∫ t : ℂ, (-(t⁻¹) * fderiv ℝ h (ζ - t) 1 +
        Complex.I * (-(t⁻¹) * fderiv ℝ h (ζ - t) Complex.I))) / 2 := by
        rw [integral_add i1 (i2.const_mul Complex.I)]
    _ = ∫ t : ℂ, (-(t⁻¹) * fderiv ℝ h (ζ - t) 1 +
        Complex.I * (-(t⁻¹) * fderiv ℝ h (ζ - t) Complex.I)) / 2 := by
        rw [integral_div]
    _ = ∫ t : ℂ, -(t⁻¹) * ((fderiv ℝ h (ζ - t) 1 +
        Complex.I * fderiv ℝ h (ζ - t) Complex.I) / 2) := by
        congr 1
        funext t
        ring

/-- (P2) The particular solution solves dbar Ψ = h. -/
theorem dbar_particular_eq1177 (h : ℂ → ℂ) (hh : ContDiff ℝ (↑(⊤ : ℕ∞)) h)
    (hc : HasCompactSupport h) : ∀ ζ : ℂ,
    ((fderiv ℝ (fun ζ : ℂ => -((Real.pi : ℂ)⁻¹) * ∫ η : ℂ, h (ζ + η) / η) ζ 1 +
      Complex.I * fderiv ℝ (fun ζ : ℂ => -((Real.pi : ℂ)⁻¹) * ∫ η : ℂ, h (ζ + η) / η) ζ
        Complex.I) / 2) = h ζ := by
  intro ζ
  have h1 : ContDiff ℝ 1 h := hh.of_le one_le_top
  have hcont := h1.continuous_fderiv le_rfl
  have hcs := hc.fderiv ℝ
  have hD := hc.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℂ)
    kernel_locallyIntegrable h1 ζ
  have hΨ := hD.const_mul (-((Real.pi : ℂ)⁻¹))
  rw [psi_eq, hΨ.fderiv, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, smul_eq_mul,
    convolution_precompR_apply (ContinuousLinearMap.mul ℝ ℂ) kernel_locallyIntegrable hcs hcont ζ 1,
    convolution_precompR_apply (ContinuousLinearMap.mul ℝ ℂ) kernel_locallyIntegrable hcs hcont ζ
      Complex.I]
  have hcomb := conv_dbar h h1 hc ζ
  calc (-((Real.pi : ℂ)⁻¹) * convolution (fun t : ℂ => -(t⁻¹)) (fun a => fderiv ℝ h a 1)
          (ContinuousLinearMap.mul ℝ ℂ) volume ζ +
        Complex.I * (-((Real.pi : ℂ)⁻¹) * convolution (fun t : ℂ => -(t⁻¹))
          (fun a => fderiv ℝ h a Complex.I) (ContinuousLinearMap.mul ℝ ℂ) volume ζ)) / 2
      = -((Real.pi : ℂ)⁻¹) * ((convolution (fun t : ℂ => -(t⁻¹)) (fun a => fderiv ℝ h a 1)
          (ContinuousLinearMap.mul ℝ ℂ) volume ζ +
        Complex.I * convolution (fun t : ℂ => -(t⁻¹))
          (fun a => fderiv ℝ h a Complex.I) (ContinuousLinearMap.mul ℝ ℂ) volume ζ) / 2) := by
        ring
    _ = -((Real.pi : ℂ)⁻¹) * convolution (fun t : ℂ => -(t⁻¹))
        (fun a => (fderiv ℝ h a 1 + Complex.I * fderiv ℝ h a Complex.I) / 2)
        (ContinuousLinearMap.mul ℝ ℂ) volume ζ := by
        rw [hcomb]
    _ = -((Real.pi : ℂ)⁻¹) * ∫ w : ℂ,
        ((fderiv ℝ h w 1 + Complex.I * fderiv ℝ h w Complex.I) / 2) / (w - ζ) := by
        rw [← cauchy_eq_convolution,
          cauchy_translate (fun w => (fderiv ℝ h w 1 + Complex.I * fderiv ℝ h w Complex.I) / 2) ζ]
    _ = h ζ := (pompeiu_compactSupport1177 h hh hc ζ).symm

end KerRealPlanarDbarParticular1177
