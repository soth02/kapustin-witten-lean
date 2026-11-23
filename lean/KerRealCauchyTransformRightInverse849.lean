import KerRealCauchyTransformSmooth842
import KerRealCenteredPompeiu845
import Mathlib.MeasureTheory.Group.Integral
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace KerRealCauchyTransformRightInverse849

/-- Restriction to a horizontal slice inserts a zero height component. -/
theorem slice_fderiv (F : ℂ × ℝ → ℂ) (a : ℂ) (t : ℝ)
    (hF : DifferentiableAt ℝ F (a,t)) (z : ℂ) :
    fderiv ℝ (fun w : ℂ => F (w,t)) a z = fderiv ℝ F (a,t) (z,0) := by
  exact congrArg (fun L : ℂ →L[ℝ] ℂ => L z)
    (hF.hasFDerivAt.comp a (hasFDerivAt_prodMk_left a t)).fderiv

theorem slice_contDiff (J : Set ℝ) (q : ℂ × ℝ → ℂ)
    (hq : ContDiffOn ℝ (∞ : WithTop ℕ∞) q {p : ℂ × ℝ | p.2 ∈ J})
    (t : ℝ) (ht : t ∈ J) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun w : ℂ => q (w,t)) := by
  apply contDiffOn_univ.mp
  exact hq.comp ((contDiff_id.prodMk contDiff_const).contDiffOn) (fun _ _ => ht)

/-- Only the strict exterior is used; the later radius has a margin of one. -/
theorem slice_derivative_zero (J : Set ℝ) (hJ : IsOpen J) (q : ℂ × ℝ → ℂ)
    (A : ℝ)
    (hsupp : ∀ w : ℂ, ∀ t : ℝ, t ∈ J → A ≤ ‖w‖ → q (w,t) = 0)
    (a : ℂ) (t : ℝ) (ht : t ∈ J) (ha : A < ‖a‖) :
    fderiv ℝ (fun w : ℂ => q (w,t)) a = 0 := by
  have ho : IsOpen {w : ℂ | A < ‖w‖} := isOpen_lt continuous_const continuous_norm
  have he : (fun w : ℂ => q (w,t)) =ᶠ[nhds a] (fun _ => (0 : ℂ)) := by
    filter_upwards [ho.mem_nhds ha] with w hw
    exact hsupp w t ht hw.le
  simpa only [fderiv_const] using he.fderiv_eq (𝕜 := ℝ)

/-- Centered Pompeiu with the boundary term killed by horizontal support. -/
theorem supported_pompeiu (J : Set ℝ) (hJ : IsOpen J) (q : ℂ × ℝ → ℂ)
    (A : ℝ) (hA : 0 < A)
    (hq : ContDiffOn ℝ (∞ : WithTop ℕ∞) q {p : ℂ × ℝ | p.2 ∈ J})
    (hsupp : ∀ w : ℂ, ∀ t : ℝ, t ∈ J → A ≤ ‖w‖ → q (w,t) = 0)
    (a : ℂ) (t : ℝ) (ht : t ∈ J) :
    Integrable (fun w : ℂ => (w-a)⁻¹ *
      ((fderiv ℝ (fun z : ℂ => q (z,t)) w 1 +
        Complex.I * fderiv ℝ (fun z : ℂ => q (z,t)) w Complex.I)/2)) ∧
    q (a,t) = -(Real.pi : ℂ)⁻¹ * (∫ w : ℂ, (w-a)⁻¹ *
      ((fderiv ℝ (fun z : ℂ => q (z,t)) w 1 +
        Complex.I * fderiv ℝ (fun z : ℂ => q (z,t)) w Complex.I)/2)) := by
  let Q : ℂ → ℂ := fun w => q (w,t)
  let g : ℂ → ℂ := fun w =>
    (fderiv ℝ Q w 1 + Complex.I * fderiv ℝ Q w Complex.I)/2
  let B : ℝ := ‖a‖ + A + 1
  have hB : 0 < B := by dsimp [B]; have := norm_nonneg a; linarith
  have hQ : ContDiff ℝ 1 Q := (slice_contDiff J q hq t ht).of_le (by simp)
  obtain ⟨hi, he⟩ := KerRealCenteredPompeiu845.centered_pompeiu Q hQ a B hB
  have hext : ∀ w : ℂ, w ∉ Metric.ball a B → A < ‖w‖ := by
    intro w hw
    have hw' : B ≤ ‖w-a‖ := by simpa only [Metric.mem_ball, dist_eq_norm, not_lt] using hw
    have hn := norm_sub_le w a
    dsimp [B] at hw'
    linarith
  have hz : ∀ w : ℂ, w ∉ Metric.ball a B → (w-a)⁻¹ * g w = 0 := by
    intro w hw
    have hd := slice_derivative_zero J hJ q A hsupp w t ht (hext w hw)
    simp only [g, Q, hd, ContinuousLinearMap.zero_apply, mul_zero, add_zero, zero_div]
  have hglobal : Integrable (fun w : ℂ => (w-a)⁻¹ * g w) :=
    hi.integrable_of_forall_not_mem_eq_zero hz
  have harea : (∫ w : ℂ in Metric.ball a B, (w-a)⁻¹ * g w) =
      ∫ w : ℂ, (w-a)⁻¹ * g w := setIntegral_eq_integral_of_forall_compl_eq_zero hz
  have hcircle : ∀ θ : ℝ, Q (a + (B : ℂ)*Complex.exp ((θ : ℂ)*Complex.I)) = 0 := by
    intro θ
    apply hsupp _ t ht
    have hn : ‖(B : ℂ) * Complex.exp ((θ : ℂ)*Complex.I)‖ = B := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hB]
    have hh := norm_sub_le (a + (B : ℂ)*Complex.exp ((θ : ℂ)*Complex.I)) a
    rw [add_sub_cancel_left, hn] at hh
    dsimp [B] at hh
    linarith
  have hcirci : (∫ θ : ℝ in (0)..(2*Real.pi),
      Q (a + (B : ℂ)*Complex.exp ((θ : ℂ)*Complex.I))) = 0 := by
    simp only [hcircle, intervalIntegral.integral_zero]
  refine ⟨hglobal, ?_⟩
  change Q a = -(Real.pi : ℂ)⁻¹ * (∫ w : ℂ, (w-a)⁻¹ * g w)
  change Q a = _ - (Real.pi : ℂ)⁻¹ *
    (∫ w : ℂ in Metric.ball a B, (w-a)⁻¹ * g w) at he
  rw [hcirci, mul_zero, zero_sub, harea] at he
  simpa only [neg_mul] using he

theorem cauchy_transform_dbar
    (J : Set ℝ) (hJ : IsOpen J) (q : ℂ × ℝ → ℂ) (A : ℝ) (hA : 0 < A)
    (hq : ContDiffOn ℝ (∞ : WithTop ℕ∞) q {p : ℂ × ℝ | p.2 ∈ J})
    (hsupp : ∀ w : ℂ, ∀ t : ℝ, t ∈ J → A ≤ ‖w‖ → q (w,t) = 0) :
    ∀ (a : ℂ) (t : ℝ), t ∈ J →
      (fderiv ℝ (fun w : ℂ => ∫ v : ℂ,
          (Real.pi : ℂ)⁻¹ * v⁻¹ * q (w-v,t)) a 1 +
        Complex.I * fderiv ℝ (fun w : ℂ => ∫ v : ℂ,
          (Real.pi : ℂ)⁻¹ * v⁻¹ * q (w-v,t)) a Complex.I) / 2 = q (a,t) := by
  intro a t ht
  let Q : ℂ → ℂ := fun w => q (w,t)
  let P : ℂ × ℝ → ℂ := fun p => ∫ v : ℂ, (Real.pi : ℂ)⁻¹ * v⁻¹ * q (p.1-v,p.2)
  let k : ℂ → ℂ := fun v => (Real.pi : ℂ)⁻¹ * v⁻¹
  let g : ℂ → ℂ := fun w => (fderiv ℝ Q w 1 + Complex.I * fderiv ℝ Q w Complex.I)/2
  obtain ⟨hi, hd⟩ := KerRealCauchyTransformFirstDerivative839.hasFDerivAt_cauchy_transform
    J hJ q A hA hq hsupp (a,t) ht
  have hqd (w : ℂ) : DifferentiableAt ℝ q (w,t) :=
    (hq.contDiffAt ((hJ.preimage continuous_snd).mem_nhds ht)).differentiableAt (by simp)
  have hdir (z : ℂ) : fderiv ℝ (fun w : ℂ => P (w,t)) a z =
      ∫ v : ℂ, k v * fderiv ℝ Q (a-v) z := by
    rw [slice_fderiv P a t hd.differentiableAt z]
    rw [KerRealCauchyTransformSmooth842.derivative_apply_eq J hJ q A hA hq hsupp (a,t) (z,0) ht]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun v => by
      change k v * fderiv ℝ q (a-v,t) (z,0) =
        k v * fderiv ℝ (fun w : ℂ => q (w,t)) (a-v) z
      rw [slice_fderiv q (a-v) t (hqd (a-v)) z]
  have hint (z : ℂ) : Integrable (fun v : ℂ => k v * fderiv ℝ Q (a-v) z) := by
    have hh := (ContinuousLinearMap.apply ℝ ℂ (z,(0 : ℝ))).integrable_comp hi
    apply hh.congr
    exact Filter.Eventually.of_forall fun v => by
      change (((Real.pi : ℂ)⁻¹ * v⁻¹) •
        fderiv ℝ (fun u : ℂ × ℝ => q (u.1-v,u.2)) (a,t)) (z,0) =
        k v * fderiv ℝ (fun w : ℂ => q (w,t)) (a-v) z
      rw [ContinuousLinearMap.smul_apply,
        KerRealCauchyTransformFirstDerivative839.shifted_fderiv]
      rw [slice_fderiv q (a-v) t (hqd (a-v)) z]
      rfl
  have hconv : (fderiv ℝ (fun w : ℂ => P (w,t)) a 1 +
      Complex.I * fderiv ℝ (fun w : ℂ => P (w,t)) a Complex.I)/2 =
      ∫ v : ℂ, k v * g (a-v) := by
    rw [hdir 1, hdir Complex.I, ← integral_const_mul,
      ← integral_add (hint 1) ((hint Complex.I).const_mul Complex.I), ← integral_div]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun v => by dsimp [g]; ring
  obtain ⟨harea, hpomp⟩ := supported_pompeiu J hJ q A hA hq hsupp a t ht
  have htransport : (∫ v : ℂ, k v * g (a-v)) =
      -(Real.pi : ℂ)⁻¹ * (∫ w : ℂ, (w-a)⁻¹ * g w) := by
    have hsub := integral_sub_left_eq_self (fun w : ℂ => (w-a)⁻¹ * g w) volume a
    have he : (∫ v : ℂ, k v * g (a-v)) =
        -(Real.pi : ℂ)⁻¹ * (∫ v : ℂ, ((a-v)-a)⁻¹ * g (a-v)) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun v => by
        simp only [sub_sub_cancel_left, inv_neg, k]
        ring
    rw [he, hsub]
  change (fderiv ℝ (fun w : ℂ => P (w,t)) a 1 +
    Complex.I * fderiv ℝ (fun w : ℂ => P (w,t)) a Complex.I)/2 = q (a,t)
  rw [hconv, htransport]
  exact hpomp.symm
end KerRealCauchyTransformRightInverse849
