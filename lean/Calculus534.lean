import Join533
import Controls533
set_option autoImplicit false
noncomputable section
namespace KWS4S5R4
open KWCoordinateLaplacian KWMinimumTarget KWRLap453 KWEJoin467 KWE2499 KWEHead511 KWRepair528
open scoped ContDiff Topology ENNReal

theorem expLip {C x y : ℝ} (_hC : 0 ≤ C) (hx : |x| ≤ C) (hy : |y| ≤ C) :
    |Real.exp (-2*x) - Real.exp (-2*y)| ≤ 2 * Real.exp (2*C) * |x-y| := by
  trace_state
  have hx' : -2*x ∈ Set.Iic (2*C) := by have := (abs_le.mp hx).1; change -2*x ≤ 2*C; linarith
  have hy' : -2*y ∈ Set.Iic (2*C) := by have := (abs_le.mp hy).1; change -2*y ≤ 2*C; linarith
  have h := (convex_Iic (2*C)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (Real.hasDerivAt_exp z).hasDerivWithinAt)
    (fun z hz => (by simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos z)] using
      (Real.exp_le_exp.mpr hz) : ‖Real.exp z‖ ≤ Real.exp (2*C))) hy' hx'
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
  have he : |(-2)*x-(-2)*y| = 2*|x-y| := by rw [← mul_sub, abs_mul]; norm_num
  rw [he] at h
  nlinarith only [h]

theorem holderMul {s : Set Point} {f g : Point → ℝ} {F G Hf Hg : ℝ}
    (hF : 0 ≤ F) (hG : 0 ≤ G)
    (hf : ∀ p ∈ s, |f p| ≤ F) (hg : ∀ p ∈ s, |g p| ≤ G)
    (hdf : ∀ p ∈ s, ∀ q ∈ s, |f p-f q| ≤ Hf * (Real.sqrt (sqDist p q)) ^ (1/4 : ℝ))
    (hdg : ∀ p ∈ s, ∀ q ∈ s, |g p-g q| ≤ Hg * (Real.sqrt (sqDist p q)) ^ (1/4 : ℝ)) :
    ∀ p ∈ s, ∀ q ∈ s, |f p*g p-f q*g q| ≤
      (F*Hg+G*Hf) * (Real.sqrt (sqDist p q)) ^ (1/4 : ℝ) := by
  trace_state
  intro p hp q hq
  calc
    |f p*g p-f q*g q| = |f p*(g p-g q)+g q*(f p-f q)| := by congr 1; ring
    _ ≤ |f p*(g p-g q)|+|g q*(f p-f q)| := abs_add_le _ _
    _ = |f p| * |g p-g q| + |g q| * |f p-f q| := by rw [abs_mul, abs_mul]
    _ ≤ F*(Hg*(Real.sqrt (sqDist p q)) ^ (1/4 : ℝ))+
        G*(Hf*(Real.sqrt (sqDist p q)) ^ (1/4 : ℝ)) :=
      add_le_add (mul_le_mul (hf p hp) (hdg p hp q hq) (abs_nonneg _) hF)
        (mul_le_mul (hg q hq) (hdf p hp q hq) (abs_nonneg _) hG)
    _ = _ := by ring

theorem coefficient_global_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) coefficient := by
  have hx : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : Point => p.1) := contDiff_fst
  have hw : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : Point => p.2.1) := contDiff_fst.comp contDiff_snd
  have he : coefficient = (fun p : Point => ((p.1-4)^2+p.2.1^2)*((p.1+4)^2+p.2.1^2)) :=
    funext coefficient_eq
  rw [he]
  exact (((hx.sub contDiff_const).pow 2).add (hw.pow 2)).mul
    (((hx.add contDiff_const).pow 2).add (hw.pow 2))

theorem coefficient_bounds (a : Point) {R : ℝ} (hR : 0 ≤ R) :
    ∃ F H : ℝ, 0 ≤ F ∧ 0 ≤ H ∧
      (∀ p ∈ eBall a R, |coefficient p| ≤ F) ∧
      (∀ p ∈ eBall a R, ∀ q ∈ eBall a R,
        |coefficient p-coefficient q| ≤ H * (Real.sqrt (sqDist p q)) ^ (1/4 : ℝ)) := by
  obtain ⟨F, hF⟩ := (eClosedBall_compact a R hR).exists_bound_of_continuousOn
    coefficient_global_smooth.continuous.continuousOn
  obtain ⟨H, hH, hh⟩ := (KWS4S5.smooth_CH coefficient coefficient_global_smooth a R hR 0).2 0 (by omega)
  refine ⟨max F 0, H, le_max_right _ _, hH, ?_, ?_⟩
  · intro p hp
    have hh : |coefficient p| ≤ F := by simpa only [Real.norm_eq_abs] using hF p (eBall_subset_closed a R hp)
    exact hh.trans (le_max_left _ _)
  · intro p hp q hq
    simpa only [KWS4S5R3.norm_jet0_sub] using hh p (eBall_subset_closed a R hp) q (eBall_subset_closed a R hq)
end KWS4S5R4
