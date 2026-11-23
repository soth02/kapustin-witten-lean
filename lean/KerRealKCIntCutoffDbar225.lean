import KerRealRadialCutoffSmooth218

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace KerRealKCIntCutoffDbar225
open KerRealStep5RowA7PompeiuZeroDisk789
open scoped ContDiff

/-! KC-int pointwise `∂̄` bound for a radially cut-off field (planner unit kernel/225/KCI-cut,
target KERNEL-P-KC-INT-POINTWISE-BOUND-FOR-A-RADIALLY-CU-Lean).
The telescope of `cutoff_dbar_pointwise225` is the frozen STATEMENT.lean telescope, unchanged.

Route: `χ w := η (planeRadius a w / ρ)` is real C^∞ (funded `radial_cutoff_contDiff218`).
(1) `χ` is `(L/ρ)`-Lipschitz (mean value inequality for `η`, and `‖· - a‖` is 1-Lipschitz),
so `‖Dχ ζ‖ ≤ L/ρ` everywhere (`norm_fderiv_le_of_lip'`).
(2) Off the annulus `ball a ρ \ ball a (ρ/2)`, `Dχ ζ = 0`: inside `ball a (ρ/2)` the field is
eventually `1` (plateau `h1`); for `‖ζ - a‖ ≥ ρ` the chain rule gives
`Dχ ζ = deriv η (r/ρ) • D(r/ρ) ζ` with `deriv η (r/ρ) = 0` (`hd0`).
(3) Product rule: `∂̄(χg) = χ·∂̄g + g·∂̄χ`, `|χ| ≤ 1`, `|∂̄χ| ≤ (|Dχ 1| + |Dχ I|)/2 ≤ L/ρ`,
and `(u+v)² ≤ 2u² + 2v²`. -/

/-- The radial cutoff field is `(L/ρ)`-Lipschitz, so its real derivative has operator norm
at most `L/ρ` at every point (the centre included). -/
theorem radial_cutoff_fderiv_norm_le225 (η : ℝ → ℝ) (L : ℝ)
    (hη : ContDiff ℝ (∞ : WithTop ℕ∞) η)
    (hL : ∀ t : ℝ, |deriv η t| ≤ L) (a ρ : ℝ) (hρ : 0 < ρ) (ζ : ℂ) :
    ‖fderiv ℝ (fun w : ℂ => η (planeRadius a w / ρ)) ζ‖ ≤ L / ρ := by
  have hL0 : 0 ≤ L := le_trans (abs_nonneg _) (hL 0)
  have hdiff : ∀ t : ℝ, DifferentiableAt ℝ η t := fun t =>
    hη.contDiffAt.differentiableAt (by simp)
  have hlipη : ∀ s t : ℝ, |η s - η t| ≤ L * |s - t| := by
    intro s t
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := η) (s := Set.univ)
      (x := t) (y := s) (fun x _ => hdiff x)
      (fun x _ => by rw [Real.norm_eq_abs]; exact hL x) convex_univ
      (Set.mem_univ _) (Set.mem_univ _)
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
    exact h
  apply norm_fderiv_le_of_lip' ℝ (div_nonneg hL0 hρ.le)
  refine Filter.Eventually.of_forall (fun w => ?_)
  rw [Real.norm_eq_abs]
  calc |η (planeRadius a w / ρ) - η (planeRadius a ζ / ρ)|
      ≤ L * |planeRadius a w / ρ - planeRadius a ζ / ρ| := hlipη _ _
    _ = L / ρ * |planeRadius a w - planeRadius a ζ| := by
        rw [← sub_div, abs_div, abs_of_pos hρ]; ring
    _ ≤ L / ρ * ‖w - ζ‖ := by
        apply mul_le_mul_of_nonneg_left _ (div_nonneg hL0 hρ.le)
        have h := abs_norm_sub_norm_le (w - (a : ℂ)) (ζ - (a : ℂ))
        rw [sub_sub_sub_cancel_right] at h
        exact h

/-- Off the annulus `ball a ρ \ ball a (ρ/2)` the real derivative of the radial cutoff
field vanishes. -/
theorem radial_cutoff_fderiv_eq_zero225 (η : ℝ → ℝ)
    (hη : ContDiff ℝ (∞ : WithTop ℕ∞) η)
    (h1 : ∀ t : ℝ, t ≤ 1 / 2 → η t = 1)
    (hd0 : ∀ t : ℝ, (t ≤ 1 / 2 ∨ 1 ≤ t) → deriv η t = 0)
    (a ρ : ℝ) (hρ : 0 < ρ) (ζ : ℂ)
    (hζ : ζ ∉ Metric.ball (a : ℂ) ρ \ Metric.ball (a : ℂ) (ρ / 2)) :
    fderiv ℝ (fun w : ℂ => η (planeRadius a w / ρ)) ζ = 0 := by
  by_cases hin : ζ ∈ Metric.ball (a : ℂ) (ρ / 2)
  · -- plateau: the field is eventually the constant `1`
    have hev : (fun w : ℂ => η (planeRadius a w / ρ)) =ᶠ[nhds ζ] (fun _ : ℂ => (1 : ℝ)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hin] with w hw
      have hr : planeRadius a w < ρ / 2 := by
        unfold planeRadius
        rw [← dist_eq_norm]
        exact Metric.mem_ball.mp hw
      apply h1
      rw [div_le_iff₀ hρ]
      linarith
    rw [hev.fderiv_eq]
    exact fderiv_const_apply _
  · -- outside `ball a ρ`: chain rule with `deriv η (r/ρ) = 0`
    have hout : ζ ∉ Metric.ball (a : ℂ) ρ := fun h => hζ ⟨h, hin⟩
    have hr : ρ ≤ planeRadius a ζ := by
      unfold planeRadius
      rw [← dist_eq_norm]
      exact not_lt.mp (fun h => hout (Metric.mem_ball.mpr h))
    have hne : ζ - (a : ℂ) ≠ 0 := by
      intro h0
      have hz : planeRadius a ζ = 0 := by
        unfold planeRadius
        rw [h0, norm_zero]
      linarith
    have hnorm : DifferentiableAt ℝ (fun w : ℂ => ‖w - (a : ℂ)‖) ζ :=
      (differentiableAt_id.sub_const (a : ℂ)).norm ℝ hne
    have hrad : DifferentiableAt ℝ (fun w : ℂ => planeRadius a w / ρ) ζ := by
      have h := hnorm.mul_const ρ⁻¹
      refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)
      simp only [planeRadius, div_eq_mul_inv]
    have hηd : HasDerivAt η (deriv η (planeRadius a ζ / ρ)) (planeRadius a ζ / ρ) :=
      (hη.contDiffAt.differentiableAt (by simp)).hasDerivAt
    have hcomp := hηd.comp_hasFDerivAt ζ hrad.hasFDerivAt
    have hz : deriv η (planeRadius a ζ / ρ) = 0 := by
      apply hd0
      right
      rw [le_div_iff₀ hρ]
      linarith
    rw [hz, zero_smul] at hcomp
    exact hcomp.fderiv

/-- Algebraic core: for `‖c‖ ≤ 1` and `‖e‖ ≤ K`,
`‖c d + G e‖² ≤ 2‖d‖² + 2K²‖G‖²`. -/
theorem split_sq_bound225 (c d G e : ℂ) (K : ℝ) (hc : ‖c‖ ≤ 1) (he : ‖e‖ ≤ K) :
    ‖c * d + G * e‖ ^ 2 ≤ 2 * ‖d‖ ^ 2 + 2 * K ^ 2 * ‖G‖ ^ 2 := by
  have hK : 0 ≤ K := le_trans (norm_nonneg _) he
  have htri : ‖c * d + G * e‖ ≤ ‖d‖ + ‖G‖ * K := by
    calc ‖c * d + G * e‖ ≤ ‖c * d‖ + ‖G * e‖ := norm_add_le _ _
      _ = ‖c‖ * ‖d‖ + ‖G‖ * ‖e‖ := by rw [norm_mul, norm_mul]
      _ ≤ 1 * ‖d‖ + ‖G‖ * K := by
          gcongr
      _ = ‖d‖ + ‖G‖ * K := by ring
  have h0 : 0 ≤ ‖c * d + G * e‖ := norm_nonneg _
  have hsq : ‖c * d + G * e‖ ^ 2 ≤ (‖d‖ + ‖G‖ * K) ^ 2 := pow_le_pow_left₀ h0 htri 2
  nlinarith [sq_nonneg (‖d‖ - ‖G‖ * K)]

theorem cutoff_dbar_pointwise225 (η : ℝ → ℝ) (L : ℝ)
    (hη : ContDiff ℝ (∞ : WithTop ℕ∞) η)
    (h1 : ∀ t : ℝ, t ≤ 1 / 2 → η t = 1)
    (hrange : ∀ t : ℝ, 0 ≤ η t ∧ η t ≤ 1)
    (hd0 : ∀ t : ℝ, (t ≤ 1 / 2 ∨ 1 ≤ t) → deriv η t = 0)
    (hL : ∀ t : ℝ, |deriv η t| ≤ L)
    (g : ℂ → ℂ) (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g) (a ρ : ℝ) (hρ : 0 < ρ) (ζ : ℂ) :
    ‖(fderiv ℝ (fun w : ℂ => (η (planeRadius a w / ρ) : ℂ) * g w) ζ 1 +
        Complex.I * fderiv ℝ (fun w : ℂ => (η (planeRadius a w / ρ) : ℂ) * g w) ζ Complex.I) / 2‖ ^ 2 ≤
      2 * ‖(fderiv ℝ g ζ 1 + Complex.I * fderiv ℝ g ζ Complex.I) / 2‖ ^ 2 +
        2 * (L / ρ) ^ 2 *
          (Metric.ball (a : ℂ) ρ \ Metric.ball (a : ℂ) (ρ / 2)).indicator
            (fun w : ℂ => ‖g w‖ ^ 2) ζ := by
  have hχ : ContDiff ℝ (∞ : WithTop ℕ∞) (fun w : ℂ => η (planeRadius a w / ρ)) :=
    KerRealRadialCutoffSmooth218.radial_cutoff_contDiff218 η hη h1 a ρ hρ
  have hχd : DifferentiableAt ℝ (fun w : ℂ => η (planeRadius a w / ρ)) ζ :=
    hχ.contDiffAt.differentiableAt (by simp)
  have hgd : DifferentiableAt ℝ g ζ := hg.contDiffAt.differentiableAt (by simp)
  have hχc : HasFDerivAt (fun w : ℂ => (η (planeRadius a w / ρ) : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ (fun w : ℂ => η (planeRadius a w / ρ)) ζ)) ζ :=
    Complex.ofRealCLM.hasFDerivAt.comp ζ hχd.hasFDerivAt
  have hF := hχc.mul hgd.hasFDerivAt
  have hFv : ∀ v : ℂ,
      fderiv ℝ (fun w : ℂ => (η (planeRadius a w / ρ) : ℂ) * g w) ζ v =
        (η (planeRadius a ζ / ρ) : ℂ) * fderiv ℝ g ζ v +
          g ζ * (fderiv ℝ (fun w : ℂ => η (planeRadius a w / ρ)) ζ v : ℂ) := by
    intro v
    rw [hF.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]
  rw [hFv 1, hFv Complex.I]
  -- abbreviations
  set D := fderiv ℝ (fun w : ℂ => η (planeRadius a w / ρ)) ζ with hD
  set c : ℂ := (η (planeRadius a ζ / ρ) : ℂ) with hc
  set dg : ℂ := (fderiv ℝ g ζ 1 + Complex.I * fderiv ℝ g ζ Complex.I) / 2 with hdg
  set e : ℂ := ((D 1 : ℂ) + Complex.I * (D Complex.I : ℂ)) / 2 with he
  have hsplit : (c * fderiv ℝ g ζ 1 + g ζ * (D 1 : ℂ) +
      Complex.I * (c * fderiv ℝ g ζ Complex.I + g ζ * (D Complex.I : ℂ))) / 2 =
      c * dg + g ζ * e := by
    rw [hdg, he]; ring
  rw [hsplit]
  have hcle : ‖c‖ ≤ 1 := by
    rw [hc, Complex.norm_real, Real.norm_of_nonneg (hrange _).1]
    exact (hrange _).2
  have hDle : ‖D‖ ≤ L / ρ := radial_cutoff_fderiv_norm_le225 η L hη hL a ρ hρ ζ
  have hele : ‖e‖ ≤ L / ρ := by
    have hD1 : ‖(D 1 : ℂ)‖ ≤ L / ρ := by
      rw [Complex.norm_real]
      calc ‖D 1‖ ≤ ‖D‖ * ‖(1 : ℂ)‖ := D.le_opNorm 1
        _ = ‖D‖ := by rw [norm_one, mul_one]
        _ ≤ L / ρ := hDle
    have hDI : ‖(D Complex.I : ℂ)‖ ≤ L / ρ := by
      rw [Complex.norm_real]
      calc ‖D Complex.I‖ ≤ ‖D‖ * ‖Complex.I‖ := D.le_opNorm Complex.I
        _ = ‖D‖ := by rw [Complex.norm_I, mul_one]
        _ ≤ L / ρ := hDle
    have hsum : ‖(D 1 : ℂ) + Complex.I * (D Complex.I : ℂ)‖ ≤
        ‖(D 1 : ℂ)‖ + ‖(D Complex.I : ℂ)‖ := by
      calc ‖(D 1 : ℂ) + Complex.I * (D Complex.I : ℂ)‖
          ≤ ‖(D 1 : ℂ)‖ + ‖Complex.I * (D Complex.I : ℂ)‖ := norm_add_le _ _
        _ = ‖(D 1 : ℂ)‖ + ‖(D Complex.I : ℂ)‖ := by rw [norm_mul, Complex.norm_I, one_mul]
    have h2 : ‖(2 : ℂ)‖ = 2 := by simp
    rw [he, norm_div, h2]
    linarith
  by_cases hann : ζ ∈ Metric.ball (a : ℂ) ρ \ Metric.ball (a : ℂ) (ρ / 2)
  · simp only [Set.indicator_of_mem hann]
    have h := split_sq_bound225 c dg (g ζ) e (L / ρ) hcle hele
    linarith
  · simp only [Set.indicator_of_not_mem hann, mul_zero, add_zero]
    have hD0 : D = 0 := radial_cutoff_fderiv_eq_zero225 η hη h1 hd0 a ρ hρ ζ hann
    have he0 : ‖e‖ ≤ 0 := by
      rw [he, hD0]
      simp
    have h := split_sq_bound225 c dg (g ζ) e 0 hcle he0
    nlinarith [h]

end KerRealKCIntCutoffDbar225
