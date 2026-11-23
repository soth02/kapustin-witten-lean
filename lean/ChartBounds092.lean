/-
Packet 092 LANE B — generic local chart estimates near the north pole.

Purely generic real analysis.  Nothing here mentions an actual field, a mode law,
a sign, or a `Y091` clause; the only inputs are

  * `F : ℝ × ℝ → (Fin 3 → ℝ)` is `C¹` at the chart point `(0,0)`,
  * its third coordinate vanishes there, `F (0,0) 2 = 0`,
  * the profile `y` agrees with the ray restriction `h ↦ F (s h, 0)`,
    `s h = √(1 - h²)`, on an explicit LEFT NEIGHBOURHOOD `Ioo ρ₀ 1` of the pole.

The conclusion is the weighted package the frozen plan asks for:

  |y 0| ≤ C,  |y 1| ≤ C,  |y 2| ≤ C·s,  s·|y i'| ≤ C  (all i),  y 2 → 0 at 1⁻.

The WEIGHT matters.  A bare bound on `|y i'|` is FALSE in general: for the smooth
chart `F (x₁,x₂) = ![0,0,x₁]` one gets `y 2 h = s h` and `deriv (y · 2) h = -h/s h`,
which blows up as `h → 1⁻`, while `s·|y 2'| = h ≤ 1`.  Smoothness lives in the
DISTANCE coordinate `s`, not in the height `h`, and `ds/dh = -h/s` is exactly the
unbounded factor.

Local chart agreement is used on the OPEN set `Ioo ρ 1`, through
`Filter.EventuallyEq.deriv_eq`, so the derivatives genuinely agree; equality of
values at a single point would not suffice.
-/
import SeedCalculus091
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Order.OrderClosed

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace KWLaneB092

open Set Filter Topology

/-! ### 1. C¹ control of the ray restriction of the chart near `0`. -/

/-- From `C¹` at the chart point: a radius `η` and ONE constant `L` bounding both
the increment of the ray restriction and each of its coordinate derivatives. -/
theorem chart_ray_bound092 {F : ℝ × ℝ → (Fin 3 → ℝ)} (hF : ContDiffAt ℝ 1 F (0, 0)) :
    ∃ η L : ℝ, 0 < η ∧ 0 ≤ L ∧
      (∀ t : ℝ, |t| ≤ η → DifferentiableAt ℝ (fun u : ℝ => F (u, 0)) t) ∧
      (∀ t : ℝ, |t| ≤ η → ‖F (t, 0) - F (0, 0)‖ ≤ L * |t|) ∧
      (∀ t : ℝ, |t| ≤ η → ∀ i : Fin 3, |deriv (fun u : ℝ => F (u, 0) i) t| ≤ L) := by
  have hmap : ContDiffAt ℝ 1 (fun t : ℝ => ((t : ℝ), (0 : ℝ))) 0 :=
    contDiffAt_id.prodMk contDiffAt_const
  have hG : ContDiffAt ℝ 1 (fun t : ℝ => F (t, 0)) 0 := ContDiffAt.comp (0 : ℝ) hF hmap
  obtain ⟨u, hu, hCu⟩ := hG.contDiffOn (le_refl (1 : WithTop ℕ∞)) (by simp)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hu
  have hCball : ContDiffOn ℝ 1 (fun t : ℝ => F (t, 0)) (Metric.ball (0 : ℝ) ε) :=
    hCu.mono hball
  have hη : (0 : ℝ) < ε / 2 := by positivity
  have hmem : ∀ t : ℝ, |t| ≤ ε / 2 → t ∈ Metric.ball (0 : ℝ) ε := by
    intro t ht
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero]
    linarith
  have hdiff : ∀ t : ℝ, |t| ≤ ε / 2 → DifferentiableAt ℝ (fun u : ℝ => F (u, 0)) t := by
    intro t ht
    exact ((hCball.differentiableOn le_rfl) t (hmem t ht)).differentiableAt
      (Metric.isOpen_ball.mem_nhds (hmem t ht))
  have hcont : ContinuousOn (deriv (fun t : ℝ => F (t, 0))) (Metric.ball (0 : ℝ) ε) :=
    hCball.continuousOn_deriv_of_isOpen Metric.isOpen_ball le_rfl
  have hIccsub : Icc (-(ε / 2)) (ε / 2) ⊆ Metric.ball (0 : ℝ) ε := by
    intro t ht
    exact hmem t (abs_le.2 ⟨ht.1, ht.2⟩)
  obtain ⟨L, hL⟩ :=
    (isCompact_Icc (a := -(ε / 2)) (b := ε / 2)).exists_bound_of_continuousOn
      (hcont.mono hIccsub)
  have hzero : (0 : ℝ) ∈ Icc (-(ε / 2)) (ε / 2) := ⟨by linarith, by linarith⟩
  have hL0 : 0 ≤ L := le_trans (norm_nonneg _) (hL 0 hzero)
  refine ⟨ε / 2, L, hη, hL0, hdiff, ?_, ?_⟩
  · intro t ht
    have htI : t ∈ Icc (-(ε / 2)) (ε / 2) := abs_le.1 ht
    have hmvt :
        ‖(fun u : ℝ => F (u, 0)) t - (fun u : ℝ => F (u, 0)) 0‖ ≤ L * ‖t - 0‖ :=
      (convex_Icc (-(ε / 2)) (ε / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun x hx => ((hdiff x (abs_le.2 ⟨hx.1, hx.2⟩)).hasDerivAt).hasDerivWithinAt)
        (fun x hx => hL x hx) hzero htI
    simpa [Real.norm_eq_abs] using hmvt
  · intro t ht i
    have htI : t ∈ Icc (-(ε / 2)) (ε / 2) := abs_le.1 ht
    have hd : HasDerivAt (fun u : ℝ => F (u, 0) i)
        ((deriv (fun u : ℝ => F (u, 0)) t) i) t :=
      hasDerivAt_pi.1 (hdiff t ht).hasDerivAt i
    rw [hd.deriv]
    have h1 : |(deriv (fun u : ℝ => F (u, 0)) t) i|
        ≤ ‖deriv (fun u : ℝ => F (u, 0)) t‖ := by
      simpa [Real.norm_eq_abs] using
        norm_le_pi_norm (deriv (fun u : ℝ => F (u, 0)) t) i
    exact h1.trans (hL t htI)

/-! ### 2. The primary lane-B target. -/

/-- **Packet 092 lane B primary target.**  A profile that agrees with the ray
restriction of a chart which is `C¹` at the pole and whose third coordinate
vanishes there satisfies, on some left neighbourhood of `1`, the value bound, the
`O(s)` decay of coordinate `2`, the WEIGHTED derivative bound, and the left limit
`y 2 → 0`.  No sign, identity or integrability statement is assumed or produced. -/
theorem chartBounds092 {F : ℝ × ℝ → (Fin 3 → ℝ)} {y : ℝ → (Fin 3 → ℝ)} {ρ₀ : ℝ}
    (hF : ContDiffAt ℝ 1 F (0, 0)) (hF2 : F (0, 0) 2 = 0)
    (hρ₀ : 0 < ρ₀) (hρ₀1 : ρ₀ < 1)
    (hagree : ∀ h ∈ Set.Ioo ρ₀ 1, y h = F (Real.sqrt (1 - h ^ 2), 0)) :
    ∃ C ρ : ℝ, 0 ≤ C ∧ ρ₀ ≤ ρ ∧ ρ < 1 ∧
      (∀ h ∈ Set.Ioo ρ 1,
          |y h 0| ≤ C ∧ |y h 1| ≤ C ∧ |y h 2| ≤ C * Real.sqrt (1 - h ^ 2) ∧
          ∀ i : Fin 3, Real.sqrt (1 - h ^ 2) * |deriv (fun t => y t i) h| ≤ C) ∧
      Filter.Tendsto (fun h => y h 2) (nhdsWithin 1 (Set.Iio (1 : ℝ))) (nhds 0) := by
  obtain ⟨η, L, hη, hL0, hdiff, hincr, hderiv⟩ := chart_ray_bound092 hF
  -- the working radius in the distance coordinate
  set ε : ℝ := min η 1 with hεdef
  have hε0 : 0 < ε := lt_min hη one_pos
  have hε1 : ε ≤ 1 := min_le_right _ _
  have hεη : ε ≤ η := min_le_left _ _
  have hεsq : (0 : ℝ) ≤ 1 - ε ^ 2 := by nlinarith
  set ρ : ℝ := max ρ₀ (Real.sqrt (1 - ε ^ 2)) with hρdef
  have hρ0 : ρ₀ ≤ ρ := le_max_left _ _
  have hρsqrt : Real.sqrt (1 - ε ^ 2) ≤ ρ := le_max_right _ _
  have hρ1 : ρ < 1 := by
    refine max_lt hρ₀1 ?_
    have h1 : (1 : ℝ) - ε ^ 2 < 1 := by nlinarith
    have h2 := Real.sqrt_lt_sqrt hεsq h1
    simpa using h2
  -- pointwise facts on the working interval
  have hfacts : ∀ h ∈ Ioo ρ 1,
      0 < h ∧ h < 1 ∧ 0 < Real.sqrt (1 - h ^ 2) ∧ Real.sqrt (1 - h ^ 2) ≤ ε := by
    intro h hh
    have hh0 : 0 < h := lt_of_lt_of_le hρ₀ (le_trans hρ0 (le_of_lt hh.1))
    have hh1 : h < 1 := hh.2
    have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
    have hspos : 0 < Real.sqrt (1 - h ^ 2) := Real.sqrt_pos.2 hpos
    have hhgt : Real.sqrt (1 - ε ^ 2) < h := lt_of_le_of_lt hρsqrt hh.1
    have hsqe : Real.sqrt (1 - ε ^ 2) ^ 2 = 1 - ε ^ 2 := Real.sq_sqrt hεsq
    have hlt : 1 - h ^ 2 < ε ^ 2 := by
      nlinarith [Real.sqrt_nonneg (1 - ε ^ 2), hhgt, hsqe]
    have hle : Real.sqrt (1 - h ^ 2) ≤ ε := by
      have := Real.sqrt_lt_sqrt (le_of_lt hpos) hlt
      rw [Real.sqrt_sq (le_of_lt hε0)] at this
      exact le_of_lt this
    exact ⟨hh0, hh1, hspos, hle⟩
  -- the value of the profile is the ray restriction
  have hval : ∀ h ∈ Ioo ρ 1, ∀ i : Fin 3,
      y h i = F (Real.sqrt (1 - h ^ 2), 0) i := by
    intro h hh i
    rw [hagree h ⟨lt_of_le_of_lt hρ0 hh.1, hh.2⟩]
  -- the two value bounds and the O(s) decay
  have hbdd : ∀ h ∈ Ioo ρ 1, ∀ i : Fin 3,
      |y h i| ≤ ‖F ((0 : ℝ), (0 : ℝ))‖ + L * ε := by
    intro h hh i
    obtain ⟨hh0, hh1, hspos, hsle⟩ := hfacts h hh
    have habs : |Real.sqrt (1 - h ^ 2)| ≤ η :=
      le_trans (le_trans (le_of_eq (abs_of_pos hspos)) hsle) hεη
    have hinc := hincr (Real.sqrt (1 - h ^ 2)) habs
    have a1 : |F ((0 : ℝ), (0 : ℝ)) i| ≤ ‖F ((0 : ℝ), (0 : ℝ))‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (F ((0 : ℝ), (0 : ℝ))) i
    have a2 : |(F (Real.sqrt (1 - h ^ 2), 0) - F ((0 : ℝ), (0 : ℝ))) i|
        ≤ ‖F (Real.sqrt (1 - h ^ 2), 0) - F ((0 : ℝ), (0 : ℝ))‖ := by
      simpa [Real.norm_eq_abs] using
        norm_le_pi_norm (F (Real.sqrt (1 - h ^ 2), 0) - F ((0 : ℝ), (0 : ℝ))) i
    have a3 : |(F (Real.sqrt (1 - h ^ 2), 0) - F ((0 : ℝ), (0 : ℝ))) i| ≤ L * ε := by
      refine a2.trans (hinc.trans ?_)
      rw [abs_of_pos hspos]
      exact mul_le_mul_of_nonneg_left hsle hL0
    have hsplit : F (Real.sqrt (1 - h ^ 2), 0) i
        = F ((0 : ℝ), (0 : ℝ)) i + (F (Real.sqrt (1 - h ^ 2), 0) - F ((0 : ℝ), (0 : ℝ))) i := by
      simp [Pi.sub_apply]
    rw [hval h hh i, hsplit]
    calc |F ((0 : ℝ), (0 : ℝ)) i + (F (Real.sqrt (1 - h ^ 2), 0) - F ((0 : ℝ), (0 : ℝ))) i|
        ≤ |F ((0 : ℝ), (0 : ℝ)) i| + |(F (Real.sqrt (1 - h ^ 2), 0) - F ((0 : ℝ), (0 : ℝ))) i| :=
          abs_add _ _
      _ ≤ ‖F ((0 : ℝ), (0 : ℝ))‖ + L * ε := by linarith
  have hdecay : ∀ h ∈ Ioo ρ 1, |y h 2| ≤ L * Real.sqrt (1 - h ^ 2) := by
    intro h hh
    obtain ⟨hh0, hh1, hspos, hsle⟩ := hfacts h hh
    have habs : |Real.sqrt (1 - h ^ 2)| ≤ η :=
      le_trans (le_trans (le_of_eq (abs_of_pos hspos)) hsle) hεη
    have hinc := hincr (Real.sqrt (1 - h ^ 2)) habs
    have a2 : |(F (Real.sqrt (1 - h ^ 2), 0) - F ((0 : ℝ), (0 : ℝ))) 2|
        ≤ ‖F (Real.sqrt (1 - h ^ 2), 0) - F ((0 : ℝ), (0 : ℝ))‖ := by
      simpa [Real.norm_eq_abs] using
        norm_le_pi_norm (F (Real.sqrt (1 - h ^ 2), 0) - F ((0 : ℝ), (0 : ℝ))) 2
    have hsub : (F (Real.sqrt (1 - h ^ 2), 0) - F ((0 : ℝ), (0 : ℝ))) 2
        = F (Real.sqrt (1 - h ^ 2), 0) 2 := by
      rw [Pi.sub_apply, hF2, sub_zero]
    rw [hval h hh 2]
    have := a2.trans hinc
    rw [hsub, abs_of_pos hspos] at this
    exact this
  -- the WEIGHTED derivative bound
  have hwderiv : ∀ h ∈ Ioo ρ 1, ∀ i : Fin 3,
      Real.sqrt (1 - h ^ 2) * |deriv (fun t => y t i) h| ≤ L := by
    intro h hh i
    obtain ⟨hh0, hh1, hspos, hsle⟩ := hfacts h hh
    have habs : |Real.sqrt (1 - h ^ 2)| ≤ η :=
      le_trans (le_trans (le_of_eq (abs_of_pos hspos)) hsle) hεη
    -- derivative agreement on the OPEN set `Ioo ρ 1`
    have hEq : (fun t => y t i) =ᶠ[nhds h] (fun t => F (KWFamilyI091.sq t, 0) i) := by
      filter_upwards [isOpen_Ioo.mem_nhds hh] with t ht
      exact hval t ht i
    -- chain rule through the distance coordinate
    have hds : HasDerivAt KWFamilyI091.sq (-h / KWFamilyI091.sq h) h :=
      KWFamilyI091.hasDerivAt_sq hh0 hh1
    have hsqh : KWFamilyI091.sq h = Real.sqrt (1 - h ^ 2) := rfl
    have hdG : HasDerivAt (fun u : ℝ => F (u, 0) i)
        (deriv (fun u : ℝ => F (u, 0) i) (KWFamilyI091.sq h)) (KWFamilyI091.sq h) := by
      have := hasDerivAt_pi.1 (hdiff (KWFamilyI091.sq h) (by rw [hsqh]; exact habs)).hasDerivAt i
      exact this.differentiableAt.hasDerivAt
    have hcomp : HasDerivAt (fun t : ℝ => F (KWFamilyI091.sq t, 0) i)
        (deriv (fun u : ℝ => F (u, 0) i) (KWFamilyI091.sq h) * (-h / KWFamilyI091.sq h)) h :=
      hdG.comp h hds
    have hdy : deriv (fun t => y t i) h
        = deriv (fun u : ℝ => F (u, 0) i) (KWFamilyI091.sq h) * (-h / KWFamilyI091.sq h) := by
      rw [hEq.deriv_eq, hcomp.deriv]
    have hbound := hderiv (KWFamilyI091.sq h) (by rw [hsqh]; exact habs) i
    have hspos' : 0 < KWFamilyI091.sq h := by rw [hsqh]; exact hspos
    have habsq : |(-h / KWFamilyI091.sq h)| = h / KWFamilyI091.sq h := by
      rw [abs_div, abs_neg, abs_of_pos hh0, abs_of_pos hspos']
    rw [← hsqh, hdy, abs_mul, habsq]
    have hcollapse : KWFamilyI091.sq h
          * (|deriv (fun u : ℝ => F (u, 0) i) (KWFamilyI091.sq h)| * (h / KWFamilyI091.sq h))
        = |deriv (fun u : ℝ => F (u, 0) i) (KWFamilyI091.sq h)| * h := by
      field_simp
    rw [hcollapse]
    nlinarith [abs_nonneg (deriv (fun u : ℝ => F (u, 0) i) (KWFamilyI091.sq h)), hbound, hh0, hh1]
  -- assemble the single constant
  refine ⟨max L (‖F ((0 : ℝ), (0 : ℝ))‖ + L * ε), ρ,
    le_trans hL0 (le_max_left _ _), hρ0, hρ1, ?_, ?_⟩
  · intro h hh
    obtain ⟨hh0, hh1, hspos, hsle⟩ := hfacts h hh
    refine ⟨le_trans (hbdd h hh 0) (le_max_right _ _),
      le_trans (hbdd h hh 1) (le_max_right _ _), ?_, ?_⟩
    · refine le_trans (hdecay h hh) ?_
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (le_of_lt hspos)
    · intro i
      exact le_trans (hwderiv h hh i) (le_max_left _ _)
  · refine squeeze_zero_norm' (a := fun h : ℝ => L * Real.sqrt (1 - h ^ 2)) ?_ ?_
    · filter_upwards [Ioo_mem_nhdsLT hρ1] with h hh
      simpa [Real.norm_eq_abs] using hdecay h hh
    · have hc : Continuous (fun h : ℝ => L * Real.sqrt (1 - h ^ 2)) :=
        continuous_const.mul
          (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2)))
      have h0 := hc.tendsto (1 : ℝ)
      have hv : L * Real.sqrt (1 - (1 : ℝ) ^ 2) = 0 := by simp
      rw [hv] at h0
      exact h0.mono_left nhdsWithin_le_nhds

end KWLaneB092
