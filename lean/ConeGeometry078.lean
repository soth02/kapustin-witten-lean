/-
Packet 078 lane B: geometry of the FROZEN hemisphere chart.

Two facts about the frozen `KWHemisphere078` definitions and nothing else:
the cone map is injective on the cone box `C078`, and the chart `chart078`
covers every upper-hemisphere direction off the negative-`x` half meridian.
No measure, no Jacobian, no density is assumed or produced here.
-/
import MeasureInterface078
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

set_option autoImplicit false

noncomputable section

namespace KWLaneB078

open Set

/-! ## 0. The radius coordinate is the norm -/

/-- On the cone box the norm of `cone078 q` is exactly the radius coordinate `q 0`,
because the rotated unit vector `nrot076 (q 1) (q 2)` has norm one. -/
theorem norm_cone078 {q : KWPhysPolar.E3} (hq : q ∈ KWHemisphere078.C078) :
    ‖KWHemisphere078.cone078 q‖ = q 0 := by
  obtain ⟨h0, _, h2, h3, _, _⟩ := (KWHemisphere078.mem_C078_iff q).mp hq
  show ‖(q 0) • KWRot076.nrot076 (q 1) (q 2)‖ = q 0
  rw [norm_smul, Real.norm_eq_abs, KWRot076.nrot076_norm_eq_one h2 h3, mul_one,
    abs_of_pos h0]

/-! ## 1. Injectivity of the cone map on the cone box -/

theorem injOn_cone078 : Set.InjOn KWHemisphere078.cone078 KWHemisphere078.C078 := by
  intro a ha b hb hab
  obtain ⟨ha0, _, ha2, ha3, ha4, ha5⟩ := (KWHemisphere078.mem_C078_iff a).mp ha
  obtain ⟨hb0, _, _, _, hb4, hb5⟩ := (KWHemisphere078.mem_C078_iff b).mp hb
  -- the norm recovers the radius coordinate
  have hr : a 0 = b 0 := by
    have hn : ‖KWHemisphere078.cone078 a‖ = ‖KWHemisphere078.cone078 b‖ := by rw [hab]
    rwa [norm_cone078 ha, norm_cone078 hb] at hn
  -- the third coordinate then recovers the height
  have hh : a 1 = b 1 := by
    have h2 : KWHemisphere078.cone078 a 2 = KWHemisphere078.cone078 b 2 := by rw [hab]
    rw [KWHemisphere078.cone078_two, KWHemisphere078.cone078_two, hr] at h2
    exact mul_left_cancel₀ (ne_of_gt hb0) h2
  have hs : 0 < KWDeriv075.s075 (a 1) := KWDeriv075.s075_pos ha2 ha3
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = a 0 * KWDeriv075.s075 (a 1) := ⟨_, rfl⟩
  have hrpos : 0 < r := by rw [hrdef]; exact mul_pos ha0 hs
  have hx : r * Real.cos (a 2) = r * Real.cos (b 2) := by
    have h0 : KWHemisphere078.cone078 a 0 = KWHemisphere078.cone078 b 0 := by rw [hab]
    rw [KWHemisphere078.cone078_zero, KWHemisphere078.cone078_zero, ← hr, ← hh] at h0
    rw [hrdef]; linear_combination h0
  have hy : r * Real.sin (a 2) = r * Real.sin (b 2) := by
    have h1 : KWHemisphere078.cone078 a 1 = KWHemisphere078.cone078 b 1 := by rw [hab]
    rw [KWHemisphere078.cone078_one, KWHemisphere078.cone078_one, ← hr, ← hh] at h1
    rw [hrdef]; linear_combination h1
  -- the longitude: cos and sin agree, so cos (a 2 - b 2) = 1 on (-2π, 2π)
  have hcos : Real.cos (a 2) = Real.cos (b 2) := by
    have := mul_left_cancel₀ (ne_of_gt hrpos) hx
    exact this
  have hsin : Real.sin (a 2) = Real.sin (b 2) := by
    have := mul_left_cancel₀ (ne_of_gt hrpos) hy
    exact this
  have hpy : Real.sin (b 2) ^ 2 + Real.cos (b 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (b 2)
  have hone : Real.cos (a 2 - b 2) = 1 := by
    rw [Real.cos_sub, hcos, hsin]
    nlinarith [hpy]
  have hlt1 : -(2 * Real.pi) < a 2 - b 2 := by linarith
  have hlt2 : a 2 - b 2 < 2 * Real.pi := by linarith
  have hang : a 2 = b 2 := by
    have hz := (Real.cos_eq_one_iff_of_lt_of_lt hlt1 hlt2).mp hone
    linarith
  funext i
  fin_cases i
  · exact hr
  · exact hh
  · exact hang

/-! ## 2. The chart covers the punctured upper hemisphere -/

theorem chart_covers078 {w : Metric.sphere (0 : KWPhysPolar.E3) 1}
    (hw : w ∈ KWPhysPolar.Splus)
    (hne : 0 < (w : KWPhysPolar.E3) 0 ∨ (w : KWPhysPolar.E3) 1 ≠ 0) :
    ∃ p ∈ KWHemisphere078.D078, KWHemisphere078.chart078 p = (w : KWPhysPolar.E3) := by
  have hh0 : 0 < (w : KWPhysPolar.E3) 2 := hw
  have hnorm : ‖(w : KWPhysPolar.E3)‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
  have hsum : ((w : KWPhysPolar.E3) 0) ^ 2 + ((w : KWPhysPolar.E3) 1) ^ 2
      + ((w : KWPhysPolar.E3) 2) ^ 2 = 1 := by
    have h1 : Real.sqrt (∑ i : Fin 3, ‖(w : KWPhysPolar.E3) i‖ ^ 2) = 1 := by
      rw [← EuclideanSpace.norm_eq]; exact hnorm
    have hnn : (0 : ℝ) ≤ ∑ i : Fin 3, ‖(w : KWPhysPolar.E3) i‖ ^ 2 :=
      Finset.sum_nonneg (fun i _ => sq_nonneg _)
    have h2 := Real.sq_sqrt hnn
    rw [h1] at h2
    have h3 : ∑ i : Fin 3, ‖(w : KWPhysPolar.E3) i‖ ^ 2 = 1 := by rw [← h2]; norm_num
    rw [Fin.sum_univ_three] at h3
    simpa [Real.norm_eq_abs, sq_abs] using h3
  have hxy : 0 < ((w : KWPhysPolar.E3) 0) ^ 2 + ((w : KWPhysPolar.E3) 1) ^ 2 := by
    rcases hne with hc | hc
    · nlinarith [sq_nonneg ((w : KWPhysPolar.E3) 1)]
    · have hc2 : 0 < ((w : KWPhysPolar.E3) 1) ^ 2 := by positivity
      nlinarith [sq_nonneg ((w : KWPhysPolar.E3) 0)]
  have hh1 : (w : KWPhysPolar.E3) 2 < 1 := by nlinarith [hsum, hxy, hh0]
  have hrpos : 0 < KWDeriv075.s075 ((w : KWPhysPolar.E3) 2) := KWDeriv075.s075_pos hh0 hh1
  have hr2 : (KWDeriv075.s075 ((w : KWPhysPolar.E3) 2)) ^ 2 = 1 - ((w : KWPhysPolar.E3) 2) ^ 2 :=
    KWDeriv075.s075_sq hh1 hh0
  -- the planar point as a complex number, and its argument
  obtain ⟨z, hzre, hzim⟩ :
      ∃ z : ℂ, z.re = (w : KWPhysPolar.E3) 0 ∧ z.im = (w : KWPhysPolar.E3) 1 :=
    ⟨⟨(w : KWPhysPolar.E3) 0, (w : KWPhysPolar.E3) 1⟩, rfl, rfl⟩
  have hcw : ‖z‖ * Real.cos (Complex.arg z) = (w : KWPhysPolar.E3) 0 := by
    rw [Complex.norm_mul_cos_arg, hzre]
  have hsw : ‖z‖ * Real.sin (Complex.arg z) = (w : KWPhysPolar.E3) 1 := by
    rw [Complex.norm_mul_sin_arg, hzim]
  have hpy : Real.sin (Complex.arg z) ^ 2 + Real.cos (Complex.arg z) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq _
  have hN2 : ‖z‖ ^ 2 = ((w : KWPhysPolar.E3) 0) ^ 2 + ((w : KWPhysPolar.E3) 1) ^ 2 := by
    have hexp : ((w : KWPhysPolar.E3) 0) ^ 2 + ((w : KWPhysPolar.E3) 1) ^ 2
        = ‖z‖ ^ 2 * (Real.cos (Complex.arg z) ^ 2 + Real.sin (Complex.arg z) ^ 2) := by
      rw [← hcw, ← hsw]; ring
    rw [hexp, show Real.cos (Complex.arg z) ^ 2 + Real.sin (Complex.arg z) ^ 2 = 1 by
      linarith [hpy]]
    ring
  have hNeq : ‖z‖ = KWDeriv075.s075 ((w : KWPhysPolar.E3) 2) := by
    have hfac : (‖z‖ - KWDeriv075.s075 ((w : KWPhysPolar.E3) 2))
        * (‖z‖ + KWDeriv075.s075 ((w : KWPhysPolar.E3) 2)) = 0 := by
      linear_combination hN2 - hr2 + hsum
    rcases mul_eq_zero.mp hfac with hfac0 | hfac0
    · linarith
    · exfalso; linarith [norm_nonneg z]
  have hlow : -Real.pi < Complex.arg z := Complex.neg_pi_lt_arg z
  have hhigh : Complex.arg z < Real.pi := by
    refine Complex.arg_lt_pi_iff.mpr ?_
    rcases hne with hc | hc
    · exact Or.inl (by rw [hzre]; linarith)
    · exact Or.inr (by rw [hzim]; exact hc)
  refine ⟨((w : KWPhysPolar.E3) 2, Complex.arg z), ?_, ?_⟩
  · show ((w : KWPhysPolar.E3) 2, Complex.arg z)
      ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi
    exact ⟨⟨hh0, hh1⟩, hlow, hhigh⟩
  · funext i
    fin_cases i
    · show KWRot076.nrot076 ((w : KWPhysPolar.E3) 2) (Complex.arg z) 0 = (w : KWPhysPolar.E3) 0
      rw [KWRot076.nrot076_zero, ← hNeq]
      linear_combination hcw
    · show KWRot076.nrot076 ((w : KWPhysPolar.E3) 2) (Complex.arg z) 1 = (w : KWPhysPolar.E3) 1
      rw [KWRot076.nrot076_one, ← hNeq]
      linear_combination hsw
    · show KWRot076.nrot076 ((w : KWPhysPolar.E3) 2) (Complex.arg z) 2 = (w : KWPhysPolar.E3) 2
      exact KWRot076.nrot076_two _ _

/-- The frozen meridian half width is literally the square root bridging value. -/
theorem s075_eq_sqrt (h : ℝ) : KWDeriv075.s075 h = Real.sqrt (1 - h ^ 2) := rfl

end KWLaneB078
