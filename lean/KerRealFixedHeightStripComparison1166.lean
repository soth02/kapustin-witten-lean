import KerRealFiniteBoxComparison1164
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.Order.Field
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Filter Set
open scoped ContDiff Topology
namespace KerRealFixedHeightStripComparison1166
open KerRealFiniteBoxMaximum1158 KerRealHarmonicSideBarrier1162

/-- A fixed positive frequency makes the horizontal denominator diverge. -/
theorem cosh_fixed_frequency_atTop1166 (k : ℝ) (hk : 0 < k) :
    Tendsto (fun R : ℝ => Real.cosh (k * R)) atTop atTop := by
  have hm : Tendsto (fun R : ℝ => k * R) atTop atTop :=
    tendsto_id.const_mul_atTop hk
  have he : Tendsto (fun R : ℝ => Real.exp (k * R) / 2) atTop atTop :=
    (Real.tendsto_exp_atTop.comp hm).atTop_div_const (by norm_num)
  apply tendsto_atTop_mono (fun R : ℝ => ?_) he
  rw [Real.cosh_eq]
  linarith [Real.exp_pos (-(k * R))]

/-- Only R varies; Y, M and the evaluation point are arbitrary fixed parameters. -/
theorem side_barrier_fixed_height_tendsto1166
    (Y M : ℝ) (z : Fin 3 → ℝ) (hY : 0 < Y) :
    Tendsto (fun R : ℝ => sideBarrier1162 R Y M z) atTop (𝓝 0) := by
  let k := Real.pi / (2 * Y)
  have hk : 0 < k := div_pos Real.pi_pos (by linarith)
  have hratio : Tendsto (fun R : ℝ =>
      (Real.cosh (k * z 0) + Real.cosh (k * z 1)) / Real.cosh (k * R))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (cosh_fixed_frequency_atTop1166 k hk)
  simpa only [sideBarrier1162, k, mul_zero, zero_mul] using
    (hratio.const_mul (Real.sqrt 2 * M)).mul_const
      (Real.cos (k * (z 2 - Y / 2)))

/-- The closed floor and ceiling are included in this horizontal exhaustion. -/
theorem eventually_box1166 (Y : ℝ) (z : Fin 3 → ℝ)
    (hz : 0 ≤ z 2 ∧ z 2 ≤ Y) :
    ∀ᶠ R : ℝ in atTop, 0 < R ∧ z ∈ box R Y := by
  filter_upwards [eventually_ge_atTop (max 1 (max |z 0| |z 1|))] with R hR
  have hpos : 1 ≤ R := (le_max_left _ _).trans hR
  have h0 : |z 0| ≤ R := (le_max_left _ _).trans ((le_max_right _ _).trans hR)
  have h1 : |z 1| ≤ R := (le_max_right _ _).trans ((le_max_right _ _).trans hR)
  exact ⟨by linarith, ⟨abs_le.mp h0, abs_le.mp h1, hz⟩⟩

theorem fixed_height_strip_comparison1166
    (Y a M : ℝ) (h : (Fin 3 → ℝ) → ℝ)
    (hY : 0 < Y) (ha : 0 ≤ a) (hM : 0 ≤ M)
    (hc : ContinuousOn h {z | 0 ≤ z 2 ∧ z 2 ≤ Y})
    (hs : ContDiffOn ℝ ((2 : ℕ) : WithTop ℕ∞) h {z | 0 < z 2 ∧ z 2 < Y})
    (hl : ∀ z : Fin 3 → ℝ, 0 < z 2 → z 2 < Y →
      0 ≤ ∑ j : Fin 3, deriv (deriv (fun t => h (Function.update z j t))) (z j))
    (hf : ∀ z : Fin 3 → ℝ, z 2 = 0 → h z = 0)
    (hb : ∀ z : Fin 3 → ℝ, 0 ≤ z 2 → z 2 ≤ Y → h z ≤ M)
    (ht : ∀ z : Fin 3 → ℝ, z 2 = Y → h z ≤ a * Y) :
    ∀ z : Fin 3 → ℝ, 0 ≤ z 2 → z 2 ≤ Y → h z ≤ a * z 2 := by
  intro z hz0 hzY
  have he : ∀ᶠ R : ℝ in atTop,
      h z ≤ a * z 2 + sideBarrier1162 R Y M z := by
    filter_upwards [eventually_box1166 Y z ⟨hz0, hzY⟩] with R hR
    exact KerRealFiniteBoxComparison1164.finite_box_barrier_comparison1164
      R Y a M hR.1 hY ha hM h
      (hc.mono (fun _ hw => hw.2.2))
      (hs.mono (fun _ hw => hw.2.2))
      (fun w hw => hl w hw.2.2.1 hw.2.2.2)
      (fun w _ hw => hf w hw)
      (fun w hw => hb w hw.2.2.1 hw.2.2.2)
      (fun w _ hw => ht w hw) z hR.2
  have hlim : Tendsto (fun R : ℝ => a * z 2 + sideBarrier1162 R Y M z)
      atTop (𝓝 (a * z 2)) := by
    simpa only [add_zero] using
      tendsto_const_nhds.add (side_barrier_fixed_height_tendsto1166 Y M z hY)
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim he

end KerRealFixedHeightStripComparison1166
