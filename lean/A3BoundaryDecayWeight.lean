import A3HeightWeightAbsorption
import BoundaryConclusions

noncomputable section
namespace KWA3BoundaryDecayWeight
open KWTargetEnergy Filter Set
open scoped Topology

/-- Positive exponent gives actual target-weight decay, with the one-sided
height filter used in the minimum boundary target. -/
theorem weight_tendsto_zero (nu : ℝ) (hnu : 0 < nu) :
    Tendsto (weight nu) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hr : Tendsto (fun y : ℝ => y/(1+y)) (𝓝[>] 0) (𝓝 0) := by
    have hy : Tendsto (fun y : ℝ => y) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using hy.div (tendsto_const_nhds.add hy) (by norm_num : (1:ℝ)+0 ≠ 0)
  have hp := (Real.continuousAt_rpow_const 0 nu (Or.inr hnu.le)).tendsto.comp hr
  simpa only [weight,Real.zero_rpow (ne_of_gt hnu)] using hp

/-- Smallness may be achieved by shrinking height for any fixed finite
coefficient, rather than choosing a new bending amplitude for each patch. -/
theorem weight_eventually_small (nu C delta : ℝ) (hnu : 0 < nu) (hd : 0 < delta) :
    ∀ᶠ y : ℝ in 𝓝[>] 0, C * weight nu y < delta := by
  have h := tendsto_const_nhds.mul (weight_tendsto_zero nu hnu) (a := C)
  simpa only [mul_zero] using h.eventually (eventually_lt_nhds (by simpa using hd))

/-- An explicit weighted norm bound gives uniform zero convergence. This is
a filter consumer; the pointwise bound itself is not inferred from energy. -/
theorem uniform_zero_of_weight_bound {ι E : Type*} [NormedAddCommGroup E]
    (K : Set ι) (f : ℝ → ι → E) (nu C : ℝ) (hnu : 0 < nu)
    (hb : ∀ᶠ y : ℝ in 𝓝[>] 0, ∀ q ∈ K, ‖f y q‖ ≤ C*weight nu y) :
    TendstoUniformlyOn f (fun _ => 0) (𝓝[>] 0) K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro epsilon he
  filter_upwards [hb,weight_eventually_small nu C epsilon hnu he] with y hy hs q hq
  simpa only [dist_zero_left] using (hy q hq).trans_lt hs

/-- Weight zero does not force a zero boundary limit. -/
theorem zero_exponent_stays_one (y : ℝ) : weight 0 y = 1 := by
  simp [weight]

end KWA3BoundaryDecayWeight
