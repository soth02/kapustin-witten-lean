import OrdinaryValueDecay

/-! Parameter choices for the second ordinary-collar barrier. The preliminary
power may depend on S2; the desired power is independently any number in (1,2).
No Schauder, gradient or second-jet estimate is used. -/
set_option autoImplicit false
noncomputable section
namespace KWScalarCollarParameters
open Filter
open scoped Topology

theorem response_margin (beta : ℝ) (hb1 : 1 < beta) (hb2 : beta < 2) :
    ∃ eta : ℝ, 0 < eta ∧ beta*(beta-1) < 2*Real.exp (-2*eta) := by
  have hfirst : beta*(beta-1) < 2 := by nlinarith
  let eta : ℝ := (2-beta*(beta-1))/8
  refine ⟨eta, by dsimp [eta]; linarith, ?_⟩
  have hexp := Real.add_one_le_exp (-2*eta)
  dsimp [eta] at hexp ⊢
  nlinarith

theorem small_ratio (b C rho eta : ℝ) (hb : 0 < b) (hrho : 0 < rho)
    (heta : 0 < eta) :
    ∃ r : ℝ, 0 < r ∧ r ≤ rho ∧ ∀ x : ℝ, 0 < x → x < r → C*x^b ≤ eta := by
  have hcont : ContinuousAt (fun x : ℝ => C*x^b) 0 :=
    continuousAt_const.mul (Real.continuousAt_rpow_const 0 b (Or.inr hb.le))
  have hzero : C*(0:ℝ)^b = 0 := by rw [Real.zero_rpow (ne_of_gt hb), mul_zero]
  have he : ∀ᶠ x : ℝ in 𝓝 0, C*x^b < eta := by
    have he0 : ∀ᶠ u : ℝ in 𝓝 (C*(0:ℝ)^b), u < eta := by
      rw [hzero]
      exact eventually_lt_nhds heta
    exact hcont.tendsto.eventually he0
  obtain ⟨delta,hdelta,hnear⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨min rho delta, lt_min hrho hdelta, min_le_left _ _, ?_⟩
  intro x hx hxr
  have hxd : dist x 0 < delta := by
    simpa [Real.dist_eq, abs_of_pos hx] using (hxr.trans_le (min_le_right rho delta))
  exact (hnear hxd).le

theorem width_budget (beta m rho : ℝ) (hb1 : 1 < beta)
    (hgap : beta*(beta-1) < m) (hrho : 0 < rho) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ c ≤ rho ∧
      beta*(beta-1)+beta*(beta+2)*c^2 ≤ m := by
  let b : ℝ := beta*(beta+2)
  have hb : 0 < b := by dsimp [b]; positivity
  let c : ℝ := min 1 (min rho ((m-beta*(beta-1))/b))
  have hc : 0 < c := lt_min zero_lt_one
    (lt_min hrho (div_pos (sub_pos.mpr hgap) hb))
  have hc1 : c ≤ 1 := min_le_left _ _
  have hcr : c ≤ rho := (min_le_right _ _).trans (min_le_left _ _)
  have hcb : c ≤ (m-beta*(beta-1))/b :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hs : c^2 ≤ c := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hs hb.le
  have hbudget := (le_div_iff₀ hb).mp hcb
  refine ⟨c,hc,hc1,hcr,?_⟩
  dsimp [b] at hmul hbudget
  nlinarith

end KWScalarCollarParameters
