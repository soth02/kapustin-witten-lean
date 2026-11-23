import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Complex.Basic

set_option autoImplicit false
open Filter Set
open scoped Topology
namespace Input3SliceDerivative

/-- Recover a tangential derivative on a limiting slice from joint continuity
of its proposed derivative and local pointwise convergence of the functions. -/
theorem at_slice {F D : ℝ → ℝ → ℂ} {s x : ℝ}
    (hF : ∀ᶠ t in 𝓝 x, ContinuousAt (fun z : ℝ × ℝ => F z.1 z.2) (s, t))
    (hD : ContinuousAt (fun z : ℝ × ℝ => D z.1 z.2) (s, x))
    (hder : ∀ᶠ z : ℝ × ℝ in (𝓝[>] s) ×ˢ 𝓝 x, HasDerivAt (F z.1) (D z.1 z.2) z.2) :
    HasDerivAt (F s) (D s x) x := by
  apply hasDerivAt_of_tendstoUniformlyOnFilter (l := 𝓝[>] s) (f := F) (f' := D) _ hder
  · filter_upwards [hF] with t ht
    exact ht.tendsto.comp ((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds)
  · rw [Metric.tendstoUniformlyOnFilter_iff]
    have hl : Tendsto (fun z : ℝ × ℝ => (s, z.2)) ((𝓝[>] s) ×ˢ 𝓝 x) (𝓝 (s, x)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_snd
    have hr : Tendsto (id : ℝ × ℝ → ℝ × ℝ) ((𝓝[>] s) ×ˢ 𝓝 x) (𝓝 (s, x)) := by
      rw [nhds_prod_eq]
      exact tendsto_id.mono_left (Filter.prod_mono nhdsWithin_le_nhds le_rfl)
    have hd := (hD.tendsto.comp hl).dist (hD.tendsto.comp hr)
    rw [dist_self] at hd
    intro ε hε
    exact hd.eventually_lt_const hε

end Input3SliceDerivative
