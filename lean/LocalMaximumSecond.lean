import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Second derivative signs at a local extremum from local actual first
 derivatives and a derivative of that first-derivative function at the point.
No continuity of a second derivative or joint C2 hypothesis is used. -/
noncomputable section
open Set Filter
open scoped Topology
namespace KWLocalMaximumSecond

/-- A local maximum has nonpositive second derivative under explicit local jet hypotheses. -/
theorem second_nonpositive (f g : ℝ → ℝ) (a d : ℝ)
    (hmax : IsLocalMax f a)
    (hlocal : ∀ᶠ t in 𝓝 a, HasDerivAt f (g t) t)
    (hg : HasDerivAt g d a) : d ≤ 0 := by
  have hga : g a = 0 := hmax.hasDerivAt_eq_zero hlocal.self_of_nhds
  by_contra hn
  have hd : 0 < d := lt_of_not_ge hn
  have hs : ∀ᶠ t in 𝓝[≠] a, 0 < slope g a t :=
    (hasDerivAt_iff_tendsto_slope.mp hg).eventually (isOpen_Ioi.mem_nhds hd)
  have hs' : ∀ᶠ t in 𝓝 a, t ≠ a → 0 < slope g a t := by
    simpa only [mem_compl_iff, mem_singleton_iff] using eventually_nhdsWithin_iff.mp hs
  have hall : ∀ᶠ t in 𝓝 a,
      HasDerivAt f (g t) t ∧ f t ≤ f a ∧ (t ≠ a → 0 < slope g a t) :=
    hlocal.and (hmax.and hs')
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hall
  let b := a+ε/2
  have hab : a < b := by dsimp [b]; linarith
  have hdist : ∀ t ∈ Icc a b, dist t a < ε := by
    intro t ht
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    dsimp [b] at ht
    linarith [ht.2]
  have hfc : ContinuousOn f (Icc a b) := by
    intro t ht
    exact (hball (hdist t ht)).1.continuousAt.continuousWithinAt
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope f g hab hfc
    (fun t ht => (hball (hdist t ⟨le_of_lt ht.1, le_of_lt ht.2⟩)).1)
  have hcp := (hball (hdist c ⟨le_of_lt hc.1, le_of_lt hc.2⟩)).2.2 (ne_of_gt hc.1)
  rw [slope_def_field, hga, sub_zero] at hcp
  have hgc : 0 < g c := (div_pos_iff_of_pos_right (sub_pos.mpr hc.1)).mp hcp
  have hfb : f b ≤ f a := (hball (hdist b ⟨le_of_lt hab, le_rfl⟩)).2.1
  have hfpos : 0 < (f b-f a)/(b-a) := he ▸ hgc
  have hnum : 0 < f b-f a := (div_pos_iff_of_pos_right (sub_pos.mpr hab)).mp hfpos
  linarith

/-- An actual iterated derivative is nonpositive at a local maximum. -/
theorem deriv_deriv_nonpositive (f : ℝ → ℝ) (a : ℝ)
    (hmax : IsLocalMax f a)
    (hlocal : ∀ᶠ t in 𝓝 a, DifferentiableAt ℝ f t)
    (hsecond : DifferentiableAt ℝ (deriv f) a) : deriv (deriv f) a ≤ 0 :=
  second_nonpositive f (deriv f) a _ hmax
    (hlocal.mono (fun _ ht => ht.hasDerivAt)) hsecond.hasDerivAt

#print axioms second_nonpositive
#print axioms deriv_deriv_nonpositive
end KWLocalMaximumSecond
