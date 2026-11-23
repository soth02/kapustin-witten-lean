import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Topology.Algebra.Support
-- added (plan: "added imports must resolve in the pinned environment"):
-- ContinuousOn.inner and ContinuousOn.clm_apply live here, not in InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Continuous

set_option autoImplicit false

open Filter MeasureTheory
open scoped InnerProductSpace

namespace Input2ShellSplit430

namespace ShellSplit1443Aux

/-- Step (1): a continuous real weight vanishing off `Ioo a' c'` with `0 < a'`, `c' < 1`,
times `⟪v, A v⟫`, is integrable on `ℝ`. No order between `a'` and `c'` is assumed
(for `c' ≤ a'` the support is empty). -/
theorem integrable_of_vanish_off {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (A : ℝ → F →L[ℝ] F) (v : ℝ → F)
    (hAc : ContinuousOn A (Set.Ioo 0 1)) (hv : ContinuousOn v (Set.Ioo 0 1))
    (g : ℝ → ℝ) (hg : Continuous g) (a' c' : ℝ) (ha : 0 < a') (hc : c' < 1)
    (hg0 : ∀ b, b ∉ Set.Ioo a' c' → g b = 0) :
    Integrable (fun t => ((g t : ℝ) : ℂ) * ⟪v t, A t (v t)⟫_ℂ) := by
  have hsupp : Function.support (fun t => ((g t : ℝ) : ℂ) * ⟪v t, A t (v t)⟫_ℂ)
      ⊆ Set.Icc a' c' := by
    intro t ht
    by_contra hnot
    apply ht
    have hno : t ∉ Set.Ioo a' c' := fun h' => hnot (Set.Ioo_subset_Icc_self h')
    simp only [hg0 t hno, Complex.ofReal_zero, zero_mul]
  have hts : tsupport (fun t => ((g t : ℝ) : ℂ) * ⟪v t, A t (v t)⟫_ℂ) ⊆ Set.Icc a' c' :=
    closure_minimal hsupp isClosed_Icc
  have hIcc : Set.Icc a' c' ⊆ Set.Ioo 0 1 := fun t ht =>
    ⟨ha.trans_le ht.1, ht.2.trans_lt hc⟩
  have h1 : ContinuousOn (fun t => ((g t : ℝ) : ℂ)) (Set.Ioo 0 1) :=
    (Complex.continuous_ofReal.comp hg).continuousOn
  have h2 : ContinuousOn (fun t => A t (v t)) (Set.Ioo 0 1) := hAc.clm_apply hv
  have h3 : ContinuousOn (fun t => ⟪v t, A t (v t)⟫_ℂ) (Set.Ioo 0 1) := hv.inner h2
  have hcont : Continuous (fun t => ((g t : ℝ) : ℂ) * ⟪v t, A t (v t)⟫_ℂ) :=
    (h1.mul h3).continuous_of_tsupport_subset isOpen_Ioo (hts.trans hIcc)
  have hcs : HasCompactSupport (fun t => ((g t : ℝ) : ℂ) * ⟪v t, A t (v t)⟫_ℂ) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp
  exact hcont.integrable_of_hasCompactSupport hcs

end ShellSplit1443Aux

theorem shell_split_tendsto {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (A : ℝ → F →L[ℝ] F) (v : ℝ → F) (χ e q : ℕ → ℝ → ℝ)
    (hAc : ContinuousOn A (Set.Ioo 0 1)) (hv : ContinuousOn v (Set.Ioo 0 1))
    (hec : ∀ n, Continuous (e n)) (hqc : ∀ n, Continuous (q n))
    (he0 : ∀ᶠ n in atTop, ∃ a' c' : ℝ, 0 < a' ∧ c' < 1 ∧
      ∀ b, b ∉ Set.Ioo a' c' → e n b = 0)
    (hq0 : ∀ᶠ n in atTop, ∃ a' c' : ℝ, 0 < a' ∧ c' < 1 ∧
      ∀ b, b ∉ Set.Ioo a' c' → q n b = 0)
    (hsplit : ∀ᶠ n in atTop, ∀ b, deriv (χ n) b = e n b + q n b)
    (hel : Tendsto (fun n => ∫ t, ((e n t : ℝ) : ℂ) * ⟪v t, A t (v t)⟫_ℂ) atTop (nhds 0))
    (hql : Tendsto (fun n => ∫ t, ((q n t : ℝ) : ℂ) * ⟪v t, A t (v t)⟫_ℂ) atTop (nhds 0)) :
    Tendsto (fun n => ∫ t, ((deriv (χ n) t : ℝ) : ℂ) * ⟪v t, A t (v t)⟫_ℂ)
      atTop (nhds 0) := by
  -- (1) integrability of each split term, from continuity and support in a closed subinterval
  have hint : ∀ g : ℝ → ℝ, Continuous g →
      (∃ a' c' : ℝ, 0 < a' ∧ c' < 1 ∧ ∀ b, b ∉ Set.Ioo a' c' → g b = 0) →
      Integrable (fun t => ((g t : ℝ) : ℂ) * ⟪v t, A t (v t)⟫_ℂ) := by
    rintro g hg ⟨a', c', ha, hc, hg0⟩
    exact ShellSplit1443Aux.integrable_of_vanish_off A v hAc hv g hg a' c' ha hc hg0
  -- (2) eventually, the shell integral is the sum of the two partial integrals
  have hev : (fun n => (∫ t, ((e n t : ℝ) : ℂ) * ⟪v t, A t (v t)⟫_ℂ)
        + ∫ t, ((q n t : ℝ) : ℂ) * ⟪v t, A t (v t)⟫_ℂ)
      =ᶠ[atTop] (fun n => ∫ t, ((deriv (χ n) t : ℝ) : ℂ) * ⟪v t, A t (v t)⟫_ℂ) := by
    filter_upwards [he0, hq0, hsplit] with n hen hqn hsn
    refine (integral_add (hint (e n) (hec n) hen) (hint (q n) (hqc n) hqn)).symm.trans ?_
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [hsn t, Complex.ofReal_add, add_mul]
  -- (3) the two partial limits add to zero
  have hlim := hel.add hql
  rw [add_zero] at hlim
  exact Filter.Tendsto.congr' hev hlim

end Input2ShellSplit430
