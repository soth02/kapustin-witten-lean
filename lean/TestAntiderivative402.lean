import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false

open MeasureTheory
open scoped ContDiff

namespace Input2WeakODE402

/-- Interval choice: a nonempty compact subset of `Ioo a c` lies in some `Ioo p q`
with `Icc p q ⊆ Ioo a c`. -/
theorem exists_Ioo_between_of_isCompact {a c : ℝ} {K : Set ℝ} (hK : IsCompact K)
    (hne : K.Nonempty) (hKs : K ⊆ Set.Ioo a c) :
    ∃ p q : ℝ, K ⊆ Set.Ioo p q ∧ Set.Icc p q ⊆ Set.Ioo a c := by
  obtain ⟨m, hmK, hm⟩ := hK.exists_isMinOn hne continuousOn_id
  obtain ⟨M, hMK, hM⟩ := hK.exists_isMaxOn hne continuousOn_id
  have hm' := hKs hmK
  have hM' := hKs hMK
  refine ⟨(a + m) / 2, (M + c) / 2, ?_, ?_⟩
  · intro x hx
    have h1 : m ≤ x := isMinOn_iff.mp hm x hx
    have h2 : x ≤ M := isMaxOn_iff.mp hM x hx
    constructor <;> linarith [hm'.1, hM'.2]
  · intro x hx
    constructor <;> linarith [hx.1, hx.2, hm'.1, hM'.2]

/-- The primitive from `p` of a continuous function vanishing off `Ioo p q` whose total
integral is zero vanishes off `Ioo p q`. -/
theorem primitive_eq_zero_of_not_mem {f : ℝ → ℝ} {p q : ℝ}
    (hf0 : ∀ x, x ∉ Set.Ioo p q → f x = 0) (hint : ∫ x, f x = 0) (u : ℝ)
    (hu : u ∉ Set.Ioo p q) : ∫ x in p..u, f x = 0 := by
  rcases le_or_lt u p with hup | hpu
  · have hEq : Set.EqOn f (fun _ => (0 : ℝ)) (Set.uIcc p u) := by
      intro x hx
      rw [Set.uIcc_of_ge hup] at hx
      exact hf0 x (fun h => by linarith [h.1, hx.2])
    rw [intervalIntegral.integral_congr hEq, intervalIntegral.integral_zero]
  · have hqu : q ≤ u := by
      by_contra h
      exact hu ⟨hpu, lt_of_not_le h⟩
    have hsupp : Function.support f ⊆ Set.Ioc p u := by
      intro x hx
      by_contra hxn
      apply hx
      apply hf0 x
      intro hxi
      exact hxn ⟨hxi.1, le_trans hxi.2.le hqu⟩
    rw [intervalIntegral.integral_eq_integral_of_support_subset hsupp, hint]

theorem exists_test_antiderivative {a c : ℝ} (χ ψ : ℝ → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ Set.Ioo a c)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ Set.Ioo a c)
    (hψ1 : ∫ b, ψ b = 1) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Set.Ioo a c ∧
      ∀ b : ℝ, deriv φ b = χ b - (∫ s, χ s) * ψ b := by
  -- the support of `ψ` is nonempty, since `∫ ψ = 1`
  have hne : (tsupport ψ).Nonempty := by
    by_contra hemp
    have hz : ψ = fun _ => (0 : ℝ) := by
      funext x
      exact image_eq_zero_of_nmem_tsupport (fun hx => hemp ⟨x, hx⟩)
    rw [hz, integral_zero] at hψ1
    exact zero_ne_one hψ1
  obtain ⟨p, q, hKpq, hpqac⟩ := exists_Ioo_between_of_isCompact (IsCompact.union hχc hψc)
    (hne.mono Set.subset_union_right) (Set.union_subset hχs hψs)
  set I : ℝ := ∫ s, χ s with hI
  set f : ℝ → ℝ := fun x => χ x - I * ψ x with hfdef
  have hfsmooth : ContDiff ℝ ∞ f := hχ.sub (contDiff_const.mul hψ)
  have hfcont : Continuous f := hfsmooth.continuous
  have hf0 : ∀ x, x ∉ Set.Ioo p q → f x = 0 := by
    intro x hx
    have h1 : χ x = 0 := image_eq_zero_of_nmem_tsupport
      (fun h => hx (hKpq (Set.mem_union_left _ h)))
    have h2 : ψ x = 0 := image_eq_zero_of_nmem_tsupport
      (fun h => hx (hKpq (Set.mem_union_right _ h)))
    simp [hfdef, h1, h2]
  have hχint : Integrable χ := hχ.continuous.integrable_of_hasCompactSupport hχc
  have hψint : Integrable ψ := hψ.continuous.integrable_of_hasCompactSupport hψc
  have hfint : ∫ x, f x = 0 := by
    simp only [hfdef]
    rw [integral_sub hχint (hψint.const_mul I), integral_const_mul, hψ1, ← hI]
    ring
  refine ⟨fun u => ∫ x in p..u, f x, ?_, ?_, ?_, ?_⟩
  · have hderiv : deriv (fun u => ∫ x in p..u, f x) = f :=
      funext fun b => Continuous.deriv_integral f hfcont p b
    refine contDiff_infty_iff_deriv.2 ⟨fun b => ?_, ?_⟩
    · exact (hfcont.integral_hasStrictDerivAt p b).hasDerivAt.differentiableAt
    · rw [hderiv]
      exact hfsmooth
  · refine HasCompactSupport.intro (K := Set.Icc p q) isCompact_Icc fun u hu => ?_
    exact primitive_eq_zero_of_not_mem hf0 hfint u (fun h => hu (Set.Ioo_subset_Icc_self h))
  · refine subset_trans (closure_minimal ?_ isClosed_Icc) hpqac
    exact Function.support_subset_iff'.2 fun u hu =>
      primitive_eq_zero_of_not_mem hf0 hfint u (fun h => hu (Set.Ioo_subset_Icc_self h))
  · intro b
    exact Continuous.deriv_integral f hfcont p b

end Input2WeakODE402
