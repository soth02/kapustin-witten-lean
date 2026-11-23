import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# MW P-zeta: the shell-estimate cutoff classes are inhabited at C-infinity (job 1197)

Classes of 920 CONTRACT.md:29-31 (= 918:21-59, unchanged per 920 CONTRACT.md:192), with the single
regularity port item `⊤ ↦ ∞` (`∞ = ((⊤ : ℕ∞) : WithTop ℕ∞)`, Mathlib ContDiff/Defs.lean:88; the bare
`⊤ : WithTop ℕ∞` is `ω`, i.e. analytic). Mathlib only.
`literalTop_cutoff_not_exists1197` is the advisory finding: with the bare `⊤` no cutoff exists.
-/

open scoped ContDiff

namespace MWLitSmoothCutoffAdmissibility1197

def ZetaAdmSmooth1197 (ζ : ℝ → ℝ) : Prop := ContDiff ℝ ∞ ζ ∧ (∀ t, 0 ≤ ζ t ∧ ζ t ≤ 1) ∧
  (∀ t ≤ 1/64, ζ t = 1) ∧ (∀ t, 1/32 ≤ t → ζ t = 0)
def ThetaSmooth1197 : Set (ℝ → ℝ) := {θ | ContDiff ℝ ∞ θ ∧ (∀ t, 0 ≤ θ t ∧ θ t ≤ 1) ∧ (∀ t ≤ 1, θ t = 0) ∧
  (∀ t, 2 ≤ t → θ t = 1)}
noncomputable def zeta1197 (t : ℝ) : ℝ := 1 - Real.smoothTransition (64 * t - 1)
noncomputable def theta1197 (t : ℝ) : ℝ := Real.smoothTransition (t - 1)

theorem zeta1197_admissible : ZetaAdmSmooth1197 zeta1197 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show ContDiff ℝ ∞ (fun t : ℝ => 1 - Real.smoothTransition (64 * t - 1))
    exact contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const))
  · intro t
    have h0 := Real.smoothTransition.nonneg (64 * t - 1)
    have h1 := Real.smoothTransition.le_one (64 * t - 1)
    simp only [zeta1197]
    constructor <;> linarith
  · intro t ht
    simp only [zeta1197]
    rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
    norm_num
  · intro t ht
    simp only [zeta1197]
    rw [Real.smoothTransition.one_of_one_le (by linarith)]
    norm_num

theorem theta1197_mem : theta1197 ∈ ThetaSmooth1197 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show ContDiff ℝ ∞ (fun t : ℝ => Real.smoothTransition (t - 1))
    exact Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  · intro t
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · intro t ht
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  · intro t ht
    exact Real.smoothTransition.one_of_one_le (by linarith)

theorem zetaAdmSmooth_exists1197 : ∃ ζ : ℝ → ℝ, ZetaAdmSmooth1197 ζ := ⟨zeta1197, zeta1197_admissible⟩
theorem thetaSmooth_nonempty1197 : ThetaSmooth1197.Nonempty := ⟨theta1197, theta1197_mem⟩

/-- Advisory: the literal 920 spelling `ContDiff ℝ ⊤` (`⊤ = ω`, analytic) admits no cutoff. -/
theorem literalTop_cutoff_not_exists1197 :
    ¬ ∃ ζ : ℝ → ℝ, ContDiff ℝ ⊤ ζ ∧ (∀ t ≤ 1/64, ζ t = 1) ∧ (∀ t, 1/32 ≤ t → ζ t = 0) := by
  rintro ⟨ζ, hζ, h1, h0⟩
  have hA : AnalyticOnNhd ℝ ζ Set.univ := hζ.analyticOnNhd
  have hC : AnalyticOnNhd ℝ (fun _ : ℝ => (1:ℝ)) Set.univ := analyticOnNhd_const
  have hev : ζ =ᶠ[nhds (0:ℝ)] fun _ => (1:ℝ) := by
    filter_upwards [Iic_mem_nhds (show (0:ℝ) < 1/64 by norm_num)] with t ht
    exact h1 t ht
  have hfun := hA.eq_of_eventuallyEq hC hev
  have h := h0 (1/32) le_rfl
  rw [hfun] at h
  norm_num at h

end MWLitSmoothCutoffAdmissibility1197
