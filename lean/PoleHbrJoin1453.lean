import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Mul

set_option autoImplicit false

open Set Filter MeasureTheory
open scoped Topology

namespace Input2PoleHbrJoin439

theorem pole_branch_exponent_integer (k : ℤ) :
    ∀ w ∈ ({0, 1, -1, 2, -2, 3, -3} : Finset ℝ), ∀ s : Bool,
      ∃ m : ℤ, (if s then (1 : ℝ) else -1) * (-(k : ℝ) + w) = (m : ℝ) := by
  intro w hw s
  have hwint : ∃ n : ℤ, w = (n : ℝ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨-1, by norm_num⟩
    · exact ⟨2, by norm_num⟩
    · exact ⟨-2, by norm_num⟩
    · exact ⟨3, by norm_num⟩
    · exact ⟨-3, by norm_num⟩
  obtain ⟨n, rfl⟩ := hwint
  cases s
  · exact ⟨-(-k + n), by push_cast; simp⟩
  · exact ⟨-k + n, by push_cast; simp⟩

theorem pole_hbr_join {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (k : ℤ) (E h : F →L[ℝ] F) (P : ℝ → Bool → (F →L[ℝ] F))
    (hP : ∀ w ∈ ({0, 1, -1, 2, -2, 3, -3} : Finset ℝ), ∀ (s : Bool) (x : F),
      P w s (E ((-(k : ℝ)) • x + h x)) =
        ((if s then (1 : ℝ) else -1) * (-(k : ℝ) + w)) • P w s x)
    {d K M : ℝ} (hd : 0 < d)
    (G : ℝ → F →L[ℝ] F) (hGc : ContinuousOn G (Ioc 0 d)) (hGK : ∀ r ∈ Ioc 0 d, ‖G r‖ ≤ K)
    (v : ℝ → F)
    (hv : ∀ r ∈ Ioc 0 d,
      HasDerivAt v ((1 / r) • E ((-(k : ℝ)) • v r + h (v r)) + G r (v r)) r)
    (hM : ∀ a ∈ Ioc 0 d, (∫ r in a..d, r * ‖v r‖ ^ 2) ≤ M)
    (hPBD : ∀ (M0 Q : F →L[ℝ] F) (μ : ℝ), (∀ x : F, Q (M0 x) = μ • Q x) →
      (∀ r ∈ Ioc 0 d, HasDerivAt v ((1 / r) • M0 (v r) + G r (v r)) r) →
      (∀ s ∈ Ioc 0 d, HasDerivAt (fun r : ℝ => Real.sqrt r • Q (v r))
        (((μ + 1 / 2) / s) • (Real.sqrt s • Q (v s)) + Real.sqrt s • Q (G s (v s))) s) ∧
      ContinuousOn (fun r : ℝ => Real.sqrt r • Q (G r (v r))) (Ioc 0 d) ∧
      (∃ Gc : ℝ, 0 ≤ Gc ∧ ∀ a ∈ Ioc 0 d,
        (∫ s in a..d, ‖Real.sqrt s • Q (G s (v s))‖ ^ 2) ≤ Gc ^ 2) ∧
      (∀ a ∈ Ioc 0 d, (∫ s in a..d, ‖Real.sqrt s • Q (v s)‖ ^ 2) ≤ ‖Q‖ ^ 2 * M))
    (hHIS : ∀ (m : ℤ) (w g : ℝ → F) (G' M' : ℝ), 0 ≤ G' → ContinuousOn g (Ioc 0 d) →
      (∀ s ∈ Ioc 0 d, HasDerivAt w ((((m : ℝ) + 1 / 2) / s) • w s + g s) s) →
      (∀ a ∈ Ioc 0 d, (∫ s in a..d, ‖g s‖ ^ 2) ≤ G' ^ 2) →
      (∀ a ∈ Ioc 0 d, (∫ s in a..d, ‖w s‖ ^ 2) ≤ M') →
      Tendsto (fun ε : ℝ => ε⁻¹ * (∫ s in (ε/2)..ε, ‖w s‖ ^ 2)) (𝓝[>] 0) (𝓝 0)) :
    ∀ w ∈ ({0, 1, -1, 2, -2, 3, -3} : Finset ℝ), ∀ s : Bool,
      Tendsto (fun η : ℝ => η⁻¹ * (∫ r in (η / 2)..η, ‖Real.sqrt r • P w s (v r)‖ ^ 2))
        (𝓝[>] 0) (𝓝 0) := by
  intro w hw s
  obtain ⟨m, hm⟩ := pole_branch_exponent_integer k w hw s
  let M0 : F →L[ℝ] F := E.comp ((-(k : ℝ)) • ContinuousLinearMap.id ℝ F + h)
  have hM0 : ∀ x : F, M0 x = E ((-(k : ℝ)) • x + h x) := by
    intro x
    simp [M0]
  have hQ : ∀ x : F, P w s (M0 x) = (m : ℝ) • P w s x := by
    intro x
    rw [hM0, hP w hw s x, hm]
  have hv' : ∀ r ∈ Ioc 0 d, HasDerivAt v ((1 / r) • M0 (v r) + G r (v r)) r := by
    intro r hr
    rw [hM0]
    exact hv r hr
  obtain ⟨h1, h2, ⟨Gc, hGc0, h3⟩, h4⟩ := hPBD M0 (P w s) (m : ℝ) hQ hv'
  exact hHIS m _ _ Gc (‖P w s‖ ^ 2 * M) hGc0 h2 h1 h3 h4

end Input2PoleHbrJoin439
