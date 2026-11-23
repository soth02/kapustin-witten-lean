import CommDomain371
import ExhCutoffFamilyOnSharedSeamCarrier
import Convergence371

set_option autoImplicit false
open MeasureTheory Filter
open scoped ContDiff Topology

namespace Input2AdjointGraphExhaustion

/-- Compact support here is the literal almost-everywhere ambient norm bound.
No support restriction away from the boundary face is asserted. -/
theorem exhaustion (d : KWTargetApproximation.Data)
    (hs : KWMinimumTarget.ScalarSmooth d)
    (u : (LinearPMap.adjoint (KWHx644.T_d d hs)).domain) :
    ∃ un : ℕ → (LinearPMap.adjoint (KWHx644.T_d d hs)).domain,
      (∀ n, ∃ R : ℝ, ∀ᵐ x ∂KWSeamm280.muX, R < ‖x‖ →
        ((un n : KWSzaHtail258.Carrier KWSeamm280.muX) :
          KWSeamm280.X3 → KWSzaHtail258.CValue) x = 0) ∧
      Tendsto (fun n => (un n : KWSzaHtail258.Carrier KWSeamm280.muX)) atTop
        (𝓝 (u : KWSzaHtail258.Carrier KWSeamm280.muX)) ∧
      Tendsto (fun n => LinearPMap.adjoint (KWHx644.T_d d hs) (un n)) atTop
        (𝓝 (LinearPMap.adjoint (KWHx644.T_d d hs) u)) := by
  classical
  obtain ⟨χ, hχ, hχ01, ⟨C, hC⟩, hχ1, hχ0⟩ := KWCutoff366.cutoff_family
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (by simpa using hC 0 0 0)
  have hχb (n : ℕ) : ∃ B : ℝ, ∀ x, |χ n x| ≤ B ∧
      ∀ j : Fin 3, |fderiv ℝ (χ n) x (Pi.single j 1)| ≤ B := by
    refine ⟨max 1 C, fun x => ⟨?_, fun j => ?_⟩⟩
    · rw [abs_of_nonneg (hχ01 n x).1]
      exact (hχ01 n x).2.trans (le_max_left 1 C)
    · have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hden : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
      exact (hC n x j).trans ((div_le_self hC0 hden).trans (le_max_right 1 C))
  have hcomm (n : ℕ) := KWCommDomain371.comm_domain d hs (χ n) (hχ n) (hχb n) u
  let un : ℕ → (LinearPMap.adjoint (KWHx644.T_d d hs)).domain :=
    fun n => Classical.choose (hcomm n)
  have ha := fun n => (Classical.choose_spec (hcomm n)).1
  have hb := fun n => (Classical.choose_spec (hcomm n)).2
  refine ⟨un, ?_, ?_⟩
  · intro n
    refine ⟨2 * ((n : ℝ) + 1), ?_⟩
    filter_upwards [ha n] with x hx
    intro hnorm
    change ((un n : KWSzaHtail258.Carrier KWSeamm280.muX) :
      KWSeamm280.X3 → KWSzaHtail258.CValue) x = 0
    rw [hx, hχ0 n x hnorm]
    simp
  · exact KWExh371.cutoff_convergence χ (fun n => (hχ n).continuous) hχ01 hχ1
      (fun n j x => fderiv ℝ (χ n) x (Pi.single j 1))
      (fun n j => ((hχ n).continuous_fderiv (by simp)).clm_apply continuous_const)
      C (fun n j x => hC n x j)
      (u : KWSzaHtail258.Carrier KWSeamm280.muX)
      (LinearPMap.adjoint (KWHx644.T_d d hs) u)
      (fun n => (un n : KWSzaHtail258.Carrier KWSeamm280.muX))
      (fun n => LinearPMap.adjoint (KWHx644.T_d d hs) (un n)) ha hb

end Input2AdjointGraphExhaustion
