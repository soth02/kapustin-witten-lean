import ScalarCollarNormalization
import A3ScalarSchauder

/-! Literal rescaled scalar PDE data for the derivative estimate. The
suppliers here are proved from ScalarData; no scalar import or jet bound is
assumed. The classical Schauder estimate is not consumed in this module. -/
set_option autoImplicit false
noncomputable section
namespace KWScalarCollarData
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary KWMinimumTarget
open KWTargetOrdinaryBound KWA3ScalarRescaleDefs KWA3ScalarRescaledJets
open KWA3ScalarRemainderEquation KWScalarCollarNormalization
open KWA3ScalarForcingHolder (scalarBall forcing forcing_eq_div)
open scoped ContDiff

theorem actual_rescaled_scalar_data (d : Data) (hs : ScalarData d)
    (beta : ℝ) (hb1 : 1 < beta) (hb2 : beta < 2) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1/4 ∧ ∃ A : ℝ, 0 ≤ A ∧
      ∀ p : Point, 0 < p 3 → p 3 < c*rootDistance d (boundaryPoint p) →
        (∀ z ∈ scalarBall, transversePoint p (p 3) z ∈ ordinaryRegion d) ∧
        ContDiffOn ℝ (∞ : WithTop ℕ∞) (rescaledRemainder d p) scalarBall ∧
        (∀ z ∈ scalarBall, laplacian (rescaledRemainder d p) z =
          forcing (rescaledRemainder d p) z) ∧
        (∀ z ∈ scalarBall, |rescaledRemainder d p z| ≤ A) ∧
        (∀ z ∈ scalarBall, |rescaledRemainder d p z| ≤
          A*(p 3/rootDistance d (boundaryPoint p))^beta) ∧
        0 ≤ (p 3/rootDistance d (boundaryPoint p))^beta ∧
        (p 3/rootDistance d (boundaryPoint p))^beta ≤ 1 := by
  obtain ⟨c,hc,hc4,A,hA,hdata⟩ := uniform_rescaled_value_data d hs beta hb1 hb2
  refine ⟨c,hc,hc4,A,hA,?_⟩
  intro p hy hthin
  obtain ⟨hreg,hval,hS,hS1⟩ := hdata p hy hthin
  refine ⟨hreg,rescaled_smooth d hs.1 p scalarBall hreg,?_,?_,hval,hS,hS1⟩
  · intro z hz
    rw [forcing_eq_div]
    exact rescaled_remainder_equation d hs.1 hs.2.1 p z hy.ne' (hreg z hz)
  · intro z hz
    exact (hval z hz).trans (mul_le_of_le_one_right hA hS1)

theorem center_point (p : Point) : transversePoint p (p 3) 0 = p := by
  ext i
  fin_cases i <;> simp [transversePoint]

end KWScalarCollarData
