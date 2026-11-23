import CompactScalarComparison
import QuadraticPerturbation

/-! Weak compact-domain semilinear comparison and uniqueness, derived from the
strict comparison theorem by an explicitly differentiated quadratic perturbation.
No solution existence, unbounded-domain argument, or positive lower bound on Q. -/
noncomputable section
open Set
namespace KWWeakScalarComparison
open KWCoordinateLaplacian KWCompactScalarComparison KWQuadraticPerturbation

/-- The upper function has only a nonpositive residual. Q may vanish identically. -/
theorem weak_comparison (K : Set Point) (hK : IsCompact K) (u W Q : Point → ℝ)
    (hu : ContinuousOn u K) (hW : ContinuousOn W K)
    (hureg : ∀ p ∈ interior K, SliceRegular u p)
    (hWreg : ∀ p ∈ interior K, SliceRegular W p)
    (hboundary : ∀ p ∈ K \ interior K, u p ≤ W p)
    (hQ : ∀ p ∈ interior K, 0 ≤ Q p)
    (hsub : ∀ p ∈ interior K, 0 ≤ scalarResidual Q u p)
    (hsuper : ∀ p ∈ interior K, scalarResidual Q W p ≤ 0) :
    ∀ p ∈ K, u p ≤ W p := by
  obtain ⟨C,hC⟩ := compact_normSq_bound K hK
  have hpsi : ∀ p ∈ K, 0 ≤ psi C p := psi_nonnegative_on K C hC
  have hpert : ∀ ε : ℝ, 0 < ε → ∀ p ∈ K, u p ≤ W p+ε*psi C p := by
    intro ε hε
    apply strict_comparison K hK u (fun q => W q+ε*psi C q) Q hu
      (hW.add (scaled_continuous C ε).continuousOn) hureg
    · intro q hq
      exact sliceRegular_add (hWreg q hq) (scaled_regular C ε q)
    · intro q hq
      exact le_trans (hboundary q hq) (le_add_of_nonneg_right (mul_nonneg hε.le (hpsi q hq.1)))
    · exact hQ
    · exact hsub
    · intro q hq
      have hnonneg := mul_nonneg hε.le (hpsi q (interior_subset hq))
      have he : Real.exp (-2*(W q+ε*psi C q)) ≤ Real.exp (-2*W q) :=
        Real.exp_le_exp.mpr (by linarith)
      have hm := mul_le_mul_of_nonneg_left he (hQ q hq)
      have hw := hsuper q hq
      unfold scalarResidual at hw ⊢
      rw [laplacian_add (hWreg q hq) (scaled_regular C ε q), scaled_laplacian]
      linarith
  intro p hp
  by_contra hn
  have hd : 0 < u p-W p := sub_pos.mpr (lt_of_not_ge hn)
  have hden : 0 < 2*(psi C p+1) := by linarith [hpsi p hp]
  let ε := (u p-W p)/(2*(psi C p+1))
  have hε : 0 < ε := div_pos hd hden
  have heq : ε*(2*(psi C p+1)) = u p-W p := div_mul_cancel₀ _ (ne_of_gt hden)
  have hle := hpert ε hε p hp
  have hnneg := mul_nonneg hε.le (hpsi p hp)
  nlinarith

/-- Two supplied solutions with equal boundary values agree on the compact set. -/
theorem solution_uniqueness (K : Set Point) (hK : IsCompact K) (u W Q : Point → ℝ)
    (hu : ContinuousOn u K) (hW : ContinuousOn W K)
    (hureg : ∀ p ∈ interior K, SliceRegular u p)
    (hWreg : ∀ p ∈ interior K, SliceRegular W p)
    (hboundary : ∀ p ∈ K \ interior K, u p = W p)
    (hQ : ∀ p ∈ interior K, 0 ≤ Q p)
    (huPDE : ∀ p ∈ interior K, scalarResidual Q u p = 0)
    (hWPDE : ∀ p ∈ interior K, scalarResidual Q W p = 0) :
    ∀ p ∈ K, u p = W p := by
  have hforward := weak_comparison K hK u W Q hu hW hureg hWreg
    (fun p hp => (hboundary p hp).le) hQ
    (fun p hp => (huPDE p hp).ge) (fun p hp => (hWPDE p hp).le)
  have hbackward := weak_comparison K hK W u Q hW hu hWreg hureg
    (fun p hp => (hboundary p hp).ge) hQ
    (fun p hp => (hWPDE p hp).ge) (fun p hp => (huPDE p hp).le)
  exact fun p hp => le_antisymm (hforward p hp) (hbackward p hp)

#print axioms weak_comparison
#print axioms solution_uniqueness
end KWWeakScalarComparison
