import Bootstrap499
set_option autoImplicit false
noncomputable section
namespace KWE2499
open KWCoordinateLaplacian KWMinimumTarget KWRLap453 KWEJoin467
open scoped ContDiff

theorem finite_succ_dictionary (n : ℕ) (u : Point → ℝ) :
    ContDiffOn ℝ ((n : WithTop ℕ∞)+1) u scalarHalfSpace ↔
      DifferentiableOn ℝ u scalarHalfSpace ∧
      ContDiffOn ℝ n (fderiv ℝ u) scalarHalfSpace := by
  rw [contDiffOn_succ_iff_fderiv_of_isOpen isOpen_scalarHalfSpace]
  simp

theorem localCH_mono {k l : ℕ} {u : Point → ℝ} (hkl : k ≤ l)
    (h : LocalCH l u) : LocalCH k u := by
  intro a r hr hH
  obtain ⟨hcd, hb⟩ := h a r hr hH
  refine ⟨hcd.of_le (by exact_mod_cast hkl), ?_⟩
  intro j hj
  exact hb j (hj.trans hkl)

theorem local_bootstrap_all (hc : E2c491) (hd : E2d491) (hcal : HolderCalculus491)
    {u : Point → ℝ}
    (hQ : ContDiffOn ℝ (∞ : WithTop ℕ∞) coefficient scalarHalfSpace)
    (hu : ContDiffOn ℝ 2 u scalarHalfSpace)
    (heq : ∀ p ∈ scalarHalfSpace, residual u p = 0) (n : ℕ) : LocalCH n u := by
  exact localCH_mono (by omega : n ≤ 2*n+2) (local_bootstrap hc hd hcal hQ hu heq n)

theorem geometry_live : (0 : ℝ) < 1 ∧
    eClosedBall ((0 : ℝ), (0 : ℝ), (3 : ℝ)) 1 ⊆ scalarHalfSpace ∧
    ((0 : ℝ), (0 : ℝ), (3 : ℝ)) ∈ eClosedBall ((0 : ℝ), (0 : ℝ), (3 : ℝ)) 1 := by
  refine ⟨by norm_num, ?_, ?_⟩
  · intro p hp
    change 0 < p.2.2
    change (p.1-0)^2 + (p.2.1-0)^2 + (p.2.2-3)^2 ≤ (1 : ℝ)^2 at hp
    nlinarith [sq_nonneg p.1, sq_nonneg p.2.1]
  · norm_num [eClosedBall, sqDist]
end KWE2499
