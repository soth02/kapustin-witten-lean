import Split525
set_option autoImplicit false
noncomputable section
namespace KWRepair528
open KWCoordinateLaplacian KWMinimumTarget KWRLap453 KWEJoin467 KWE2499 KWEHead511
open scoped ContDiff Topology

theorem smoothPair_uniform_sup (lo hi : Point → ℝ) (hbar : BarrierHyp lo hi)
    (L U : ℕ → Point → ℝ)
    (hpair : ∀ n, 2 ≤ n → KWJoin515.SmoothPair lo hi n (L n) (U n))
    (K : Set Point) (hK : IsCompact K) (hH : K ⊆ scalarHalfSpace) :
    ∃ C : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ p ∈ K, |L n p| ≤ C ∧ |U n p| ≤ C := by
  obtain ⟨A, hA⟩ := hK.bddAbove_image ((hbar.1.continuousOn.mono hH).norm)
  obtain ⟨B, hB⟩ := hK.bddAbove_image ((hbar.2.1.continuousOn.mono hH).norm)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (compact_exhaustion K hK hH)
  refine ⟨max A B + 1, max N 2, ?_⟩
  intro n hn p hp
  have hn2 : 2 ≤ n := le_trans (le_max_right N 2) hn
  have hpball := hN n (le_trans (le_max_left N 2) hn) hp
  have hpclosed : p ∈ eClosedBall (center n) (radius n) := by
    change sqDist p (center n) ≤ (radius n)^2
    exact le_of_lt hpball
  have he := (hpair n hn2).2.2 p hpclosed
  have hsmall : 1 / (n : ℝ) ≤ 1 := by
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    exact (div_le_one (by linarith)).2 (by linarith)
  have ha : |lo p| ≤ A := by simpa only [Real.norm_eq_abs] using hA (Set.mem_image_of_mem _ hp)
  have hb : |hi p| ≤ B := by simpa only [Real.norm_eq_abs] using hB (Set.mem_image_of_mem _ hp)
  constructor
  · calc
      |L n p| = |(L n p - lo p) + lo p| := by congr 1; ring
      _ ≤ |L n p - lo p| + |lo p| := abs_add _ _
      _ ≤ max A B + 1 := by linarith [he.2.2.2.1, le_max_left A B]
  · calc
      |U n p| = |(U n p - hi p) + hi p| := by congr 1; ring
      _ ≤ |U n p - hi p| + |hi p| := abs_add _ _
      _ ≤ max A B + 1 := by linarith [he.2.2.2.2, le_max_right A B]
end KWRepair528
