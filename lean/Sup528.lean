import Head528
set_option autoImplicit false
noncomputable section
namespace KWRepair528
open KWCoordinateLaplacian KWMinimumTarget KWRLap453 KWEJoin467 KWE2499 KWEHead511
open scoped ContDiff Topology

theorem s4_uniform_sup (lo hi : Point → ℝ) (hbar : BarrierHyp lo hi)
    (L U v : ℕ → Point → ℝ)
    (hpair : ∀ n, 2 ≤ n → KWJoin515.SmoothPair lo hi n (L n) (U n))
    (hv : KWS4S5.S4Family L U v)
    (K : Set Point) (hK : IsCompact K) (hH : K ⊆ scalarHalfSpace) :
    ∃ C : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ p ∈ K, |v n p| ≤ C := by
  obtain ⟨C, N, hC⟩ := smoothPair_uniform_sup lo hi hbar L U hpair K hK hH
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 (compact_exhaustion K hK hH)
  refine ⟨C, max N (max M 2), ?_⟩
  intro n hn p hp
  have hnN := le_trans (le_max_left N (max M 2)) hn
  have hnM := le_trans (le_max_left M 2) (le_trans (le_max_right N (max M 2)) hn)
  have hn2 := le_trans (le_max_right M 2) (le_trans (le_max_right N (max M 2)) hn)
  have hpc : p ∈ eClosedBall (center n) (radius n) := by
    change sqDist p (center n) ≤ (radius n)^2
    exact le_of_lt (hM n hnM hp)
  have hs := (hv n hn2).2.2 p hpc
  have hb := hC n hnN p hp
  exact abs_le.2 ⟨(abs_le.1 hb.1).1.trans hs.1, hs.2.trans (abs_le.1 hb.2).2⟩

theorem s4_eventual_regular (L U v : ℕ → Point → ℝ) (hv : KWS4S5.S4Family L U v)
    (K : Set Point) (hK : IsCompact K) (hH : K ⊆ scalarHalfSpace) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ V : Set Point, IsOpen V ∧ K ⊆ V ∧
      V ⊆ scalarHalfSpace ∧ ContDiffOn ℝ 2 (v n) V := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (compact_exhaustion K hK hH)
  refine ⟨max N 2, ?_⟩
  intro n hn
  have hn2 := le_trans (le_max_right N 2) hn
  have hsub : eBall (center n) (radius n) ⊆ eClosedBall (center n) (radius n) := by
    intro p hp
    change sqDist p (center n) ≤ (radius n)^2
    exact le_of_lt hp
  refine ⟨eBall (center n) (radius n), ?_, hN n (le_trans (le_max_left N 2) hn),
    hsub.trans (closedBall_halfSpace n hn2), ((hv n hn2).1.1).mono hsub⟩
  apply isOpen_lt
  · unfold sqDist
    fun_prop
  · exact continuous_const
end KWRepair528
