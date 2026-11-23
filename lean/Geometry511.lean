import Head511
set_option autoImplicit false
noncomputable section
namespace KWEHead511
open KWCoordinateLaplacian KWMinimumTarget KWRLap453 KWEJoin467 KWE2499
open scoped ContDiff Topology

theorem radius_pos (n : ℕ) (hn : 2 ≤ n) : 0 < radius n := by
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (0:ℝ) < n := by linarith
  have hi : 1 / (n:ℝ) ≤ 1 := (div_le_one h0).2 (by linarith)
  unfold radius
  linarith

theorem closedBall_height (n : ℕ) (hn : 2 ≤ n) (p : Point)
    (hp : p ∈ eClosedBall (center n) (radius n)) : 1 / (n:ℝ) ≤ p.2.2 := by
  have hr := radius_pos n hn
  have hs : (p.2.2 - (n:ℝ))^2 ≤ (radius n)^2 := by
    dsimp [eClosedBall, sqDist, center] at hp
    nlinarith [sq_nonneg p.1, sq_nonneg p.2.1]
  have hl : -(radius n) ≤ p.2.2 - (n:ℝ) := by nlinarith
  dsimp [radius] at hl
  linarith

theorem closedBall_halfSpace (n : ℕ) (hn : 2 ≤ n) :
    eClosedBall (center n) (radius n) ⊆ scalarHalfSpace := by
  intro p hp
  have h0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  exact lt_of_lt_of_le (one_div_pos.mpr h0) (closedBall_height n hn p hp)

theorem closedBall_nested (n : ℕ) (hn : 2 ≤ n) :
    eClosedBall (center n) (radius n) ⊆ eBall (center (n+1)) (radius (n+1)) := by
  intro p hp
  have hy := closedBall_height n hn p hp
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hi0 : (0:ℝ) < 1/(n:ℝ) := one_div_pos.mpr hn0
  have hi1 : 1/(n:ℝ) ≤ 1 := (div_le_one hn0).2 (by linarith)
  have hprod : (n:ℝ)*(1/(n:ℝ)) = 1 := by field_simp
  have hnp : ((n:ℝ)+1)*(1/((n:ℝ)+1)) = 1 := by field_simp
  have hsmall : (1/(n:ℝ))^2 ≤ 1/(n:ℝ) := by nlinarith
  dsimp [eClosedBall, sqDist, center, radius] at hp
  dsimp [eBall, sqDist, center, radius]
  push_cast
  nlinarith [sq_nonneg (1/((n:ℝ)+1))]

noncomputable def exhaustionThreshold (p : Point) : ℝ :=
  (sqDist p (0,0,0)+2)/(2*p.2.2)

theorem mem_ball_of_threshold (n : ℕ) (hn : 2 ≤ n) (p : Point)
    (hy : 0 < p.2.2) (hN : exhaustionThreshold p < (n:ℝ)) :
    p ∈ eBall (center n) (radius n) := by
  have h0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hprod : (n:ℝ)*(1/(n:ℝ)) = 1 := by field_simp
  have h := (div_lt_iff₀ (by positivity : 0 < 2*p.2.2)).mp hN
  dsimp [exhaustionThreshold, sqDist] at h
  dsimp [eBall, sqDist, center, radius]
  nlinarith [sq_nonneg (1/(n:ℝ))]

theorem compact_exhaustion (K : Set Point) (hK : IsCompact K)
    (hH : K ⊆ scalarHalfSpace) :
    ∀ᶠ n : ℕ in Filter.atTop, K ⊆ eBall (center n) (radius n) := by
  have hc : ContinuousOn exhaustionThreshold K := by
    apply ContinuousOn.div
    · unfold sqDist
      fun_prop
    · fun_prop
    · intro p hp
      have hy : 0 < p.2.2 := hH hp
      positivity
  obtain ⟨M, hM⟩ := hK.bddAbove_image hc
  obtain ⟨N, hN⟩ := exists_nat_gt M
  filter_upwards [Filter.eventually_ge_atTop (max N 2)] with n hn
  intro p hp
  apply mem_ball_of_threshold n (le_trans (le_max_right N 2) hn) p (hH hp)
  have hb : exhaustionThreshold p ≤ M := hM (Set.mem_image_of_mem _ hp)
  have hnn : (N:ℝ) ≤ n := by exact_mod_cast (le_trans (le_max_left N 2) hn)
  linarith
end KWEHead511
