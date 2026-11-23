import Bootstrap528
set_option autoImplicit false
noncomputable section
namespace KWRepair528
open KWCoordinateLaplacian KWMinimumTarget KWRLap453 KWEJoin467 KWE2499 KWEHead511
open scoped ContDiff Topology ENNReal

theorem local_chNorm_bound (hboot : LaplaceHolderBootstrap)
    (ha : E2a480) (hb : E2b480) (hc : E2c480)
    (lo hi : Point → ℝ) (hbar : BarrierHyp lo hi) (L U v : ℕ → Point → ℝ)
    (hpair : ∀ n, 2 ≤ n → KWJoin515.SmoothPair lo hi n (L n) (U n))
    (hv : KWS4S5.S4Family L U v)
    (a : Point) (r R : ℝ) (hr : 0 < r) (hrR : r < R)
    (hH : eClosedBall a R ⊆ scalarHalfSpace) :
    ∃ D : ℝ, ∃ N : ℕ, ∀ n ≥ N, chNorm 2 (v n) (eClosedBall a r) ≤ ENNReal.ofReal D := by
  have hR : 0 < R := hr.trans hrR
  have hcomp := eClosedBall_compact a R hR.le
  obtain ⟨A, NA, hA⟩ := s4_uniform_sup lo hi hbar L U v hpair hv _ hcomp hH
  obtain ⟨NB, hB⟩ := s4_eventual_regular L U v hv _ hcomp hH
  obtain ⟨B, NC, hC⟩ := hboot ha hb lo hi hbar L U hpair v hv a R hR hH
  obtain ⟨C, hCpos, hest⟩ := hc a r R hr hrR
  refine ⟨C * (max A 0 + max B 0), max NA (max NB NC), ?_⟩
  intro n hn
  have hnA := le_trans (le_max_left NA (max NB NC)) hn
  have hnB := le_trans (le_max_left NB NC) (le_trans (le_max_right NA (max NB NC)) hn)
  have hnC := le_trans (le_max_right NB NC) (le_trans (le_max_right NA (max NB NC)) hn)
  obtain ⟨V, hVopen, hKV, hVH, hreg⟩ := hB n hnB
  have hs : supNorm (v n) (eBall a R) ≤ ENNReal.ofReal (max A 0) :=
    (supNorm_le_of_abs (fun p hp => hA n hnA p (eBall_subset_closed a R hp))).trans
      (ENNReal.ofReal_le_ofReal (le_max_left A 0))
  have hl := (hC n hnC).2.trans (ENNReal.ofReal_le_ofReal (le_max_left B 0))
  have hout := (hest (v n) (hreg.mono ((eBall_subset_closed a R).trans hKV))
    (hC n hnC).1 (hs.trans_lt ENNReal.ofReal_lt_top) (hl.trans_lt ENNReal.ofReal_lt_top)).2
  calc
    chNorm 2 (v n) (eClosedBall a r) ≤ ENNReal.ofReal C *
      (supNorm (v n) (eBall a R) + chNorm 0 (classicalLap (v n)) (eBall a R)) := hout
    _ ≤ ENNReal.ofReal C * (ENNReal.ofReal (max A 0) + ENNReal.ofReal (max B 0)) :=
      mul_le_mul_left' (add_le_add hs hl) _
    _ = ENNReal.ofReal (C * (max A 0 + max B 0)) := by
      rw [ENNReal.ofReal_mul hCpos.le, ENNReal.ofReal_add (le_max_right A 0) (le_max_right B 0)]

theorem closed_ball_in_halfSpace (a : Point) (R : ℝ) (hR : 0 ≤ R) (hRa : R < a.2.2) :
    eClosedBall a R ⊆ scalarHalfSpace := by
  intro p hp
  have hz : (p.2.2-a.2.2)^2 ≤ R^2 := by
    dsimp [eClosedBall, sqDist] at hp
    nlinarith [sq_nonneg (p.1-a.1), sq_nonneg (p.2.1-a.2.1)]
  change 0 < p.2.2
  nlinarith

theorem compact_inside_nested_balls (K : Set Point) (hK : IsCompact K)
    (hH : K ⊆ scalarHalfSpace) :
    ∃ a : Point, ∃ r R : ℝ, 0 < r ∧ r < R ∧
      K ⊆ eClosedBall a r ∧ eClosedBall a R ⊆ scalarHalfSpace := by
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 (compact_exhaustion K hK hH)
  let m := max M 2
  have hm2 : 2 ≤ m := le_max_right M 2
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hr := radius_pos m hm2
  have hlt : radius m < (m : ℝ) := by
    unfold radius
    linarith [one_div_pos.2 hm0]
  refine ⟨center m, radius m, ((m : ℝ) + radius m)/2, hr, by linarith, ?_, ?_⟩
  · exact (hM m (le_max_left M 2)).trans (eBall_subset_closed _ _)
  · apply closed_ball_in_halfSpace
    · linarith
    · change ((m : ℝ) + radius m)/2 < (m : ℝ)
      linarith
end KWRepair528
