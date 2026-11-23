import Lp533
set_option autoImplicit false
noncomputable section
namespace KWS4S5R3
open KWCoordinateLaplacian KWMinimumTarget KWRLap453 KWEJoin467 KWE2499 KWEHead511 KWRepair528
open scoped ContDiff Topology ENNReal

theorem radius_lt_height (a : Point) (R : ℝ)
    (hH : eClosedBall a R ⊆ scalarHalfSpace) : R < a.2.2 := by
  have hp : (a.1, a.2.1, a.2.2-R) ∈ eClosedBall a R := by
    simp [eClosedBall, sqDist]
  have hh := hH hp
  change 0 < a.2.2 - R at hh
  linarith

theorem eBall_mono_radius (a : Point) {r R : ℝ} (hr : 0 ≤ r) (h : r ≤ R) :
    eBall a r ⊆ eBall a R := by
  intro p hp
  change sqDist p a < R^2
  exact lt_of_lt_of_le hp (sq_le_sq₀ hr (hr.trans h) |>.2 h)

theorem uniform_chNorm_one (ha : E2a480) (hb : E2b480)
    (lo hi : Point → ℝ) (hbar : BarrierHyp lo hi) (L U v : ℕ → Point → ℝ)
    (hpair : ∀ n, 2 ≤ n → KWJoin515.SmoothPair lo hi n (L n) (U n))
    (hv : KWS4S5.S4Family L U v)
    (a : Point) (R : ℝ) (hR : 0 < R) (hH : eClosedBall a R ⊆ scalarHalfSpace) :
    ∃ C : ℝ, ∃ N : ℕ, ∀ n ≥ N,
      CH 1 (v n) (eClosedBall a R) ∧
      chNorm 1 (v n) (eClosedBall a R) ≤ ENNReal.ofReal C := by
  have hheight := radius_lt_height a R hH
  let R1 := (2 * R + a.2.2) / 3
  let R2 := (R + 2 * a.2.2) / 3
  have h01 : 0 < R1 := by dsimp [R1]; linarith
  have h12 : R1 < R2 := by dsimp [R1, R2]; linarith
  have hR1 : R < R1 := by dsimp [R1]; linarith
  have h02 : 0 < R2 := h01.trans h12
  have h2H : eClosedBall a R2 ⊆ scalarHalfSpace :=
    closed_ball_in_halfSpace a R2 h02.le (by dsimp [R2]; linarith)
  obtain ⟨B, hB, N, hN⟩ := lp4_uniform lo hi hbar L U v hpair hv a R2 h02 h2H
  obtain ⟨M, hM⟩ := s4_eventual_regular L U v hv _ (eClosedBall_compact a R2 h02.le) h2H
  obtain ⟨A, hA, hestA⟩ := ha a R1 R2 h01 h12
  obtain ⟨D, hD, hestD⟩ := hb a R R1 hR hR1
  let T := ENNReal.ofReal D * (ENNReal.ofReal A * B)
  have hT : T < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB)
  refine ⟨T.toReal, max N M, ?_⟩
  intro n hn
  have hnN : N ≤ n := le_trans (le_max_left N M) hn
  have hnM : M ≤ n := le_trans (le_max_right N M) hn
  obtain ⟨V, _, hKV, _, hreg⟩ := hM n hnM
  have hreg2 := hreg.mono ((eBall_subset_closed a R2).trans hKV)
  have hw : w24 (v n) (eBall a R1) ≤ ENNReal.ofReal A * B :=
    (hestA (v n) hreg2).trans (mul_le_mul_left' (hN n hnN) _)
  have hreg1 := hreg2.mono (eBall_mono_radius a h01.le h12.le)
  obtain ⟨hch, hnorm⟩ := hestD (v n) hreg1
    (hw.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB))
  refine ⟨hch, ?_⟩
  rw [ENNReal.ofReal_toReal hT.ne]
  exact hnorm.trans (mul_le_mul_left' hw _)
end KWS4S5R3
