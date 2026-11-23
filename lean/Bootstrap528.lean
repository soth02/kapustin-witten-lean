import Sup528
set_option autoImplicit false
noncomputable section
namespace KWRepair528
open KWCoordinateLaplacian KWMinimumTarget KWRLap453 KWEJoin467 KWE2499 KWEHead511
open scoped ContDiff Topology ENNReal

/-- Steps 2--3 only: uniform Holder control of the Laplacians on one fixed
interior ball. E2c and the LocalC2Bounds packaging are downstream, not premises. -/
noncomputable def LaplaceHolderBootstrap : Prop :=
  E2a480 → E2b480 →
  ∀ lo hi : Point → ℝ, BarrierHyp lo hi →
  ∀ L U : ℕ → Point → ℝ, (∀ n, 2 ≤ n → KWJoin515.SmoothPair lo hi n (L n) (U n)) →
  ∀ v : ℕ → Point → ℝ, KWS4S5.S4Family L U v →
  ∀ a : Point, ∀ R : ℝ, 0 < R → eClosedBall a R ⊆ scalarHalfSpace →
  ∃ C : ℝ, ∃ N : ℕ, ∀ n ≥ N,
    CH 0 (classicalLap (v n)) (eBall a R) ∧
    chNorm 0 (classicalLap (v n)) (eBall a R) ≤ ENNReal.ofReal C

theorem eClosedBall_compact (a : Point) (r : ℝ) (hr : 0 ≤ r) :
    IsCompact (eClosedBall a r) := by
  apply (isCompact_closedBall a r).of_isClosed_subset
  · apply isClosed_le
    · unfold sqDist; fun_prop
    · exact continuous_const
  · exact KWS4S5.euclidean_closed_subset a r hr

theorem eBall_subset_closed (a : Point) (r : ℝ) : eBall a r ⊆ eClosedBall a r := by
  intro p hp
  change sqDist p a ≤ r^2
  exact le_of_lt hp

theorem supNorm_le_of_abs {f : Point → ℝ} {s : Set Point} {C : ℝ}
    (h : ∀ p ∈ s, |f p| ≤ C) : supNorm f s ≤ ENNReal.ofReal C := by
  apply iSup_le
  intro p
  apply iSup_le
  intro hp
  exact ENNReal.ofReal_le_ofReal (by simpa only [Real.norm_eq_abs] using h p hp)

theorem jet_le_chNorm (u : Point → ℝ) (s : Set Point) (j : ℕ) (hj : j ≤ 2) :
    supNorm (iteratedFDeriv ℝ j u) s + holderSemi j u s ≤ chNorm 2 u s := by
  unfold chNorm
  exact Finset.single_le_sum (f := fun i => supNorm (iteratedFDeriv ℝ i u) s + holderSemi i u s)
    (fun i hi => zero_le _) (Finset.mem_range.2 (by omega))

theorem norm_jet_le {u : Point → ℝ} {s : Set Point} {C : ℝ}
    (h : chNorm 2 u s ≤ ENNReal.ofReal C) (j : ℕ) (hj : j ≤ 2) (p : Point) (hp : p ∈ s) :
    ‖iteratedFDeriv ℝ j u p‖ ≤ max C 0 := by
  have hpoint : ENNReal.ofReal ‖iteratedFDeriv ℝ j u p‖ ≤ supNorm (iteratedFDeriv ℝ j u) s := by
    unfold supNorm
    exact le_iSup₂_of_le p hp le_rfl
  have he : ENNReal.ofReal ‖iteratedFDeriv ℝ j u p‖ ≤ ENNReal.ofReal C :=
    hpoint.trans
      ((le_add_right le_rfl).trans ((jet_le_chNorm u s j hj).trans h))
  have hm : ENNReal.ofReal ‖iteratedFDeriv ℝ j u p‖ ≤ ENNReal.ofReal (max C 0) :=
    he.trans (ENNReal.ofReal_le_ofReal (le_max_left C 0))
  exact (ENNReal.ofReal_le_ofReal_iff (le_max_right C 0)).1 hm
end KWRepair528
