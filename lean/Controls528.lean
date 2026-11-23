import Bootstrap528
set_option autoImplicit false
noncomputable section
namespace KWRepair528
open KWCoordinateLaplacian KWMinimumTarget KWRLap453 KWEJoin467 KWE2499 KWEHead511
open scoped ContDiff Topology ENNReal

noncomputable def linearFixture (p : Point) : ℝ := p.1
noncomputable def fixturePoint : Point := (1,0,2)

theorem linear_fixture_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) linearFixture := by
  exact contDiff_fst

theorem fixture_in_halfSpace : fixturePoint ∈ scalarHalfSpace := by
  norm_num [fixturePoint, scalarHalfSpace]

/-- Statement-level refutation of a zero quantitative jet bound, not a PDE fixture. -/
theorem zero_chNorm_mutant_false :
    ¬ chNorm 2 linearFixture {fixturePoint} ≤ ENNReal.ofReal 0 := by
  intro h
  have hb := norm_jet_le h 0 (by omega) fixturePoint (Set.mem_singleton _)
  norm_num [norm_iteratedFDeriv_zero, linearFixture, fixturePoint] at hb

noncomputable def rampFixture (n : ℕ) (_p : Point) : ℝ := n

theorem ramp_fixture_smooth (n : ℕ) : ContDiff ℝ (∞ : WithTop ℕ∞) (rampFixture n) :=
  contDiff_const

/-- Smoothness alone cannot replace the quantitative approximation clause. -/
theorem ramp_not_uniformly_bounded :
    ¬ ∃ C : ℝ, ∃ N : ℕ, ∀ n ≥ N, |rampFixture n fixturePoint| ≤ C := by
  rintro ⟨C, N, h⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (max C (N : ℝ))
  have hnN : N ≤ n := by
    exact_mod_cast (le_of_lt ((le_max_right C (N : ℝ)).trans_lt hn))
  have hc := h n hnN
  have hcn : C < (n : ℝ) := (le_max_left C (N : ℝ)).trans_lt hn
  simp only [rampFixture, Nat.abs_cast] at hc
  linarith
end KWRepair528
