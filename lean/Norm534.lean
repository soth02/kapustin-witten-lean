import Values533
set_option autoImplicit false
noncomputable section
namespace KWS4S5R4
open KWCoordinateLaplacian KWMinimumTarget KWRLap453 KWEJoin467 KWE2499 KWEHead511 KWRepair528
open scoped ContDiff Topology ENNReal

theorem chNorm_zero_of_bounds {g : Point → ℝ} {s : Set Point} {F H : ℝ}
    (hF : 0 ≤ F) (hH : 0 ≤ H) (hc : ContinuousOn g s)
    (hf : ∀ p ∈ s, |g p| ≤ F)
    (hh : ∀ p ∈ s, ∀ q ∈ s, |g p-g q| ≤ H * (Real.sqrt (sqDist p q)) ^ (1/4 : ℝ)) :
    CH 0 g s ∧ chNorm 0 g s ≤ ENNReal.ofReal (F+H) := by
  constructor
  · refine ⟨contDiffOn_zero.mpr hc, ?_⟩
    intro j hj
    have : j = 0 := by omega
    subst j
    exact ⟨H, hH, by simpa only [KWS4S5R3.norm_jet0_sub] using hh⟩
  · have hs : supNorm (iteratedFDeriv ℝ 0 g) s ≤ ENNReal.ofReal F := by
      apply iSup_le; intro p; apply iSup_le; intro hp
      apply ENNReal.ofReal_le_ofReal
      simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hf p hp
    have ht : holderSemi 0 g s ≤ ENNReal.ofReal H := by
      apply iSup_le; intro p; apply iSup_le; intro hp
      apply iSup_le; intro q; apply iSup_le; intro hq
      apply ENNReal.ofReal_le_ofReal
      rw [KWS4S5R3.norm_jet0_sub]
      have hd : 0 ≤ (Real.sqrt (sqDist p q)) ^ (1/4 : ℝ) :=
        Real.rpow_nonneg (Real.sqrt_nonneg _) _
      by_cases hpos : 0 < (Real.sqrt (sqDist p q)) ^ (1/4 : ℝ)
      · exact (div_le_iff₀ hpos).mpr (hh p hp q hq)
      · have hz : (Real.sqrt (sqDist p q)) ^ (1/4 : ℝ) = 0 := le_antisymm (le_of_not_gt hpos) hd
        simpa only [hz, div_zero] using hH
    simpa only [chNorm, Nat.zero_add, Finset.sum_range_one, ENNReal.ofReal_add hF hH] using add_le_add hs ht
end KWS4S5R4
