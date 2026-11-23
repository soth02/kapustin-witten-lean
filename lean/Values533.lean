import First533
set_option autoImplicit false
noncomputable section
namespace KWS4S5R3
open KWCoordinateLaplacian KWMinimumTarget KWRLap453 KWEJoin467 KWE2499 KWEHead511 KWRepair528
open scoped ContDiff Topology ENNReal

theorem norm_jet0_sub (u : Point → ℝ) (p q : Point) :
    ‖iteratedFDeriv ℝ 0 u p - iteratedFDeriv ℝ 0 u q‖ = |u p - u q| := by
  simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, ← map_sub,
    LinearIsometryEquiv.norm_map, Real.norm_eq_abs]

theorem chNorm_one_value_bounds {u : Point → ℝ} {s : Set Point} {C : ℝ}
    (h : chNorm 1 u s ≤ ENNReal.ofReal C) :
    (∀ p ∈ s, |u p| ≤ max C 0) ∧
    (∀ p ∈ s, ∀ q ∈ s, |u p - u q| ≤
      max C 0 * (Real.sqrt (sqDist p q)) ^ (1/4 : ℝ)) := by
  have hj : supNorm (iteratedFDeriv ℝ 0 u) s + holderSemi 0 u s ≤ chNorm 1 u s := by
    unfold chNorm
    exact Finset.single_le_sum (f := fun j => supNorm (iteratedFDeriv ℝ j u) s + holderSemi j u s)
      (fun j hj => zero_le _) (by simp)
  have hs := (le_add_right le_rfl).trans (hj.trans h)
  have hh := (le_add_left le_rfl).trans (hj.trans h)
  constructor
  · intro p hp
    have hpnt : ENNReal.ofReal ‖iteratedFDeriv ℝ 0 u p‖ ≤ supNorm (iteratedFDeriv ℝ 0 u) s :=
      le_iSup₂_of_le p hp le_rfl
    have he := hpnt.trans hs
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at he
    exact (ENNReal.ofReal_le_ofReal_iff (le_max_right C 0)).1
      (he.trans (ENNReal.ofReal_le_ofReal (le_max_left C 0)))
  · intro p hp q hq
    by_cases heq : p = q
    · subst q; simp only [sub_self, abs_zero]; positivity
    have hd : 0 < Real.sqrt (sqDist p q) :=
      (dist_pos.2 heq).trans_le (KWS4S5.product_dist_le_euclidean p q)
    have hpow := Real.rpow_pos_of_pos hd (1/4 : ℝ)
    have hpnt : ENNReal.ofReal
        (‖iteratedFDeriv ℝ 0 u p - iteratedFDeriv ℝ 0 u q‖ /
          (Real.sqrt (sqDist p q)) ^ (1/4 : ℝ)) ≤ holderSemi 0 u s := by
      unfold holderSemi
      exact le_iSup_of_le p (le_iSup_of_le hp (le_iSup_of_le q (le_iSup_of_le hq le_rfl)))
    rw [norm_jet0_sub] at hpnt
    have hquot := (ENNReal.ofReal_le_ofReal_iff (le_max_right C 0)).1
      ((hpnt.trans hh).trans (ENNReal.ofReal_le_ofReal (le_max_left C 0)))
    exact (div_le_iff₀ hpow).1 hquot
end KWS4S5R3
