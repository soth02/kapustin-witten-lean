import Bootstrap528
set_option autoImplicit false
noncomputable section
namespace KWRepair528
open KWCoordinateLaplacian KWMinimumTarget KWRLap453 KWEJoin467 KWE2499 KWEHead511
open scoped ContDiff Topology ENNReal

theorem euclidean_le_three_dist (p q : Point) : Real.sqrt (sqDist p q) ≤ 3 * dist p q := by
  have h0 := dist_nonneg (x := p) (y := q)
  have ha : |p.1-q.1| ≤ dist p q := by
    simp only [Prod.dist_eq, Real.dist_eq]
    exact le_max_left _ _
  have hb : |p.2.1-q.2.1| ≤ dist p q := by
    simp only [Prod.dist_eq, Real.dist_eq]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hc : |p.2.2-q.2.2| ≤ dist p q := by
    simp only [Prod.dist_eq, Real.dist_eq]
    exact (le_max_right _ _).trans (le_max_right _ _)
  apply (Real.sqrt_le_iff).2
  refine ⟨by positivity, ?_⟩
  unfold sqDist
  nlinarith [sq_abs (p.1-q.1), sq_abs (p.2.1-q.2.1), sq_abs (p.2.2-q.2.2),
    sq_le_sq₀ (abs_nonneg _) h0 |>.2 ha,
    sq_le_sq₀ (abs_nonneg _) h0 |>.2 hb,
    sq_le_sq₀ (abs_nonneg _) h0 |>.2 hc]

theorem holder_jet_le {u : Point → ℝ} {s : Set Point} {C : ℝ}
    (h : chNorm 2 u s ≤ ENNReal.ofReal C) (j : ℕ) (hj : j ≤ 2)
    (p : Point) (hp : p ∈ s) (q : Point) (hq : q ∈ s) :
    ‖iteratedFDeriv ℝ j u p - iteratedFDeriv ℝ j u q‖ ≤
      max C 0 * (3 * dist p q) ^ (1/4 : ℝ) := by
  have hm : 0 ≤ max C 0 := le_max_right C 0
  by_cases heq : p = q
  · subst q
    simp only [sub_self, norm_zero]
    positivity
  have hd : 0 < Real.sqrt (sqDist p q) :=
    (dist_pos.2 heq).trans_le (KWS4S5.product_dist_le_euclidean p q)
  have hpow : 0 < (Real.sqrt (sqDist p q)) ^ (1/4 : ℝ) := Real.rpow_pos_of_pos hd _
  have hpoint : ENNReal.ofReal
      (‖iteratedFDeriv ℝ j u p - iteratedFDeriv ℝ j u q‖ /
        (Real.sqrt (sqDist p q)) ^ (1/4 : ℝ)) ≤ holderSemi j u s := by
    unfold holderSemi
    exact le_iSup_of_le p (le_iSup_of_le hp (le_iSup_of_le q (le_iSup_of_le hq le_rfl)))
  have he := hpoint.trans ((le_add_left le_rfl).trans ((jet_le_chNorm u s j hj).trans h))
  have hquot : ‖iteratedFDeriv ℝ j u p - iteratedFDeriv ℝ j u q‖ /
        (Real.sqrt (sqDist p q)) ^ (1/4 : ℝ) ≤ max C 0 := by
    apply (ENNReal.ofReal_le_ofReal_iff hm).1
    exact he.trans (ENNReal.ofReal_le_ofReal (le_max_left C 0))
  exact ((div_le_iff₀ hpow).1 hquot).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Real.sqrt_nonneg _) (euclidean_le_three_dist p q) (by norm_num)) hm)

theorem chNorm_uniform_equicontinuity (v : ℕ → Point → ℝ) (s : Set Point)
    (C : ℝ) (N : ℕ) (h : ∀ n ≥ N, chNorm 2 (v n) s ≤ ENNReal.ofReal C)
    (j : ℕ) (hj : j ≤ 2) (eps : ℝ) (heps : 0 < eps) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ n ≥ N, ∀ p ∈ s, ∀ q ∈ s, dist p q < delta →
      dist (iteratedFDeriv ℝ j (v n) p) (iteratedFDeriv ℝ j (v n) q) < eps := by
  have hc : ContinuousAt (fun t : ℝ => max C 0 * (3 * t) ^ (1/4 : ℝ)) 0 := by
    fun_prop (disch := norm_num)
  obtain ⟨d, hd, hdelta⟩ := Metric.continuousAt_iff.1 hc eps heps
  refine ⟨d, hd, ?_⟩
  intro n hn p hp q hq hpq
  have harg : dist (dist p q) (0 : ℝ) < d := by simpa using hpq
  have hsmall := hdelta harg
  have hnon : 0 ≤ max C 0 * (3 * dist p q) ^ (1/4 : ℝ) := by positivity
  have hval : max C 0 * (3 * dist p q) ^ (1/4 : ℝ) < eps := by
    simpa only [mul_zero, Real.zero_rpow (by norm_num : (1/4 : ℝ) ≠ 0), Real.dist_eq, sub_zero, abs_of_nonneg hnon] using hsmall
  rw [dist_eq_norm]
  exact (holder_jet_le (h n hn) j hj p hp q hq).trans_lt hval
end KWRepair528
