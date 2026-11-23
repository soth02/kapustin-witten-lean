import Row474
set_option autoImplicit false
noncomputable section
namespace KWAssembly474
open KWEnergyStepC3AK083N361

/-! Row 1(a): the C0 transfer |hKnot d j| <= eta + 2dp/a on {y > 0, Rp < 2dp}, from the accepted
441 `t3bDensity` and the owned guarded log recipe `abs_log_of_close474`. -/

theorem center_abs474 (d : KWTargetApproximation.Data) (j : Fin 2) (ha : 0 < d.a) :
    |KWTargetApproximation.center d j| = d.a := by
  unfold KWTargetApproximation.center
  split_ifs <;> simp [abs_of_pos ha]

theorem norm_zeta_le_Rp474 (p : ℝ) (q : KWCoordinateLaplacian.Point) :
    ‖zeta p q‖ ≤ Rp p q := by
  unfold Rp
  rw [Complex.normSq_eq_norm_sq]
  calc ‖zeta p q‖ = Real.sqrt (‖zeta p q‖^2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (‖zeta p q‖^2 + q.2.2^2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg q.2.2])

theorem y_le_Rp474 (p : ℝ) (q : KWCoordinateLaplacian.Point) (hy : 0 < q.2.2) :
    q.2.2 ≤ Rp p q := by
  unfold Rp
  calc q.2.2 = Real.sqrt (q.2.2^2) := (Real.sqrt_sq hy.le).symm
    _ ≤ Real.sqrt (Complex.normSq (zeta p q) + q.2.2^2) :=
      Real.sqrt_le_sqrt (by nlinarith [Complex.normSq_nonneg (zeta p q)])

theorem hKnot_C0_474 (d : KWTargetApproximation.Data) (j : Fin 2) (dp eta : ℝ)
    (ha : 0 < d.a) (hS : KWMinimumTarget.ScalarData d) (hdp : 0 < dp) (hdpa : dp ≤ d.a/4)
    (heta : 0 ≤ eta) (hguard : eta + 2*dp/d.a ≤ 1/2)
    (hF : KWEnergyStepC3PtDiff402.FBound d j (2*dp) eta)
    (q : KWCoordinateLaplacian.Point) (hy : 0 < q.2.2)
    (hR : Rp (KWTargetApproximation.center d j) q < 2*dp) :
    |KWEnergyStepC3PtDiff402.hKnot d j q| ≤ eta + 2*dp/d.a := by
  set c := KWTargetApproximation.center d j with hc
  set N := ‖zc q + (c : ℂ)‖ with hN
  have hres : |KWEnergyStepC3P7Grade441.residual d j q| ≤ eta :=
    KWEnergyStepC3P7Grade441.t3bDensity d ha hS j (2*dp) eta hF q hy hR
  have hcn : ‖(((2*c : ℝ)) : ℂ)‖ = 2*d.a := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, center_abs474 d j ha]; norm_num
  have hdiff : (zc q + (c : ℂ)) - (((2*c : ℝ)) : ℂ) = zeta c q := by
    rw [KWEnergyStepC3P7Grade441.zeta_eq]; push_cast; ring
  have htri : |N - 2*d.a| ≤ Rp c q := by
    have h1 := abs_norm_sub_norm_le (zc q + (c : ℂ)) (((2*c : ℝ)) : ℂ)
    rw [hcn, hdiff] at h1
    exact h1.trans (norm_zeta_le_Rp474 c q)
  have hNd := abs_le.mp htri
  have hNpos : 0 < N := by linarith
  have hA : 0 < 2*d.a := by linarith
  have hRpos : 0 < Rp c q := lt_of_lt_of_le hy (y_le_Rp474 c q hy)
  have ht0 : 0 ≤ dp/d.a := div_nonneg hdp.le ha.le
  have h2 : 2*dp/d.a = 2*(dp/d.a) := by ring
  have hthalf : dp/d.a ≤ 1/2 := by linarith
  have hclose : |N/(2*d.a) - 1| ≤ dp/d.a := by
    have he : N/(2*d.a) - 1 = (N - 2*d.a)/(2*d.a) := by field_simp
    have hm : dp/d.a * (2*d.a) = 2*dp := by field_simp; ring
    rw [he, abs_div, abs_of_pos hA, div_le_iff₀ hA, hm]
    linarith
  have hlog := abs_log_of_close474 (N/(2*d.a)) (dp/d.a) ht0 hthalf hclose
  have hsplit : KWEnergyStepC3PtDiff402.hKnot d j q =
      KWEnergyStepC3P7Grade441.residual d j q + Real.log (N/(2*d.a)) := by
    have l1 : Real.log (2*d.a*q.2.2*Rp c q) = Real.log (2*d.a) + Real.log q.2.2 + Real.log (Rp c q) := by
      rw [Real.log_mul (mul_pos hA hy).ne' hRpos.ne', Real.log_mul hA.ne' hy.ne']
    have l2 : Real.log (q.2.2*Rp c q) = Real.log q.2.2 + Real.log (Rp c q) :=
      Real.log_mul hy.ne' hRpos.ne'
    have l3 : Real.log (N/(2*d.a)) = Real.log N - Real.log (2*d.a) :=
      Real.log_div hNpos.ne' hA.ne'
    unfold KWEnergyStepC3PtDiff402.hKnot KWEnergyStepC3P7Grade441.residual
    rw [l1, l2, l3]
    ring
  rw [hsplit]
  calc |KWEnergyStepC3P7Grade441.residual d j q + Real.log (N/(2*d.a))|
      ≤ |KWEnergyStepC3P7Grade441.residual d j q| + |Real.log (N/(2*d.a))| := abs_add _ _
    _ ≤ eta + 2*dp/d.a := by rw [h2]; linarith

end KWAssembly474
