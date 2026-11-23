import Drop420

set_option autoImplicit false

namespace KWF405S2Bound150
open KWTargetApproximation KWMinimumTarget KWEnergyStepC3AK083N361
open KWEnergyStepC3F012Drop420

/-- The frozen MODEL-CONTRACT, including its value on the knot axis. -/
noncomputable def m (d : Data) (j : Fin 2) (q : KWCoordinateLaplacian.Point) : ℝ :=
  Real.log ‖zc q + (center d j : ℂ)‖ + Real.log (q.2.2 * Rp (center d j) q)

theorem center_sq (d : Data) (j : Fin 2) : (center d j)^2 = d.a^2 := by
  unfold center
  split_ifs <;> ring

theorem radius_sq (p : ℝ) (q : KWCoordinateLaplacian.Point) :
    (Rp p q)^2 = (q.1-p)^2 + q.2.1^2 + q.2.2^2 := by
  unfold Rp zeta
  rw [Real.sq_sqrt (add_nonneg (Complex.normSq_nonneg _) (sq_nonneg _))]
  simp only [Complex.normSq_apply]
  ring

theorem other_sq (p : ℝ) (q : KWCoordinateLaplacian.Point) :
    ‖zc q + (p : ℂ)‖^2 = (q.1+p)^2 + q.2.1^2 := by
  rw [Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, zc, add_zero]
  ring

/-- Closed-cap geometry, before logarithms. Only positive separation is used. -/
theorem cap_geometry (d : Data) (ha : 0 < d.a) (j : Fin 2)
    (q : KWCoordinateLaplacian.Point) (hR : Rp (center d j) q ≤ d.a) :
    0 < ‖zc q + (center d j : ℂ)‖ ∧
      0 ≤ q.2.2^2 / ‖zc q + (center d j : ℂ)‖^2 ∧
      q.2.2^2 / ‖zc q + (center d j : ℂ)‖^2 ≤ 1 := by
  have hRn : 0 ≤ Rp (center d j) q := Real.sqrt_nonneg _
  have hcap : (q.1-center d j)^2 + q.2.1^2 + q.2.2^2 ≤ d.a^2 := by
    rw [← radius_sq]
    nlinarith
  have hp := center_sq d j
  have hn := other_sq (center d j) q
  have haN : d.a^2 ≤ ‖zc q + (center d j : ℂ)‖^2 := by
    nlinarith [sq_nonneg q.1, sq_nonneg q.2.1, sq_nonneg q.2.2]
  have hyA : q.2.2^2 ≤ d.a^2 := by
    nlinarith [sq_nonneg (q.1-center d j), sq_nonneg q.2.1]
  have hN : 0 < ‖zc q + (center d j : ℂ)‖ := by
    nlinarith [norm_nonneg (zc q + (center d j : ℂ))]
  refine ⟨hN, div_nonneg (sq_nonneg _) (sq_nonneg _), ?_⟩
  exact (div_le_one (sq_pos_of_pos hN)).2 (hyA.trans haN)

/-- Literal S2 witness applied at time zero, retaining the original witness. -/
theorem spatial_S2 (d : Data) (M : ℝ)
    (hM : ∀ p ∈ KWTargetPerturbation.halfSpace,
      |U d p - Real.log (p 3 * distanceProduct d p)| ≤ M)
    (q : KWCoordinateLaplacian.Point) (hy : 0 < q.2.2) :
    |d.scalar q - Real.log (q.2.2 *
      (Rp (center d 0) q * Rp (center d 1) q))| ≤ M := by
  have h := hM ![0, q.1, q.2.1, q.2.2] (by simpa [KWTargetPerturbation.halfSpace])
  simpa [U, KWScalarCoordinateBridge.liftSpatial, KWScalarCoordinateBridge.spatialPoint,
    distanceProduct, distance, Rp, zeta, Complex.normSq_apply, pow_two] using h

theorem radius_pos (p : ℝ) (q : KWCoordinateLaplacian.Point) (hy : 0 < q.2.2) :
    0 < Rp p q := by
  apply Real.sqrt_pos.2
  exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (sq_pos_of_pos hy)

theorem distance_product_pair (d : Data) (j : Fin 2) (q : KWCoordinateLaplacian.Point) :
    Rp (center d 0) q * Rp (center d 1) q =
      Rp (center d j) q * Rp (-center d j) q := by
  fin_cases j <;> simp [center, mul_comm]

theorem other_radius (p : ℝ) (q : KWCoordinateLaplacian.Point) :
    Rp (-p) q = Real.sqrt (‖zc q + (p : ℂ)‖^2 + q.2.2^2) := by
  rw [other_sq]
  unfold Rp zeta
  congr 1
  simp only [Complex.normSq_apply]
  ring

/-- Pure positive-real identity: the coefficient 1/2 comes from the square root. -/
theorem log_gap (y R N : ℝ) (hy : 0 < y) (hR : 0 < R) (hN : 0 < N) :
    Real.log (y * (R * Real.sqrt (N^2 + y^2))) -
      (Real.log N + Real.log (y*R)) =
        (1/2 : ℝ) * Real.log (1 + y^2 / N^2) := by
  have hS : 0 < N^2 + y^2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hN) (sq_nonneg _)
  have hid : 1 + y^2 / N^2 = (N^2 + y^2) / N^2 := by
    field_simp
  rw [← mul_assoc, Real.log_mul (mul_pos hy hR).ne' (Real.sqrt_pos.2 hS).ne',
    Real.log_sqrt hS.le, hid, Real.log_div hS.ne' (sq_pos_of_pos hN).ne', Real.log_pow]
  norm_num
  ring

theorem model_gap (d : Data) (ha : 0 < d.a) (j : Fin 2)
    (q : KWCoordinateLaplacian.Point) (hy : 0 < q.2.2)
    (hR : Rp (center d j) q ≤ d.a) :
    Real.log (q.2.2 * (Rp (center d 0) q * Rp (center d 1) q)) - m d j q =
      (1/2 : ℝ) * Real.log (1 + q.2.2^2 / ‖zc q + (center d j : ℂ)‖^2) := by
  rw [distance_product_pair d j, other_radius]
  exact log_gap _ _ _ hy (radius_pos _ _ hy) (cap_geometry d ha j q hR).1

theorem model_bound (d : Data) (ha : 0 < d.a) (M : ℝ)
    (hM : ∀ p ∈ KWTargetPerturbation.halfSpace,
      |U d p - Real.log (p 3 * distanceProduct d p)| ≤ M)
    (j : Fin 2) (q : KWCoordinateLaplacian.Point) (hy : 0 < q.2.2)
    (hR : Rp (center d j) q ≤ d.a) : |d.scalar q - m d j q| ≤ Mp M := by
  obtain ⟨hN, hratio0, hratio1⟩ := cap_geometry d ha j q hR
  have hlog0 : 0 ≤ Real.log (1 + q.2.2^2 / ‖zc q + (center d j : ℂ)‖^2) :=
    Real.log_nonneg (by linarith)
  have hlog2 : Real.log (1 + q.2.2^2 / ‖zc q + (center d j : ℂ)‖^2) ≤ Real.log 2 :=
    Real.log_le_log (by linarith) (by linarith)
  have hsplit : d.scalar q - m d j q =
      (d.scalar q - Real.log (q.2.2 * (Rp (center d 0) q * Rp (center d 1) q))) +
        (1/2 : ℝ) * Real.log (1 + q.2.2^2 / ‖zc q + (center d j : ℂ)‖^2) := by
    linarith [model_gap d ha j q hy hR]
  rw [hsplit]
  calc
    _ ≤ |d.scalar q - Real.log (q.2.2 * (Rp (center d 0) q * Rp (center d 1) q))| +
        |(1/2 : ℝ) * Real.log (1 + q.2.2^2 / ‖zc q + (center d j : ℂ)‖^2)| := abs_add _ _
    _ ≤ Mp M := by
      rw [abs_of_nonneg (mul_nonneg (by norm_num) hlog0)]
      unfold Mp
      linarith [spatial_S2 d M hM q hy]

/-- Exact frozen export: one original S2 witness, before both centers and all points. -/
theorem same_witness (d : Data) (hd : ValidData d) (hs : S2 d) :
    ∃ M : ℝ, 0 ≤ M ∧
      (∀ p ∈ KWTargetPerturbation.halfSpace,
        |U d p - Real.log (p 3 * distanceProduct d p)| ≤ M) ∧
      (∀ j : Fin 2, ∀ q : KWCoordinateLaplacian.Point, 0 < q.2.2 →
        Rp (center d j) q ≤ d.a → |d.scalar q - m d j q| ≤ Mp M) := by
  obtain ⟨M, hM0, hM⟩ := hs
  exact ⟨M, hM0, hM, model_bound d hd.1 M hM⟩

end KWF405S2Bound150
