import A3HeightBallWeight

/-! Finite fixed-ball L3/L6 bounds for the actual height rescaling. The
pointwise bound is an explicit intermediate input, not a PDE or regularity
conclusion. The actual source theorem supplies that bound separately. -/
noncomputable section
namespace KWA3HeightForcingLp
open KWTargetPerturbation KWA3EuclideanCoordinates MeasureTheory Set Filter Metric
open scoped ENNReal Topology

def normalizedBall : Set Point := euclideanBall 0 (1/4)
def normalizedMeasure : Measure Point := volume.restrict normalizedBall

theorem normalizedBall_measurable : MeasurableSet normalizedBall := by
  have hc : Continuous (fun q : Point => (WithLp.equiv 2 Point).symm (q-0)) :=
    (PiLp.continuous_equiv_symm 2 (fun _ : Fin 4 => ℝ)).comp
      (continuous_id.sub continuous_const)
  exact (isOpen_lt hc.norm continuous_const).measurableSet

theorem normalizedBall_volume_finite : volume normalizedBall < ⊤ :=
  lt_of_le_of_lt (measure_mono
    ((euclideanBall_subset_ball (0 : Point) (1/4)).trans ball_subset_closedBall))
    (isCompact_closedBall (0 : Point) (1/4)).measure_lt_top

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The physical equation has forcing -e, hence the negative h squared.
All original physical coordinates are rescaled together. -/
def rescaledForcing (p : Point) (e : Point → E) (z : Point) : E :=
  (-(p 3)^2) • e (p+(p 3) • z)

theorem rescaledForcing_norm (p : Point) (e : Point → E) (z : Point) :
    ‖rescaledForcing p e z‖ = (p 3)^2 * ‖e (p+(p 3) • z)‖ := by
  simp only [rescaledForcing,norm_smul,Real.norm_eq_abs,abs_neg,
    abs_of_nonneg (sq_nonneg (p 3))]

omit [NormedSpace ℝ E] in
/-- Supremum control on the fixed ball gives every finite-exponent bound;
the finite volume factor is visible rather than absorbed in a new constant. -/
theorem fixed_ball_eLpNorm_bound (f : Point → E) (A : ℝ)
    (hb : ∀ z ∈ normalizedBall, ‖f z‖ ≤ A) (r : ℝ≥0∞) :
    eLpNorm f r normalizedMeasure ≤
      ENNReal.ofReal A * (volume normalizedBall) ^ r.toReal⁻¹ := by
  have he : ∀ᵐ z ∂normalizedMeasure, ‖f z‖ ≤ A := by
    filter_upwards [ae_restrict_mem normalizedBall_measurable] with z hz
    exact hb z hz
  simpa only [normalizedMeasure,Measure.restrict_apply_univ,mul_comm] using
    (eLpNorm_le_of_ae_bound (p := r) he)

theorem rescaled_forcing_L3_L6 (p : Point) (e : Point → E) (C rho : ℝ)
    (hb : ∀ z ∈ normalizedBall, ‖rescaledForcing p e z‖ ≤ C*rho*p 3) :
    eLpNorm (rescaledForcing p e) 3 normalizedMeasure ≤
      ENNReal.ofReal (C*rho*p 3) * (volume normalizedBall) ^ (1/3 : ℝ) ∧
    eLpNorm (rescaledForcing p e) 6 normalizedMeasure ≤
      ENNReal.ofReal (C*rho*p 3) * (volume normalizedBall) ^ (1/6 : ℝ) := by
  constructor
  · simpa only [ENNReal.toReal_ofNat,one_div] using fixed_ball_eLpNorm_bound _ _ hb 3
  · simpa only [ENNReal.toReal_ofNat,one_div] using fixed_ball_eLpNorm_bound _ _ hb 6

omit [NormedSpace ℝ E] in
/-- Measurability and the same explicit sup bound give genuine Lp membership.
Neither measurability nor finite volume is inferred from a bare norm bound. -/
theorem fixed_ball_memLp (f : Point → E) (A : ℝ)
    (hf : AEStronglyMeasurable f normalizedMeasure)
    (hb : ∀ z ∈ normalizedBall, ‖f z‖ ≤ A) (r : ℝ≥0∞) :
    MemLp f r normalizedMeasure := by
  refine ⟨hf,lt_of_le_of_lt (fixed_ball_eLpNorm_bound f A hb r) ?_⟩
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
      normalizedBall_volume_finite.ne)

/-- Nonzero scalar forcing fixture for the actual rescaling operation.
This is not a KW solution: it detects loss of the negative h-squared factor.
The unique expected value -4 can be mutated to -2 (or +4). -/
theorem forcing_height_two_fixture :
    rescaledForcing (fun _ => (2 : ℝ)) (fun _ => (1 : ℝ)) 0 = (-4 : ℝ) := by
  norm_num [rescaledForcing]

end KWA3HeightForcingLp
