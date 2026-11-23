import EP2479
import Scale459
import Controls464

set_option autoImplicit false
noncomputable section
namespace KWP3493
open KWP7Ball459 KWTargetApproximation KWMinimumTarget KWA3StaticSlices
open KWEnergyStepC3H2Model315 KWEnergyStepC3H2Model315.EP45Typed446
open KWEnergyStepC3H2Model315.EP45S1464 KWEnergyStepC3S7Lean246

noncomputable def point (q : Space) : KWCoordinateLaplacian.Point := (q 0, q 1, q 2)
noncomputable def spatial (q : Space) : SpatialPoint := fun i => q i
noncomputable def center (z : SpatialPoint) : Space := (WithLp.equiv 2 _).symm z
noncomputable def diffE (d : Data) (q : Space) : ℝ := KWEP2479.diff d (point q)

theorem diffE_insert (d : Data) (q : Space) :
    diffE d q = U d (insertTime 0 (spatial q)) - U2 (insertTime 0 (spatial q)) :=
  KWEP2479.diff_insert d (spatial q)

-- The quarter-radius rescaling uses exactly the accepted unit-ball hypothesis.
theorem P3_scale (hP : KWP7Ball459.P7BallProp) (f : Space → ℝ) (Q : Space)
    (y E L : ℝ) (hy : 0 < y)
    (hd : BallData f Q (y / 4) E (16 * L / (9 * y ^ 2))) :
    y * ‖fderiv ℝ f Q‖ ≤ 12 * E + (10 / 9) * L := by
  have h := scaled_of_unit hP f Q (y / 4) E (16 * L / (9 * y ^ 2))
    (by positivity) hd
  have he : (y / 4) ^ 2 * (16 * L / (9 * y ^ 2)) = L / 9 := by
    field_simp
    <;> ring
  rw [show (5 / 2 : ℝ) * (y / 4) ^ 2 * (16 * L / (9 * y ^ 2)) =
      (5 / 2) * ((y / 4) ^ 2 * (16 * L / (9 * y ^ 2))) by ring, he] at h
  linarith

-- The accepted E_P2 on diff, with the pointwise typed-value transport explicit.
theorem ep2_diffE (d : Data) (hS : ScalarSmooth d) (h1 : S1 d)
    (q : Space) (ha : 0 < d.a) (hy : 0 < q 2)
    (hr : d.a ≤ rad (spatial q)) (hh : |diffE d q| ≤ 1 / 2) :
    (q 2)^2 * |KWCoordinateLaplacian.laplacian (KWEP2479.diff d) (point q)| ≤
      6 * |diffE d q| + 9 * d.a^2 / (rad (spatial q))^2 := by
  simpa only [diffE_insert] using KWEP2479.E_P2 d hS h1 (spatial q) ha hy hr hh

-- The single residual is the coordinate/derivative transport in 457 P3-scale.
-- It has no decay, ball bound, Poisson estimate, or EP4F conclusion hidden in it.
noncomputable def DiffTransport (d : Data) : Prop :=
  ContDiffOn ℝ 2 (diffE d) {q : Space | 0 < q 2} ∧
  (∀ q : Space, 0 < q 2 →
    KWP7Ball459.lap (diffE d) q =
      KWCoordinateLaplacian.laplacian (KWEP2479.diff d) (point q)) ∧
  (∀ z : SpatialPoint, 0 < z 2 →
    ‖fderiv ℝ (diffE d) (center z)‖ = GF d z)

end KWP3493
