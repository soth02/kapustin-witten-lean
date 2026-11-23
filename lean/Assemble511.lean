import Geometry511
import Strict511
set_option autoImplicit false
noncomputable section
namespace KWEHead511
open KWCoordinateLaplacian KWMinimumTarget KWRLap453 KWEJoin467 KWE2499
open scoped ContDiff

theorem bump_C2 (c : Point) (r e : ℝ) : ContDiff ℝ 2 (fun p => e*bump c r p) := by
  have hx : ContDiff ℝ 2 (fun q : Point => q.1) := contDiff_fst
  have hw : ContDiff ℝ 2 (fun q : Point => q.2.1) := contDiff_fst.comp contDiff_snd
  have hy : ContDiff ℝ 2 (fun q : Point => q.2.2) := contDiff_snd.comp contDiff_snd
  exact contDiff_const.mul (contDiff_const.sub ((((hx.sub contDiff_const).pow 2).add
    ((hw.sub contDiff_const).pow 2)).add ((hy.sub contDiff_const).pow 2)))

theorem pert_lap (c : Point) (r e : ℝ) (p : Point) :
    classicalLap (fun q => e*bump c r q) p = -(6*e) := by
  have he : (fun q => e*bump c r q) = (fun q => e*(r^2+1)+(-e)*sqDist q c) := by
    funext q; unfold bump; ring
  rw [he, lap_quadratic]; ring

theorem bump_bounds (c : Point) (r : ℝ) (p : Point) (hp : p ∈ eClosedBall c r) :
    1 ≤ bump c r p ∧ bump c r p ≤ r^2+1 := by
  have hsq : 0 ≤ sqDist p c := by
    unfold sqDist
    positivity
  change sqDist p c ≤ r^2 at hp
  unfold bump
  constructor <;> linarith

theorem epsilon_pos (n : ℕ) (hn : 2 ≤ n) : 0 < epsilon n := by
  have h0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  unfold epsilon
  positivity

theorem perturbation_small (n : ℕ) (hn : 2 ≤ n) (p : Point)
    (hp : p ∈ eClosedBall (center n) (radius n)) :
    |epsilon n*bump (center n) (radius n) p| < 1/(n:ℝ) := by
  have he := epsilon_pos n hn
  have hb := bump_bounds (center n) (radius n) p hp
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hden : 0 < (radius n)^2+2 := by positivity
  have hid : epsilon n * ((n:ℝ)*((radius n)^2+2)) = 1 := by
    unfold epsilon
    field_simp
  have hin : (n:ℝ)*(1/(n:ℝ)) = 1 := by field_simp
  rw [abs_of_pos (mul_pos he (by linarith : 0 < bump (center n) (radius n) p))]
  apply (mul_lt_mul_right hn0).mp
  have hm := mul_le_mul_of_nonneg_left hb.2 (le_of_lt (mul_pos he hn0))
  nlinarith [mul_pos he hn0]

theorem strict_barrier_step : StrictBarrierStep := by
  intro lo hi hB n hn
  have hC := (bump_C2 (center n) (radius n) (epsilon n)).contDiffOn (s := scalarHalfSpace)
  have hL : ContDiffOn ℝ 2 (lower lo n) scalarHalfSpace := hB.1.sub hC
  have hU : ContDiffOn ℝ 2 (KWEHead511.upper hi n) scalarHalfSpace := hB.2.1.add hC
  refine ⟨hL, hU, ?_⟩
  intro p hp
  have hpH := closedBall_halfSpace n hn hp
  have hl := rlap isOpen_scalarHalfSpace hB.1 hpH
  have hu := rlap isOpen_scalarHalfSpace hB.2.1 hpH
  have hc := rlap isOpen_scalarHalfSpace hC hpH
  have hll := (rlap isOpen_scalarHalfSpace hL hpH).1
  have huu := (rlap isOpen_scalarHalfSpace hU hpH).1
  have hq : 0 ≤ coefficient p := by rw [coefficient_eq]; positivity
  have he := (epsilon_pos n hn).le
  have hb := (bump_bounds (center n) (radius n) p hp).1
  have hshiftL : classicalLap (lower lo n) p = classicalLap lo p+6*epsilon n := by
    rw [← hll]
    change laplacian (fun q => lo q-(epsilon n*bump (center n) (radius n) q)) p = _
    rw [laplacian_sub hl.2 hc.2, hl.1, hc.1, pert_lap]
    ring
  have hshiftU : classicalLap (KWEHead511.upper hi n) p = classicalLap hi p-6*epsilon n := by
    rw [← huu]
    change laplacian (fun q => hi q+(epsilon n*bump (center n) (radius n) q)) p = _
    rw [laplacian_add hu.2 hc.2, hu.1, hc.1, pert_lap]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold KWEJoin467.residual
    rw [hshiftL]
    exact residual_lower_bound _ _ _ _ _ hq (by linarith) he (hB.2.2.2.1 p hpH)
  · unfold KWEJoin467.residual
    rw [hshiftU]
    exact residual_upper_bound _ _ _ _ _ hq (by linarith) he (hB.2.2.2.2 p hpH)
  · simpa [lower] using perturbation_small n hn p hp
  · simpa [KWEHead511.upper] using perturbation_small n hn p hp
end KWEHead511
