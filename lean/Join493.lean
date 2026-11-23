import Geometry493
set_option autoImplicit false
noncomputable section
namespace KWP3493
open KWP7Ball459 KWTargetApproximation KWMinimumTarget KWA3StaticSlices
open KWEnergyStepC3H2Model315 KWEnergyStepC3H2Model315.EP45Typed446
open KWEnergyStepC3H2Model315.EP45S1464 KWEnergyStepC3S7Lean246

theorem far_ball_bounds (d : Data) (A Rs : ℝ) (ha : 0 < d.a)
    (hA : 0 ≤ A) (hRs : 4 * d.a ≤ Rs)
    (hS : ScalarSmooth d) (h1 : S1 d) (hDec : ScalarDecay d A Rs)
    (z : SpatialPoint) (hy : 0 < z 2) (hr : EP6Typed432.r1s A Rs ≤ rad z)
    (q : Space) (hq : q ∈ Metric.closedBall (center z) (z 2 / 4)) :
    |diffE d q| ≤ (4 / 3) * (A * Rs / rad z) ∧
    (q 2)^2 * |KWCoordinateLaplacian.laplacian (KWEP2479.diff d) (point q)| ≤
      8 * (A * Rs / rad z) + 16 * (d.a^2 / (rad z)^2) := by
  have hRs0 : 0 < Rs := by linarith
  have hr43 : (4 / 3) * Rs ≤ rad z :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hRs0.le).trans hr
  have hr83 : (8 * A / 3) * Rs ≤ rad z :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hRs0.le).trans hr
  have hR : 0 < rad z := by linarith
  obtain ⟨hqy, hqr⟩ := ball_geometry z hy q hq
  have hqy0 : 0 < q 2 := by linarith
  have hqr0 : 0 < rad (spatial q) := by linarith
  have hqRs : Rs ≤ rad (spatial q) := by linarith
  have hqar : d.a ≤ rad (spatial q) := by linarith
  have hdec := hDec (spatial q) hqy0 hqRs
  rw [← diffE_insert] at hdec
  have hdec' : |diffE d q| ≤ (4 / 3) * (A * Rs / rad z) := by
    apply hdec.trans
    have hi : A * Rs / rad (spatial q) ≤ A * Rs / (3 * rad z / 4) :=
      div_le_div_of_nonneg_left (mul_nonneg hA hRs0.le) (by positivity) hqr
    convert hi using 1 <;> field_simp <;> ring
  have hsmall : |diffE d q| ≤ 1 / 2 := by
    apply hdec'.trans
    rw [← mul_div_assoc, div_le_iff₀ hR]
    linarith
  have hratio : d.a^2 / (rad (spatial q))^2 ≤ (16 / 9) * (d.a^2 / (rad z)^2) := by
    have hsq : (3 * rad z / 4)^2 ≤ (rad (spatial q))^2 :=
      pow_le_pow_left₀ (by positivity) hqr 2
    have hi := div_le_div_of_nonneg_left (sq_nonneg d.a) (by positivity : 0 < (3 * rad z / 4)^2) hsq
    convert hi using 1 <;> field_simp <;> ring
  have hep := ep2_diffE d hS h1 q ha hqy0 hqar hsmall
  refine ⟨hdec', ?_⟩
  linear_combination hep + 6 * hdec' + 9 * hratio

theorem ep4f_of_P3 (d : Data) (A Rs : ℝ) (ha : 0 < d.a)
    (hA : 0 ≤ A) (hRs : 4 * d.a ≤ Rs)
    (hS : ScalarSmooth d) (h1 : S1 d) (hDec : ScalarDecay d A Rs)
    (hP : KWP7Ball459.P7BallProp) (hT : DiffTransport d) : EP4F d A Rs := by
  intro z hy hr
  have hRs0 : 0 < Rs := by linarith
  have hR : 0 < rad z := by
    have h := (mul_le_mul_of_nonneg_right (le_max_left (4 / 3) (8 * A / 3)) hRs0.le).trans hr
    linarith
  let E := (4 / 3 : ℝ) * (A * Rs / rad z)
  let L := 8 * (A * Rs / rad z) + 16 * (d.a^2 / (rad z)^2)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hd : BallData (diffE d) (center z) (z 2 / 4) E (16 * L / (9 * (z 2)^2)) := by
    refine ⟨{q : Space | 0 < q 2}, ?_, ?_, hT.1, hE, by positivity, ?_, ?_⟩
    · exact isOpen_lt continuous_const (EuclideanSpace.proj 2).continuous
    · intro q hq
      have h := (ball_geometry z hy q hq).1
      change 0 < q 2
      linarith
    · intro q hq
      exact (far_ball_bounds d A Rs ha hA hRs hS h1 hDec z hy hr q hq).1
    · intro q hq
      have hqy := (ball_geometry z hy q hq).1
      have hqy0 : 0 < q 2 := by linarith
      rw [hT.2.1 q hqy0]
      have hb := (far_ball_bounds d A Rs ha hA hRs hS h1 hDec z hy hr q hq).2
      have hsq : (3 * z 2 / 4)^2 ≤ (q 2)^2 := pow_le_pow_left₀ (by positivity) hqy 2
      have hm := mul_le_mul_of_nonneg_right hsq
        (abs_nonneg (KWCoordinateLaplacian.laplacian (KWEP2479.diff d) (point q)))
      rw [le_div_iff₀ (by positivity : 0 < 9 * (z 2)^2)]
      dsimp [L] at *
      nlinarith
  have hp := P3_scale hP (diffE d) (center z) (z 2) E L hy hd
  rw [hT.2.2 z hy] at hp
  have hf := constants_finish (A * Rs / rad z) (d.a^2 / (rad z)^2) (z 2 * GF d z)
    (by positivity) (by positivity) hp
  convert hf using 1 <;> ring

theorem s8_of_P3 (d : Data) (R0 C2 A Rs : ℝ) (hMW : MW43 C2)
    (ha : 0 < d.a) (hA : 0 ≤ A) (hRs : 4 * d.a ≤ Rs)
    (hS : ScalarSmooth d) (h1 : S1 d) (hDec : ScalarDecay d A Rs)
    (hP : KWP7Ball459.P7BallProp) (hT : DiffTransport d)
    (hR0 : EP6Typed432.r1s A Rs ≤ R0)
    (hEA1 : 4 * C2 * ((53 * A * Rs + 10 * d.a) / R0) ≤ 1) :
    KWEnergyStepC3S8Lean297.S8Concl d R0 (2 * C2) :=
  Controls464.S8Concl_of_MW43_EP4F_ScalarDecay d R0 C2 A Rs hMW ha hA hRs hS hDec
    (ep4f_of_P3 d A Rs ha hA hRs hS h1 hDec hP hT) hR0 hEA1

end KWP3493
