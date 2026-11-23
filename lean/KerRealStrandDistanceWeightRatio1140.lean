import KerRealOddFourCurrent902

set_option autoImplicit false
noncomputable section
namespace KerRealStrandDistanceWeightRatio1140
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore
open KWTargetApproximation KWMinimumTarget

theorem distance_pos1140 (d : Data) (z : SpatialPoint) (hz : 0 < z 2) (j : Fin 2) :
    0 < distance d j (insertTime 0 z) := by
  change 0 < Real.sqrt ((z 0 - center d j)^2 + (z 1)^2 + (z 2)^2)
  apply Real.sqrt_pos.2
  nlinarith [sq_nonneg (z 0 - center d j), sq_nonneg (z 1)]

theorem distance_mono1140 (d : Data) (z : SpatialPoint) (s : ℝ)
    (hs : 0 < s) (hsy : s ≤ z 2) (j : Fin 2) :
    distance d j (insertTime 0 (liftHeight z s)) ≤ distance d j (insertTime 0 z) := by
  change Real.sqrt ((z 0 - center d j)^2 + (z 1)^2 + s^2) ≤
    Real.sqrt ((z 0 - center d j)^2 + (z 1)^2 + (z 2)^2)
  apply Real.sqrt_le_sqrt
  nlinarith

theorem product_pos1140 (d : Data) (z : SpatialPoint) (hz : 0 < z 2) :
    0 < distanceProduct d (insertTime 0 z) :=
  mul_pos (distance_pos1140 d z hz 0) (distance_pos1140 d z hz 1)

theorem weight_bounds1140 (d : Data) (M : ℝ)
    (hb : ∀ p ∈ KWTargetPerturbation.halfSpace,
      |U d p - Real.log (p 3 * distanceProduct d p)| ≤ M)
    (z : SpatialPoint) (hz : 0 < z 2) :
    Real.exp (-M) * (z 2 * distanceProduct d (insertTime 0 z)) ≤ weight d z ∧
    weight d z ≤ Real.exp M * (z 2 * distanceProduct d (insertTime 0 z)) := by
  have hp : insertTime 0 z ∈ KWTargetPerturbation.halfSpace := by exact hz
  have h := (abs_le.mp (hb _ hp))
  have hprod := mul_pos hz (product_pos1140 d z hz)
  have hlo : -M + Real.log (z 2 * distanceProduct d (insertTime 0 z)) ≤
      U d (insertTime 0 z) := by simpa [insertTime] using (show
        -M + Real.log ((insertTime 0 z) 3 * distanceProduct d (insertTime 0 z)) ≤
          U d (insertTime 0 z) by linarith [h.1])
  have hhi : U d (insertTime 0 z) ≤ M + Real.log (z 2 * distanceProduct d (insertTime 0 z)) := by
    simpa [insertTime] using (show U d (insertTime 0 z) ≤
      M + Real.log ((insertTime 0 z) 3 * distanceProduct d (insertTime 0 z)) by linarith [h.2])
  constructor
  · simpa [weight, Real.exp_add, Real.exp_log hprod] using Real.exp_le_exp.mpr hlo
  · simpa [weight, Real.exp_add, Real.exp_log hprod] using Real.exp_le_exp.mpr hhi

theorem strand_distance_and_weight_ratio1140
    (d : Data) (hs2 : S2 d) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ z ∈ spatialH, ∀ s : ℝ, 0 < s → s ≤ z 2 →
        (∀ j : Fin 2,
          0 < distance d j (insertTime 0 (liftHeight z s)) ∧
          distance d j (insertTime 0 (liftHeight z s)) ≤ distance d j (insertTime 0 z)) ∧
        0 < distanceProduct d (insertTime 0 (liftHeight z s)) ∧
        distanceProduct d (insertTime 0 (liftHeight z s)) ≤ distanceProduct d (insertTime 0 z) ∧
        weight d (liftHeight z s) / weight d z ≤ Real.exp (2 * M) * (s / z 2) := by
  obtain ⟨M, hM, hb⟩ := hs2
  refine ⟨M, hM, ?_⟩
  intro z hz s hs hsy
  have hy : 0 < z 2 := hz
  have hls : (liftHeight z s) 2 = s := by rfl
  have hl : 0 < (liftHeight z s) 2 := by simpa only [hls] using hs
  have hp := product_pos1140 d (liftHeight z s) hl
  have hpy := product_pos1140 d z hy
  have hmono : distanceProduct d (insertTime 0 (liftHeight z s)) ≤
      distanceProduct d (insertTime 0 z) := by
    exact mul_le_mul (distance_mono1140 d z s hs hsy 0)
      (distance_mono1140 d z s hs hsy 1)
      (le_of_lt (distance_pos1140 d (liftHeight z s) hl 1))
      (le_of_lt (distance_pos1140 d z hy 0))
  refine ⟨fun j => ⟨distance_pos1140 d _ hl j, distance_mono1140 d z s hs hsy j⟩,
    hp, hmono, ?_⟩
  have hu := (weight_bounds1140 d M hb (liftHeight z s) hl).2
  have hd := (weight_bounds1140 d M hb z hy).1
  have he : Real.exp (2 * M) * Real.exp (-M) = Real.exp M := by
    rw [← Real.exp_add]
    congr 1
    ring
  have huw : weight d (liftHeight z s) ≤
      Real.exp M * (s * distanceProduct d (insertTime 0 z)) := by
    calc
      _ ≤ Real.exp M * (s * distanceProduct d (insertTime 0 (liftHeight z s))) := by
        simpa only [hls] using hu
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hmono hs.le) (Real.exp_pos M).le
  apply (div_le_iff₀ (KerRealOddFourCurrent902.weight_pos d z)).2
  apply (mul_le_mul_right hy).mp
  calc
    weight d (liftHeight z s) * z 2 ≤
        (Real.exp M * (s * distanceProduct d (insertTime 0 z))) * z 2 :=
      mul_le_mul_of_nonneg_right huw hy.le
    _ = (Real.exp (2 * M) * s) *
        (Real.exp (-M) * (z 2 * distanceProduct d (insertTime 0 z))) := by rw [← he]; ring
    _ ≤ (Real.exp (2 * M) * s) * weight d z :=
      mul_le_mul_of_nonneg_left hd (mul_pos (Real.exp_pos _) hs).le
    _ = (Real.exp (2 * M) * (s / z 2) * weight d z) * z 2 := by
      field_simp

end KerRealStrandDistanceWeightRatio1140
