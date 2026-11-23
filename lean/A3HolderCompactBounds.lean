import A3BoundaryDecayControl
import A3LocalizedCoefficient
import A3HeightWeightedForcing

noncomputable section
namespace KWA3HolderCompactBounds
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy
open KWA3EuclideanCoordinates KWA3BoundaryDecayControl KWA3LocalizedCoefficient
open KWA3HeightForcingLp KWA3HeightSourceRescale KWA3HeightBallWeight Set Metric

theorem weight_le_height_power (nu h : ℝ) (hnu : 0 ≤ nu) (hh : 0 < h) :
    weight nu h ≤ h^nu := by
  apply Real.rpow_le_rpow (by positivity) _ hnu
  apply (div_le_iff₀ (by linarith : 0 < 1+h)).mpr
  nlinarith [sq_nonneg h]

theorem rescaled_height_upper (p z : Point) (hp : p∈halfSpace)
    (hz : z∈normalizedBall) : (p+(p 3) • z) 3 ≤ (5/4 : ℝ)*p 3 := by
  have hn : ‖z‖ < (1/4 : ℝ) := by
    simpa only [mem_ball,dist_zero_right] using euclideanBall_subset_ball 0 (1/4) hz
  have hc : |z 3| < (1/4 : ℝ) := (norm_le_pi_norm z 3).trans_lt hn
  have hh : 0 < p 3 := hp
  change p 3+p 3*z 3 ≤ _
  nlinarith [mul_le_mul_of_nonneg_left (abs_lt.mp hc).2.le hh.le]

/-- Only the existing quantitative C0 conclusion is consumed. A compact
enlargement and smaller height cap supply its bound at every rescaled point.
No Hölder estimate is assumed, and the actual coefficient norm is retained. -/
theorem compact_rescaled_values (v : Correction) (nu : ℝ) (hnu : 0 ≤ nu)
    (hv : CompactHeightControl v nu) (K : Set BoundaryPoint) (hK : IsCompact K) :
    ∃ A : ℝ,0≤A ∧ ∃ eta : ℝ,0<eta ∧ eta≤1 ∧
      ∀p∈halfSpace,boundaryPoint p∈K → p 3<eta → ∀z∈normalizedBall,
        ‖p 3 • correctionValue v (p+(p 3) • z)‖ ≤ A*(p 3)^nu := by
  obtain ⟨R,hR,hKR,hpoints⟩ := compact_window_localization K hK 1 (by norm_num)
  obtain ⟨C,hC,eta,heta,hbound⟩ := hv (enlargedBoundaryWindow R 1)
    (enlargedBoundaryWindow_compact R 1)
  let A := 2*‖coordinateState‖*C*(5/4 : ℝ)^nu
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨A,hA,min 1 (eta/2),lt_min zero_lt_one (by positivity),min_le_left _ _,?_⟩
  intro p hp hpK hpc z hz
  have hh : 0 < p 3 := hp
  obtain ⟨hwindow,_,hy,hscale⟩ := hpoints p hp hpK
    (hpc.trans_le (min_le_left _ _)).le z hz
  have hup := rescaled_height_upper p z hp hz
  have hcap : (p+(p 3) • z) 3 < eta := by
    have he := hpc.trans_le (min_le_right 1 (eta/2))
    linarith
  have hq := hbound _ hy hwindow hcap
  have hn : ‖correctionValue v (p+(p 3) • z)‖ ≤
      ‖coordinateState‖*‖euclideanState (correctionValue v (p+(p 3) • z))‖ := by
    simpa only [coordinateState_euclideanState] using
      coordinateState.le_opNorm (euclideanState (correctionValue v (p+(p 3) • z)))
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hh]
  calc
    _ ≤ p 3*(‖coordinateState‖*‖euclideanState (correctionValue v (p+(p 3) • z))‖) :=
      mul_le_mul_of_nonneg_left hn hh.le
    _ ≤ 2*‖coordinateState‖*((p+(p 3) • z) 3*
        ‖euclideanState (correctionValue v (p+(p 3) • z))‖) := by
      nlinarith [mul_le_mul_of_nonneg_right hscale
        (mul_nonneg (norm_nonneg coordinateState)
          (norm_nonneg (euclideanState (correctionValue v (p+(p 3) • z)))))]
    _ ≤ 2*‖coordinateState‖*(C*weight nu ((p+(p 3) • z) 3)) :=
      mul_le_mul_of_nonneg_left hq (by positivity)
    _ ≤ 2*‖coordinateState‖*(C*((5/4 : ℝ)^nu*weight nu (p 3))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (weight_comparison nu _ _ hnu hh hy hup) hC) (by positivity)
    _ = A*weight nu (p 3) := by dsimp [A]; ring
    _ ≤ A*(p 3)^nu := mul_le_mul_of_nonneg_left (weight_le_height_power nu _ hnu hh) hA

end KWA3HolderCompactBounds
