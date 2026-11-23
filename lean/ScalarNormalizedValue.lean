import ScalarNormalizedGeometry

noncomputable section
namespace KWScalarNormalizedValue
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget
open KWA3ScalarRescaleDefs KWA3EndStaticCoefficient KWScalarNormalizedGeometry
open KWA3ScalarForcingHolder (scalarBall)

def normalizedScalar (d : Data) (p : Point) (z : Spatial) : ℝ :=
  U d (transversePoint p (p 3) z) - Real.log (p 3*distanceProduct d p)

theorem logarithmic_model_variation (d : Data) (p : Point) (hp : p ∈ halfSpace)
    (z : Spatial) (hz : z ∈ scalarBall) :
    |Real.log ((transversePoint p (p 3) z) 3 *
      distanceProduct d (transversePoint p (p 3) z)) -
      Real.log (p 3 * distanceProduct d p)| ≤ Real.log 8 := by
  let q := transversePoint p (p 3) z
  have hy : 0 < p 3 := hp
  obtain ⟨hq,hscale,hupper⟩ := KWA3ScalarHeightBalls.transverse_height_bounds p hy z hz
  have hpD := distanceProduct_pos d p hp
  have hqD := distanceProduct_pos d q hq
  obtain ⟨hDl,hDu⟩ := product_comparison d p z hz
  have ha : 0 < p 3 * distanceProduct d p := mul_pos hy hpD
  have hb : 0 < q 3 * distanceProduct d q := mul_pos hq hqD
  have hl : p 3 * distanceProduct d p / 8 ≤ q 3 * distanceProduct d q := by
    have hm := mul_le_mul
      (show p 3/2 ≤ q 3 by dsimp [q]; linarith)
      hDl (div_nonneg hpD.le (by norm_num)) hq.le
    nlinarith
  have hu : q 3 * distanceProduct d q ≤ 8 * (p 3 * distanceProduct d p) := by
    have hm := mul_le_mul
      (show q 3 ≤ 2*p 3 by dsimp [q]; linarith)
      hDu hqD.le (by positivity)
    nlinarith
  have hlogl := Real.log_le_log (div_pos ha (by norm_num)) hl
  have hlogu := Real.log_le_log hb hu
  rw [Real.log_div ha.ne' (by norm_num)] at hlogl
  rw [Real.log_mul (by norm_num) ha.ne'] at hlogu
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- One value bound for every physical center, including the whole far end.
Only S2 enters; the normalization uses the model at the fixed center. -/
theorem uniform_normalized_value (d : Data) (hS2 : S2 d) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ p ∈ halfSpace, ∀ z ∈ scalarBall,
      |normalizedScalar d p z| ≤ A := by
  obtain ⟨M,hM,hbound⟩ := hS2
  refine ⟨M+Real.log 8,add_nonneg hM (Real.log_nonneg (by norm_num)),?_⟩
  intro p hp z hz
  have hq := (KWA3ScalarHeightBalls.transverse_height_bounds p hp z hz).1
  have h1 := hbound _ hq
  have h2 := logarithmic_model_variation d p hp z hz
  have ht := abs_add
    (U d (transversePoint p (p 3) z) - Real.log
      ((transversePoint p (p 3) z) 3*distanceProduct d (transversePoint p (p 3) z)))
    (Real.log ((transversePoint p (p 3) z) 3*distanceProduct d (transversePoint p (p 3) z)) -
      Real.log (p 3*distanceProduct d p))
  rw [sub_add_sub_cancel] at ht
  exact ht.trans (add_le_add h1 h2)

end KWScalarNormalizedValue
