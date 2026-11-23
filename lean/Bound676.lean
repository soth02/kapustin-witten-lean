import Distance676
set_option autoImplicit false
noncomputable section
namespace KWHBar676
open KWTargetApproximation KWScalarEnd124

theorem log_comparison (d : Data) (p : KWTargetPerturbation.Point)
    (ha : 0 < d.a) (hy : 0 < p 3)
    (hr : 4*d.a ≤ rad (p 1) (p 2) (p 3)) :
    |Real.log (p 3 * distanceProduct d p) - u2 (p 1) (p 2) (p 3)| ≤ Real.log 2 := by
  let r := rad (p 1) (p 2) (p 3)
  let D := distanceProduct d p
  let F := p 3 * ((p 1)^2 + (p 2)^2) + 4*(p 3)^3/3
  have hr0 : 0 ≤ r := rad_nonneg _ _ _
  have hr2 : r^2 = (p 1)^2 + (p 2)^2 + (p 3)^2 := rad_sq _ _ _
  obtain ⟨hl, hu⟩ := distance_comparison d p ha.le (by linarith)
  change r^2-d.a^2 ≤ D at hl
  change D ≤ r^2+d.a^2 at hu
  have hsize : 16*d.a^2 ≤ r^2 := by dsimp [r] at *; nlinarith
  have hD : 0 < D := by nlinarith [sq_pos_of_pos ha]
  have hF : 0 < F := by dsimp [F]; positivity
  have hT : 0 < p 3 * D := mul_pos hy hD
  have hlow : (p 1)^2+(p 2)^2+4*(p 3)^2/3 ≤ 2*D := by
    nlinarith [sq_nonneg (p 1),sq_nonneg (p 2),sq_nonneg (p 3)]
  have hupp : D ≤ 2*((p 1)^2+(p 2)^2+4*(p 3)^2/3) := by
    nlinarith [sq_nonneg (p 1),sq_nonneg (p 2),sq_nonneg (p 3)]
  have hFT : F ≤ 2*(p 3*D) := by
    have h := mul_le_mul_of_nonneg_left hlow hy.le
    dsimp [F]; nlinarith only [h]
  have hTF : p 3*D ≤ 2*F := by
    have h := mul_le_mul_of_nonneg_left hupp hy.le
    dsimp [F]; nlinarith only [h]
  have hlogFT := Real.log_le_log hF hFT
  have hlogTF := Real.log_le_log hT hTF
  rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (ne_of_gt hT)] at hlogFT
  rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (ne_of_gt hF)] at hlogTF
  change |Real.log (p 3*D)-Real.log F| ≤ Real.log 2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- C2's literal replacement is true; this stronger export also supplies L2. -/
theorem scalar_bound_two (d : Data) (M : ℝ) (ha : 0 < d.a) (hM : 0 ≤ M)
    (hS2 : ∀ p ∈ KWTargetPerturbation.halfSpace,
      |U d p - Real.log (p 3 * distanceProduct d p)| ≤ M) :
    ∀ p : KWCoordinateLaplacian.Point, 0 < p.2.2 →
      4*d.a ≤ rad p.1 p.2.1 p.2.2 →
      |d.scalar p-u2 p.1 p.2.1 p.2.2| ≤ M+Real.log 2 := by
  intro p hy hr
  let q : KWTargetPerturbation.Point := ![0,p.1,p.2.1,p.2.2]
  have hq : q ∈ KWTargetPerturbation.halfSpace := hy
  have hs := hS2 q hq
  have hb := log_comparison d q ha hy hr
  have he : U d q = d.scalar p := rfl
  rw [he] at hs
  have ht := abs_sub_le (d.scalar p) (Real.log (q 3 * distanceProduct d q))
    (u2 p.1 p.2.1 p.2.2)
  change |Real.log (q 3 * distanceProduct d q)-u2 p.1 p.2.1 p.2.2| ≤ Real.log 2 at hb
  linarith

theorem leaf2 : KWHBarRoute659.L2 := by
  intro d M ha hM hS2 p hy hr
  have h := scalar_bound_two d M ha hM hS2 p hy hr
  have hlog : Real.log 2 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
  linarith
end KWHBar676
