import KerRealRemovableLocal780

set_option autoImplicit false
noncomputable section
namespace KerRealRemovableBounded780
open KWSequential713 KWA3StaticSlices KWA3SliceCore KWTargetApproximation
open KerRealStep5RowA7Removable780 KerRealRemovableLocal780 Filter
open scoped Topology ContDiff

/-- The energy identity even survives totalized division on the divisor.
    Thus the nonzero guard of the earlier off-divisor identity is redundant. -/
theorem quotient_energy_total (d : Data) (b : SpatialPoint → PairValue) (z : SpatialPoint) :
    (muQuotient d b z 0)^2+(muQuotient d b z 1)^2 =
      ((b z 0)^2+(b z 1)^2)/(2*((polyP d z)^2+(polyQ z)^2)) := by
  by_cases h : (polyP d z)^2+(polyQ z)^2 = 0
  · rw [quotient_on_divisor d b z h]
    simp [h]
  · exact quotient_energy d b z h

theorem quotient_energy_bound_root (d : Data) (b : SpatialPoint → PairValue)
    (z : SpatialPoint) (r : ℝ) (hr : r = d.a ∨ r = -d.a)
    (h : (polyP d z)^2+(polyQ z)^2 ≠ 0) (C A : ℝ) (hA : 0 < A)
    (hb : (b z 0)^2+(b z 1)^2 ≤ C*((z 0-r)^2+(z 1)^2))
    (hfar : A ≤ (z 0+r)^2+(z 1)^2) (hC : 0 ≤ C) :
    (muQuotient d b z 0)^2+(muQuotient d b z 1)^2 ≤ C/(2*A) := by
  have hD : 0 < (polyP d z)^2+(polyQ z)^2 :=
    lt_of_le_of_ne (by positivity) (Ne.symm h)
  have hfact : (polyP d z)^2+(polyQ z)^2 =
      ((z 0-r)^2+(z 1)^2)*((z 0+r)^2+(z 1)^2) := by
    rcases hr with rfl | rfl <;> unfold polyP polyQ <;> ring
  rw [quotient_energy d b z h]
  apply (div_le_div_iff₀ (by positivity : 0 < 2*((polyP d z)^2+(polyQ z)^2))
    (by positivity : 0 < 2*A)).mpr
  have hnear : 0 ≤ (z 0-r)^2+(z 1)^2 := by positivity
  have hf := mul_le_mul_of_nonneg_left hfar hnear
  rw [← hfact] at hf
  have hbA := mul_le_mul_of_nonneg_right hb hA.le
  have hfC := mul_le_mul_of_nonneg_left hf hC
  nlinarith

/-- Local boundedness at either strand, uniformly in the height parameter locally.
    Only the original smoothness and line-vanishing hypotheses are consumed. -/
theorem quotient_locally_bounded (d : Data) (ha : 0 < d.a)
    (b : SpatialPoint → PairValue) (hb : PairSmooth b)
    (hvan : ∀ y : ℝ, 0 < y → b ![d.a,0,y] = 0 ∧ b ![-d.a,0,y] = 0)
    (r : ℝ) (hr : r = d.a ∨ r = -d.a) (y : ℝ) (hy : 0 < y) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ z : SpatialPoint in 𝓝 (![r,0,y] : SpatialPoint),
      ‖muQuotient d b z‖ ≤ B := by
  have hrne : r ≠ 0 := by rcases hr with rfl | rfl <;> linarith
  have hr2 : 0 < r^2 := by positivity
  have hline : ∀ s : ℝ, 0 < s → b ![r,0,s] = 0 := by
    intro s hs
    rcases hr with rfl | rfl
    · exact (hvan s hs).1
    · exact (hvan s hs).2
  obtain ⟨C, hC, hCb⟩ := local_line_energy_bound b hb r y hy hline
  have hcont : Continuous (fun z : SpatialPoint => (z 0+r)^2+(z 1)^2) :=
    (((continuous_apply (0 : Fin 3)).add continuous_const).pow 2).add
      ((continuous_apply (1 : Fin 3)).pow 2)
  have hfar : ∀ᶠ z : SpatialPoint in 𝓝 (![r,0,y] : SpatialPoint),
      r^2 ≤ (z 0+r)^2+(z 1)^2 := by
    have hopen : IsOpen {z : SpatialPoint | r^2 < (z 0+r)^2+(z 1)^2} :=
      isOpen_lt continuous_const hcont
    have hp : (![r,0,y] : SpatialPoint) ∈ {z | r^2 < (z 0+r)^2+(z 1)^2} := by
      change r^2 < (r+r)^2+0^2
      nlinarith
    have he : ∀ᶠ z : SpatialPoint in 𝓝 (![r,0,y] : SpatialPoint),
        r^2 < (z 0+r)^2+(z 1)^2 := hopen.mem_nhds hp
    exact he.mono (fun _ hz => hz.le)
  have hB : 0 ≤ C/(2*r^2) := by positivity
  refine ⟨Real.sqrt (C/(2*r^2)), Real.sqrt_nonneg _, ?_⟩
  filter_upwards [hCb, hfar] with z hz hf
  have hsq : (muQuotient d b z 0)^2+(muQuotient d b z 1)^2 ≤ C/(2*r^2) := by
    by_cases hd : (polyP d z)^2+(polyQ z)^2 = 0
    · rw [quotient_on_divisor d b z hd]
      simpa using hB
    · exact quotient_energy_bound_root d b z r hr hd C (r^2) hr2 hz hf hC
  have hnorm : ‖muQuotient d b z‖^2 =
      (muQuotient d b z 0)^2+(muQuotient d b z 1)^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [Fin.sum_univ_two, Real.norm_eq_abs]
  rw [← hnorm] at hsq
  nlinarith [Real.sq_sqrt hB, Real.sqrt_nonneg (C/(2*r^2)), norm_nonneg (muQuotient d b z)]

end KerRealRemovableBounded780
