import Input3NearActionSuppliers

open KWTargetPerturbation Input3PhysicalKernel Input3Shell Set
open MWLitSmoothCutoffAdmissibility1197
set_option autoImplicit false
noncomputable section
namespace Input3NearSlope

noncomputable def sizeWeight (i : Fin 5) (y r : ℝ) := if i=0 then (r⁻¹)^3 else y*(r⁻¹)^4
noncomputable def slopeWeight (i : Fin 5) (y r : ℝ) := if i=0 then (r⁻¹)^4 else y*(r⁻¹)^5

theorem scales (i : Fin 5) {y r : ℝ} (hy : 0<y) (hr : 0<r) :
    y^(-3:ℝ)*(r/y)^(-nu i) = sizeWeight i y r ∧
    y^(-3:ℝ)/y*(r/y)^(-nu i-1) = slopeWeight i y r := by
  have hpos := (div_pos hr hy).le
  by_cases hi : i=0 <;> simp only [nu,sizeWeight,slopeWeight,hi,if_true,if_false]
  all_goals
    constructor <;>
      norm_num1 <;>
      simp only [Real.rpow_neg hy.le,Real.rpow_neg hpos] <;>
      norm_cast <;> field_simp [hy.ne',hr.ne',div_pow] <;> ring

theorem size_slope (i : Fin 5) {y r : ℝ} (hr : 0<r) :
    sizeWeight i y r = r*slopeWeight i y r := by
  by_cases hi : i=0 <;> simp [sizeWeight,slopeWeight,hi] <;> field_simp [hr.ne'] <;> ring

theorem slope_nonneg (i : Fin 5) {y r : ℝ} (hy : 0≤y) (hr : 0≤r) : 0 ≤ slopeWeight i y r := by
  unfold slopeWeight
  split <;> positivity

theorem compare_slope (i : Fin 5) {y Y r R : ℝ} (hy : 0<y) (hr : 0<r) (hY : Y ≤ 2*y)
    (hR : r/4 ≤ R) : slopeWeight i Y R ≤ 2048*slopeWeight i y r := by
  have hp : 0<R := by linarith
  have hinv : R⁻¹ ≤ 4*r⁻¹ := by
    rw [← one_div,← div_eq_mul_inv]
    apply (div_le_div_iff₀ hp hr).mpr
    linarith
  by_cases hi : i=0
  · simp only [slopeWeight,if_pos hi]
    exact (pow_le_pow_left₀ (inv_nonneg.mpr hp.le) hinv 4).trans (by
      nlinarith only [pow_nonneg (inv_nonneg.mpr hr.le) 4])
  · simp only [slopeWeight,if_neg hi]
    calc
      _ ≤ (2*y)*(4*r⁻¹)^5 := mul_le_mul hY (pow_le_pow_left₀ (inv_nonneg.mpr hp.le) hinv 5)
        (pow_nonneg (inv_nonneg.mpr hp.le) 5) (by positivity)
      _ = _ := by ring

theorem cutoff_lipschitz {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc (0:ℝ) 1,
      |ζ t-ζ u| ≤ L*|t-u| := by
  have hc : Continuous (fun t : ℝ => ‖deriv ζ t‖) := (hζ.1.continuous_deriv (by simp)).norm
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image hc.continuousOn
  refine ⟨max 0 B,le_max_left _ _,?_⟩
  intro t ht u hu
  exact (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => hζ.1.differentiable (by simp) x)
    (fun x hx => (hB (mem_image_of_mem _ hx)).trans (le_max_right _ _)) hu ht

theorem ratio_change {p p' q : Point} (hp : p ∈ KWMW272.Slab) (hy' : 0<p' 3)
    (hsmall : rT p p' ≤ (1/1024)*p 3) (hr : rT p q ≤ p 3) :
    |rT p q/p 3-rT p' q/p' 3| ≤ 4*(rT p p'/p 3) := by
  let d := rT p p'
  let r := rT p q
  let R := rT p' q
  let y := p 3
  let Y := p' 3
  have hy : 0<y := hp.1
  have hY : 0<Y := hy'
  have ht := radius_triangle p p' q
  have ht' := radius_triangle p' p q
  rw [radius_symm p' p] at ht'
  have hd : |r-R|≤d := abs_le.mpr ⟨by dsimp [r,R,d]; linarith,by dsimp [r,R,d]; linarith⟩
  have hh : |Y-y| ≤ d := by simpa [Y,y,d,abs_sub_comm] using (radius_coords p p').2
  change d ≤ (1/1024)*y at hsmall
  change r ≤ y at hr
  change |r/y-R/Y| ≤ 4*(d/y)
  have hden : y ≤ 2*Y := by linarith [(abs_le.mp hh).1]
  have hdn : 0 ≤ d := Real.sqrt_nonneg _
  have hrn : 0 ≤ r := Real.sqrt_nonneg _
  have he : r/y-R/Y = ((r-R)*y+r*(Y-y))/(y*Y) := by field_simp; ring
  rw [he,abs_div,abs_of_pos (mul_pos hy hY)]
  apply (div_le_iff₀ (mul_pos hy hY)).mpr
  have key := abs_add_le ((r-R)*y) (r*(Y-y))
  rw [abs_mul,abs_mul,abs_of_pos hy,abs_of_nonneg hrn] at key
  have hh' := mul_le_mul hr hh (abs_nonneg _) (by positivity : 0≤y)
  have dd := mul_le_mul_of_nonneg_right hd hy.le
  have hm := mul_le_mul_of_nonneg_right hden hdn
  calc
    _ ≤ 4*d*Y := by nlinarith only [key,hh',dd,hm]
    _ = _ := by field_simp;ring

end Input3NearSlope
