import Input3PhysicalSlope

open KWTargetPerturbation Input3PhysicalKernel Input3Shell Set MWLitSmoothCutoffAdmissibility1197
set_option autoImplicit false
noncomputable section
namespace Input3NearSlope

/-- Written N1 from the uncut physical row sizes and their unequal-height coordinate derivatives. -/
theorem near_estimates {S G : ℝ} (hS : 0≤S) (hG : 0≤G) (hs : RawSize S) (hg : RawSlope G)
    {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ) : ∃ A : ℝ, NearEstimates ζ A := by
  obtain ⟨L,hL,hcut⟩ := cutoff_lipschitz hζ
  let A := S+8192*G+4*L*S
  have hA : 0≤A := by dsimp [A]; positivity
  refine ⟨A,hA,?_⟩
  intro i p q hp hq hn
  let r := rT p q
  let y := p 3
  have hr : 0<r := lt_of_le_of_ne (Real.sqrt_nonneg _) hn.symm
  have hy : 0<y := hp.1
  let W := slopeWeight i y r
  let V := sizeWeight i y r
  have hW : 0≤W := slope_nonneg i hy.le hr.le
  have hV : 0≤V := by change 0 ≤ sizeWeight i y r; rw [size_slope i hr]; exact mul_nonneg hr.le hW
  have es : y^(-3:ℝ)*(r/y)^(-nu i)=V := (scales i hy hr).1
  have ee : y^(-3:ℝ)/y*(r/y)^(-nu i-1)=W := (scales i hy hr).2
  have hz (t : ℝ) : ‖ζ t‖ ≤ 1 := by rw [Real.norm_eq_abs,abs_of_nonneg (hζ.2.1 _).1]; exact (hζ.2.1 _).2
  constructor
  · change ‖near ζ i p q‖ ≤ A*y^(-3:ℝ)*(r/y)^(-nu i)
    rw [mul_assoc,es]
    by_cases he : near ζ i p q=0
    · rw [he,norm_zero]; positivity
    have h := (div_lt_iff₀ hy).mp (near_support hζ i p q he).2
    have hh := hs i p q ⟨hp,hq,hn⟩ (by linarith)
    change ‖physical i p q‖ ≤ S*V at hh
    change ‖ζ (r/y) • physical i p q‖ ≤ _
    exact ((norm_smul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (hz _)).trans hh)).trans
      (mul_le_mul_of_nonneg_right (by dsimp [A];nlinarith [mul_nonneg hL hS]) hV)
  · intro p' hp' hd hsmall hsep
    let d := rT p p'
    change ‖near ζ i p q-near ζ i p' q‖ ≤ A*y^(-3:ℝ)*(d/y)*(r/y)^(-nu i-1)
    rw [show A*y^(-3:ℝ)*(d/y)*(r/y)^(-nu i-1) = A*W*d by rw [←ee];ring]
    have hd' : 0<d := hd
    by_cases both : near ζ i p q=0 ∧ near ζ i p' q=0
    · rw [both.1,both.2,sub_zero,norm_zero]; positivity
    have active : rT p q ≤ p 3/32 ∨ rT p' q ≤ p' 3/32 := by
      by_cases e : near ζ i p q = 0
      · have e' := fun h => both ⟨e,h⟩
        have hu := (div_lt_iff₀ hp'.1).mp (near_support hζ i p' q e').2
        right;linarith
      · have hu := (div_lt_iff₀ hp.1).mp (near_support hζ i p q e).2
        left;linarith
    have rad := path_radii hp hd hsmall hsep active (z:=p) (by rw [dist_self];positivity)
    have hrsmall : r ≤ y/16 := rad.2.2.2.2.2
    have dy := radius_triangle p' p q
    rw [radius_symm p' p] at dy
    have dY := (abs_le.mp (radius_coords p p').2).2
    have t' : rT p' q / p' 3 ≤ 1 := by
      apply (div_le_iff₀ hp'.1).mpr
      change rT p q ≤ p 3/16 at hrsmall
      linarith
    have t : r/y ≤ 1 := (div_le_iff₀ hy).mpr (by linarith)
    have hζdiff := (hcut _ ⟨(div_pos hr hy).le,t⟩ _ ⟨div_nonneg (Real.sqrt_nonneg _) hp'.1.le,t'⟩).trans
      (mul_le_mul_of_nonneg_left (ratio_change hp hp'.1 hsmall (by change r≤y;linarith)) hL)
    have hh := hs i p q ⟨hp,hq,hn⟩ hrsmall
    have hu := uncut_increment hG hg i hp hp' hq hd hsmall hsep active
    change ‖physical i p q-physical i p' q‖ ≤ 8192*G*W*d at hu
    have expand : near ζ i p q - near ζ i p' q =
        ζ (rT p' q/p' 3) • (physical i p q-physical i p' q) +
        (ζ (r/y)-ζ (rT p' q/p' 3)) • physical i p q := by
      apply ContinuousLinearMap.ext
      intro v
      simp only [near,ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_sub,sub_smul,r,y]
      abel
    rw [expand]
    have h₁ := (norm_smul_le (ζ (rT p' q/p' 3)) (physical i p q-physical i p' q)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (hz _)).trans hu)
    have h₂ := (norm_smul_le (ζ (r/y)-ζ (rT p' q/p' 3)) (physical i p q)).trans
      (mul_le_mul hζdiff hh (norm_nonneg _) (by change 0≤L*(4*(d/y));positivity))
    have hred : L*(4*(d/y))*(S*sizeWeight i y r) ≤ 4*L*S*W*d := by
      rw [size_slope i hr]
      change L*(4*(d/y))*(S*(r*W)) ≤ _
      calc
        _ = 4*L*S*W*d*(r/y) := by ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity) t
    calc
      _ ≤ _ := norm_add_le _ _
      _ ≤ 8192*G*W*d + 4*L*S*W*d := add_le_add h₁ (h₂.trans hred)
      _ ≤ _ := by dsimp [A];nlinarith only [mul_nonneg (mul_nonneg hS hW) hd'.le]

end Input3NearSlope
