import Input3SlopeWeights
import Input3FarCutoff
open Set KWTargetPerturbation Input3PhysicalKernel Input3Shell Input3NearSlope MWLitSmoothCutoffAdmissibility1197
set_option autoImplicit false
noncomputable section
namespace Input3MovingMask

theorem large {y R : ℝ} (hy : 0<y) (h : y/128≤R) :
    1≤(128:ℝ)^(1/3:ℝ)*y^(-(1/3):ℝ)*R^(1/3:ℝ) := by
  have hR : 0≤R := by linarith
  have w : 1≤(128/y)*R := by rw [show 128/y*R=128*R/y by ring,le_div_iff₀ hy];linarith
  have g := Real.rpow_le_rpow zero_le_one w (by norm_num : (0:ℝ)≤1/3)
  rw [Real.one_rpow,Real.mul_rpow (by positivity : 0≤128/y) hR,Real.div_rpow (by norm_num : (0:ℝ)≤128) hy.le] at g
  simpa only [Real.rpow_neg hy.le,div_eq_mul_inv] using g

theorem transported {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ) {x z q : Point} (hy : 0<x 3)
    (hstep : rT x z≤x 3/128) :
    |1-ζ (rT x q/x 3)| ≤ (128:ℝ)^(1/3:ℝ)*(x 3)^(-(1/3):ℝ)*(rT z q)^(1/3:ℝ) := by
  by_cases h : rT x q/x 3≤1/64
  · rw [hζ.2.2.1 _ h,sub_self,abs_zero];have hr : 0≤rT z q := Real.sqrt_nonneg _; positivity
  · have hr := (lt_div_iff₀ hy).mp (lt_of_not_ge h)
    have h' : x 3/128≤rT z q := by linarith [radius_triangle x z q]
    have ha := hζ.2.1 (rT x q/x 3)
    rw [abs_of_nonneg (by linarith)]
    exact (show 1-ζ (rT x q/x 3)≤1 by linarith).trans (large hy h')

theorem change {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ) : ∃ L : ℝ, 0<L ∧ ∀ {p p' : Point},
    p∈KWMW272.Slab → p'∈KWMW272.Slab → rT p p'≤(1/1024)*p 3 → ∀ q : Point,
    |ζ (rT p q/p 3)-ζ (rT p' q/p' 3)|≤ L*(rT p p'/p 3)*(p 3)^(-(1/3):ℝ)*(rT p q)^(1/3:ℝ) := by
  obtain ⟨L,hL,H⟩ := cutoff_lipschitz hζ
  refine ⟨4*(L+1)*(128:ℝ)^(1/3:ℝ),by positivity,?_⟩
  intro p p' hp hp' hsmall q
  let y := p 3
  let Y := p' 3
  let R := rT p q
  let S := rT p' q
  let d := rT p p'
  have hy : 0<y := hp.1
  have hY : 0<Y := hp'.1
  have hd : 0≤d := Real.sqrt_nonneg _
  have hR : 0≤R := Real.sqrt_nonneg _
  have hS : 0≤S := Real.sqrt_nonneg _
  have t1 : R≤d+S := radius_triangle p p' q
  have t2 : S≤d+R := (radius_triangle p' p q).trans_eq (by rw [radius_symm p' p])
  have hheight : |y-Y|≤d := (radius_coords p p').2
  change d≤(1/1024)*y at hsmall
  change |ζ (R/y)-ζ (S/Y)|≤4*(L+1)*(128:ℝ)^(1/3:ℝ)*(d/y)*y^(-(1/3):ℝ)*R^(1/3:ℝ)
  by_cases he : ζ (R/y)=ζ (S/Y)
  · rw [he,sub_self,abs_zero]; positivity
  have hi : y/128≤R := by
    by_contra! bad
    have h1 : R/y≤1/64 := (div_le_iff₀ hy).2 (by linarith)
    have h2 : S/Y≤1/64 := (div_le_iff₀ hY).2 (by linarith [(abs_le.mp hheight).2])
    exact he ((hζ.2.2.1 _ h1).trans (hζ.2.2.1 _ h2).symm)
  have hor : R/y<1/32 ∨ S/Y<1/32 := by
    by_contra! bad
    exact he ((hζ.2.2.2 _ bad.1).trans (hζ.2.2.2 _ bad.2).symm)
  have lims : R≤y ∧ S≤Y := by
    rcases hor with hr|hs
    · have hh := (div_lt_iff₀ hy).1 hr
      constructor <;> linarith [(abs_le.mp hheight).2]
    · have hh := (div_lt_iff₀ hY).1 hs
      constructor <;> linarith [(abs_le.mp hheight).1]
  have v := (H _ ⟨div_nonneg hR hy.le,(div_le_one hy).2 lims.1⟩ _ ⟨div_nonneg hS hY.le,(div_le_one hY).2 lims.2⟩).trans
    (mul_le_mul_of_nonneg_left (ratio_change hp hp'.1 hsmall lims.1) hL)
  apply v.trans
  have hpos := div_nonneg hd hy.le
  have bound := mul_le_mul_of_nonneg_left (large hy hi) (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤4) (show 0≤L+1 by linarith)) hpos)
  change L*(4*(d/y))≤_
  nlinarith only [bound,hpos]

end Input3MovingMask
