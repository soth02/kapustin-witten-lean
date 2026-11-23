import Input3PhysicalActionSplit
import Input3TorusMetric
import Input3ExteriorPhysical
open KWTargetPerturbation Input3PhysicalKernel Input3Shell Input3SourceBand Input3HolderRadial
open MWLitSmoothCutoffAdmissibility1197
set_option autoImplicit false
noncomputable section
namespace Input3FarCutoff

theorem radius_bound (p q : Point) : rT p q≤2*dist p q := by
  let a := dist p q
  have ha : 0≤a := dist_nonneg
  have hc (j : Fin 4) : |p j-q j| ≤ a := (Real.dist_eq ..) ▸ dist_le_pi_dist p q j
  have hw (j : Fin 3) : |wrap (p j.castSucc-q j.castSucc)|^2 ≤ a^2 :=
    pow_le_pow_left₀ (abs_nonneg _) ((wrap_le_abs _).trans (hc _)) 2
  have h4 : (p 3-q 3)^2≤a^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hc 3) 2
  change Real.sqrt ((∑ j : Fin 3, |wrap (p j.castSucc-q j.castSucc)|^2)+(p 3-q 3)^2)≤2*a
  rw [Fin.sum_univ_three,Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  nlinarith only [hw 0,hw 1,hw 2,h4]

theorem continuous_radius (p : Point) : Continuous (rT p) := by
  have h : LipschitzWith 2 (rT p) := LipschitzWith.of_dist_le_mul fun q q' => by
    rw [Real.dist_eq,abs_le]
    have h1 := radius_triangle p q' q
    have h2 := radius_triangle p q q'
    rw [radius_symm q' q] at h1
    have hb := radius_bound q q'
    norm_num only [NNReal.coe_ofNat]
    constructor <;> linarith
  exact h.continuous

theorem centered (p : Point) (s : ℝ) (r : Space) :
    rT p (pt (-r+horizontal p) s) ≤ 2*(‖r‖+|p 3-s|) := by
  apply (radius_bound _ _).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (dist_pi_le_iff (add_nonneg (norm_nonneg _) (abs_nonneg _))).mpr
  intro j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · change dist (p 3) s≤_
    rw [Real.dist_eq]; linarith [norm_nonneg r]
  · rw [Real.dist_eq]
    simp only [pt,Fin.snoc_castSucc,Pi.add_apply,Pi.neg_apply,horizontal]
    rw [show p k.castSucc-(-r k+p k.castSucc)=r k by ring]
    linarith [show |r k|≤‖r‖ from norm_le_pi_norm r k,abs_nonneg (p 3-s)]

theorem mask {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ) {y d w : ℝ} (hy : 0<y)
    (hw : 0≤w) (hr : d≤2*w) :
    |1-ζ (d/y)|≤(128:ℝ)^(1/3:ℝ)*y^(-(1/3):ℝ)*w^(1/3:ℝ) := by
  by_cases h : d/y≤1/64
  · rw [hζ.2.2.1 _ h,sub_self,abs_zero]; positivity
  · have hdy := (lt_div_iff₀ hy).mp (lt_of_not_ge h)
    have hwy : 1≤(128/y)*w := by
      rw [show 128/y*w=128*w/y by ring,le_div_iff₀ hy]; linarith
    have hh := Real.rpow_le_rpow zero_le_one hwy (by norm_num : (0:ℝ)≤1/3)
    rw [Real.one_rpow,Real.mul_rpow (by positivity : 0≤128/y) hw,Real.div_rpow (by norm_num : (0:ℝ)≤128) hy.le] at hh
    have hb := hζ.2.1 (d/y)
    rw [abs_of_nonneg (by linarith),Real.rpow_neg hy.le]
    apply (show 1-ζ (d/y)≤1 by linarith).trans
    simpa only [div_eq_mul_inv] using hh

end Input3FarCutoff
