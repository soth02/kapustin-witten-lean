import A3BufferedC1Holder
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
namespace KWA3ExponentialC1Bounds
open KWTargetPerturbation

/-- The subtraction of 1 is essential: a bounded exponential alone does not
vanish with the scalar remainder. -/
theorem exp_difference (C x : ℝ) (hC : 0 ≤ C) (hx : |x| ≤ C) :
    |Real.exp x-1| ≤ Real.exp C*|x| := by
  have hCe : 1 ≤ Real.exp C := Real.one_le_exp_iff.mpr hC
  have he : Real.exp x ≤ Real.exp C := Real.exp_le_exp.mpr ((le_abs_self x).trans hx)
  have hn := Real.add_one_le_exp (-x)
  by_cases hsign : 0 ≤ x
  · rw [abs_of_nonneg hsign]
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr hsign))]
    have hp := mul_le_mul_of_nonneg_left hn (Real.exp_pos x).le
    have hi : Real.exp x*Real.exp (-x)=1 := by rw [←Real.exp_add]; simp
    rw [hi] at hp
    nlinarith [mul_le_mul_of_nonneg_right he hsign]
  · have hx0 := le_of_not_ge hsign
    rw [abs_of_nonpos hx0,abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hx0))]
    have hl := Real.add_one_le_exp x
    nlinarith [mul_le_mul_of_nonneg_right hCe (neg_nonneg.mpr hx0)]

theorem exp_neg_C1 (f : Point → ℝ) (p : Point) (a C D : ℝ)
    (ha : 0 ≤ a) (hC : 0 ≤ C) (hp : 0 < p 3) (hp1 : p 3 ≤ 1)
    (hf : DifferentiableAt ℝ f p) (hv : ‖f p‖ ≤ C*(p 3)^a)
    (hd : ‖fderiv ℝ f p‖ ≤ D*(p 3)^(a-1)) :
    DifferentiableAt ℝ (fun q => Real.exp (-f q)-1) p ∧
    ‖Real.exp (-f p)-1‖ ≤ (Real.exp C*C)*(p 3)^a ∧
    ‖fderiv ℝ (fun q => Real.exp (-f q)-1) p‖ ≤
      (Real.exp C*D)*(p 3)^(a-1) := by
  have hpa : (p 3)^a ≤ 1 := Real.rpow_le_one hp.le hp1 ha
  have hval : |-(f p)| ≤ C := by
    simpa only [abs_neg,←Real.norm_eq_abs] using
      hv.trans (mul_le_of_le_one_right hC hpa)
  have he : Real.exp (-f p) ≤ Real.exp C :=
    Real.exp_le_exp.mpr ((le_abs_self _).trans hval)
  refine ⟨hf.neg.exp.sub_const 1,?_,?_⟩
  · calc
      ‖Real.exp (-f p)-1‖ ≤ Real.exp C*|-(f p)| := exp_difference C (-f p) hC hval
      _ ≤ Real.exp C*(C*(p 3)^a) := mul_le_mul_of_nonneg_left
        (by simpa only [abs_neg,←Real.norm_eq_abs] using hv) (Real.exp_pos C).le
      _ = _ := by ring
  · have hj : fderiv ℝ (fun q => Real.exp (-f q)-1) p =
        Real.exp (-f p) • (-(fderiv ℝ f p)) := ((hf.hasFDerivAt.neg.exp).sub_const 1).fderiv
    rw [hj]
    calc
      _ = Real.exp (-f p)*‖fderiv ℝ f p‖ := by
        exact (norm_smul (Real.exp (-f p)) (-(fderiv ℝ f p))).trans (by
          rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),norm_neg])
      _ ≤ Real.exp C*(D*(p 3)^(a-1)) := mul_le_mul he hd (norm_nonneg _) (Real.exp_pos C).le
      _ = _ := by ring

end KWA3ExponentialC1Bounds
