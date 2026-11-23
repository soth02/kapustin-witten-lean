import Input2ChargeOnePotentialClifford269

set_option autoImplicit false

open KWSzaHtail258 Input2PolarTensorCore946 KWStaticKWAlgebra Input2ChargeOnePotentialClifford269

namespace Input2FibreRotation410


private theorem pair_sq (c s x y : ℝ) (h : c^2 + s^2 = 1) :
    (c*x-s*y)^2 + (s*x+c*y)^2 = x^2+y^2 := by
  calc
    _ = (c^2+s^2)*(x^2+y^2) := by ring
    _ = _ := by rw [h]; ring

private theorem double_unit (c s : ℝ) (h : c^2+s^2=1) :
    (c^2-s^2)^2+(2*s*c)^2=1 := by
  calc
    _ = (c^2+s^2)^2 := by ring
    _ = 1 := by rw [h]; norm_num

theorem fibre_rotation_norm
    (Dt : ℝ → Vec → Vec)
    (hDt : ∀ (t : ℝ) (v : Vec), Dt t v = ![v 0,
      (Real.cos t ^ 2 - Real.sin t ^ 2) * v 1 - (2 * Real.sin t * Real.cos t) * v 2,
      (2 * Real.sin t * Real.cos t) * v 1 + (Real.cos t ^ 2 - Real.sin t ^ 2) * v 2])
    (Gt : ℝ → (Fin 8 → Vec) → (Fin 8 → Vec))
    (hGt : ∀ (t : ℝ) (w : Fin 8 → Vec), Gt t w = ![Dt t (w 0),
      Dt t (Real.cos t • w 1 - Real.sin t • w 2), Dt t (Real.sin t • w 1 + Real.cos t • w 2),
      Dt t (w 3), Dt t (w 4),
      Dt t (Real.cos t • w 5 - Real.sin t • w 6), Dt t (Real.sin t • w 5 + Real.cos t • w 6),
      Dt t (w 7)])
    (t : ℝ) (z : CValue) :
    ‖KWPairPrincipal314.complexify (Gt t (KWPairPrincipal314.reSlots z))
      (Gt t (KWPairPrincipal314.imSlots z))‖ = ‖z‖ := by

  have hd (v : Vec) : ∑ k, (Dt t v k)^2 = ∑ k, (v k)^2 := by
    rw [hDt]
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
    change v 0 ^ 2 +
      ((Real.cos t ^ 2 - Real.sin t ^ 2) * v 1 - (2 * Real.sin t * Real.cos t) * v 2)^2 +
      ((2 * Real.sin t * Real.cos t) * v 1 + (Real.cos t ^ 2 - Real.sin t ^ 2) * v 2)^2 =
      v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2
    have hp := pair_sq (Real.cos t ^ 2 - Real.sin t ^ 2)
      (2 * Real.sin t * Real.cos t) (v 1) (v 2)
      (double_unit _ _ (Real.cos_sq_add_sin_sq t))
    linarith
  have hg (w : Fin 8 → Vec) :
      ∑ r, ∑ k, (Gt t w r k)^2 = ∑ r, ∑ k, (w r k)^2 := by
    rw [hGt]
    simp only [Fin.sum_univ_eight, Matrix.cons_val, hd]
    simp only [Fin.sum_univ_three, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    have h := Real.cos_sq_add_sin_sq t
    have h1 := pair_sq _ _ (w 1 0) (w 2 0) h
    have h2 := pair_sq _ _ (w 1 1) (w 2 1) h
    have h3 := pair_sq _ _ (w 1 2) (w 2 2) h
    have h4 := pair_sq _ _ (w 5 0) (w 6 0) h
    have h5 := pair_sq _ _ (w 5 1) (w 6 1) h
    have h6 := pair_sq _ _ (w 5 2) (w 6 2) h
    linarith
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp only [Complex.sq_norm, Complex.normSq_apply,
    KWPairPrincipal314.complexify, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, zero_mul, one_mul, mul_zero, sub_zero,
    zero_add, add_zero, Fintype.sum_prod_type, Finset.sum_add_distrib]
  simp only [← pow_two, hg, KWPairPrincipal314.reSlots, KWPairPrincipal314.imSlots]


end Input2FibreRotation410
