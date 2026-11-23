import Algebra437
set_option autoImplicit false
noncomputable section
namespace KWBarrier437
open KWCoordinateLaplacian KWDataExist212 KWTargetApproximation

theorem exp_ua (a : ℝ) (p : Point) (ha : 0 ≤ a) (hy : 0 < p.2.2) :
 Real.exp (-2*ua a p) = 1/(p.2.2^2*(ga a p)^2) := by
 have hp := ga_pos a p ha hy
 unfold ua
 rw [show -2*Real.log (p.2.2*ga a p)=Real.log (((p.2.2*ga a p)^2)⁻¹) by
   rw [Real.log_inv,Real.log_pow]; push_cast; ring]
 rw [Real.exp_log (by positivity),mul_pow,one_div]

theorem residual_algebra (a y r v : ℝ) (hy : y ≠ 0) (hr : r ≠ 0) (hv : v ≠ 0)
 (hg : r*v+a*y^2 ≠ 0) :
 -1/y^2+((3*(r^2+v^2)-64)/(r*v)+2*a)/(r*v+a*y^2)-
 (2*(r^2+v^2)-64+4*a*y^2*(r^2+v^2)/(r*v)+4*a^2*y^2)/(r*v+a*y^2)^2+
 ((r^2-y^2)*(v^2-y^2))*(1/(y^2*(r*v+a*y^2)^2)) =
 y^2*(1-3*a^2-a*(r^2+v^2+64)/(r*v))/(r*v+a*y^2)^2 := by
 field_simp
 <;> ring

theorem residual_ua (a : ℝ) (p : Point) (ha : 0 ≤ a) (hy : 0 < p.2.2) :
 scalarResidual (KWPolynomialKWReconstruction.potential (roots (withScalar (ua a)))) (ua a) p =
 p.2.2^2*(1-3*a^2-a*((rr 4 p)^2+(rr (-4) p)^2+64)/(prodR p))/(ga a p)^2 := by
 have hR : (rr 4 p)^2=(p.1-4)^2+p.2.1^2+p.2.2^2 := Real.sq_sqrt (by positivity)
 have hV : (rr (-4) p)^2=(p.1-(-4))^2+p.2.1^2+p.2.2^2 := Real.sq_sqrt (by positivity)
 have hpot : KWPolynomialKWReconstruction.potential (roots (withScalar (ua a))) p =
   ((rr 4 p)^2-p.2.2^2)*((rr (-4) p)^2-p.2.2^2) := by
   rw [KWScalarData417.potential_withScalar,hR,hV]
   ring
 unfold scalarResidual
 rw [lap_formula a p ha hy,hpot,exp_ua a p ha hy]
 exact residual_algebra a p.2.2 (rr 4 p) (rr (-4) p) hy.ne'
  (rr_pos 4 p hy).ne' (rr_pos (-4) p hy).ne' (ga_pos a p ha hy).ne'

theorem upper_strict_super (p : Point) (hy : 0 < p.2.2) :
 scalarResidual (KWPolynomialKWReconstruction.potential (roots (withScalar upper))) upper p < 0 := by
 rw [upper_eq_ua,residual_ua (1/3) p (by norm_num) hy]
 have hp := prodR_pos p hy
 have hg := ga_pos (1/3) p (by norm_num) hy
 have hfrac : 2 < ((rr 4 p)^2+(rr (-4) p)^2+64)/prodR p := by
   apply (lt_div_iff₀ hp).2
   change 2*(rr 4 p*rr (-4) p) < (rr 4 p)^2+(rr (-4) p)^2+64
   nlinarith [sq_nonneg (rr 4 p-rr (-4) p)]
 have hbracket : 1-3*((1:ℝ)/3)^2-(1/3)*((rr 4 p)^2+(rr (-4) p)^2+64)/prodR p < 0 := by
   calc
    _ = 2/3-(((rr 4 p)^2+(rr (-4) p)^2+64)/prodR p)/3 := by ring
    _ < 0 := by linarith
 exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sq_pos_of_pos hy) hbracket) (sq_pos_of_pos hg)
end KWBarrier437
