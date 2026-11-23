import GmFiniteCoordinateLeaves190
import Mathlib.Analysis.Calculus.Deriv.Shift
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace GmFiniteCoordinateCertificate190
noncomputable def R (x b t : ℝ) : ℝ := Real.sqrt ((x+t)^2+b)
noncomputable def mono (a p q s : ℕ) (x b u v w z : ℝ)
    (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  g (R x b t) * ((x+t)/R x b t)^p * ((u+v*t)/R x b t)^q *
    ((w+z*t)/R x b t)^s / R x b t^a

theorem moving_monomial (a p q s : ℕ) (x b u v w z t0 : ℝ)
    (hb : 0 ≤ b) (hr : 0 < (x+t0)^2+b)
    (g : ℝ → ℝ) (gp : ℝ) (hg : HasDerivAt g gp (R x b t0)) :
    HasDerivAt (mono a p q s x b u v w z g)
      (gp * ((x+t0)/R x b t0)^(p+1) * ((u+v*t0)/R x b t0)^q *
          ((w+z*t0)/R x b t0)^s / R x b t0^a +
       g (R x b t0) / R x b t0^(a+1) *
        ((p : ℝ)*((x+t0)/R x b t0)^(p-1)*((u+v*t0)/R x b t0)^q*
            ((w+z*t0)/R x b t0)^s +
         (q : ℝ)*v*((x+t0)/R x b t0)^p*((u+v*t0)/R x b t0)^(q-1)*
            ((w+z*t0)/R x b t0)^s +
         (s : ℝ)*z*((x+t0)/R x b t0)^p*((u+v*t0)/R x b t0)^q*
            ((w+z*t0)/R x b t0)^(s-1) -
         ((a+p+q+s : ℕ) : ℝ)*((x+t0)/R x b t0)^(p+1)*
            ((u+v*t0)/R x b t0)^q*((w+z*t0)/R x b t0)^s)) t0 := by
  have hh := GmCoordinateMonomialDerivative187.monomial_hasDeriv
    a p q s (x+t0) b (u+v*t0) v (w+z*t0) z (R x b t0)
    hb hr rfl g gp hg
  have ht : t0-t0 = (0:ℝ) := sub_self t0
  have hh' := HasDerivAt.comp_sub_const t0 t0 (ht.symm ▸ hh)
  convert hh' using 1
  funext t
  simp only [mono, R]
  congr 2 <;> ring
end GmFiniteCoordinateCertificate190
