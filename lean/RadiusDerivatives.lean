import GeometryBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp

/-! Actual coordinate derivatives of the physical three-dimensional radius.
No logarithmic residual or scalar PDE comparison is asserted in this file. -/

noncomputable section

namespace KWRadiusDerivatives

open KWGeometryBounds
open scoped Topology

def quadRadius (a p : ℝ) : ℝ → ℝ := fun t => Real.sqrt ((t - p)^2 + a)

theorem quadRadius_def (a p : ℝ) :
    quadRadius a p = fun t => Real.sqrt ((t-p)^2+a) := rfl

theorem hasDerivAt_quadRadius (a p t : ℝ) (h : 0 < (t-p)^2+a) :
    HasDerivAt (quadRadius a p) ((t-p) / quadRadius a p t) t := by
  have hd : HasDerivAt (fun u : ℝ => (u-p)^2+a) (2*(t-p)) t := by
    simpa using (((hasDerivAt_id t).sub_const p).pow 2).add_const a
  have hs := hd.sqrt (ne_of_gt h)
  have hr : Real.sqrt ((t-p)^2+a) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 h)
  convert hs using 1
  simp only [quadRadius]
  field_simp
  ring

theorem deriv_quadRadius (a p t : ℝ) (h : 0 < (t-p)^2+a) :
    deriv (quadRadius a p) t = (t-p) / quadRadius a p t :=
  (hasDerivAt_quadRadius a p t h).deriv

theorem hasDerivAt_quadRatio (a p t : ℝ) (h : 0 < (t-p)^2+a) :
    HasDerivAt (fun u => (u-p) / quadRadius a p u)
      (a / (quadRadius a p t)^3) t := by
  have hr : quadRadius a p t ≠ 0 := ne_of_gt (Real.sqrt_pos.2 h)
  have hr2 : (quadRadius a p t)^2 = (t-p)^2+a := Real.sq_sqrt (le_of_lt h)
  have hd := ((hasDerivAt_id t).sub_const p).div
    (hasDerivAt_quadRadius a p t h) hr
  have heq : quadRadius a p t * quadRadius a p t - (t-p)*(t-p) = a := by
    nlinarith [hr2]
  convert hd using 1
  simp only [id_eq, mul_one]
  field_simp
  rw [heq]
  ring

/-- Local positivity supplies the neighborhood needed to differentiate deriv itself. -/
theorem hasDerivAt_deriv_quadRadius (a p t : ℝ) (h : 0 < (t-p)^2+a) :
    HasDerivAt (deriv (quadRadius a p)) (a / (quadRadius a p t)^3) t := by
  have hpos : ∀ᶠ u in 𝓝 t, 0 < (u-p)^2+a :=
    (isOpen_lt continuous_const
      (((continuous_id.sub continuous_const).pow 2).add continuous_const)).mem_nhds h
  have heq : deriv (quadRadius a p) =ᶠ[𝓝 t]
      (fun u => (u-p) / quadRadius a p u) :=
    hpos.mono (fun u hu => deriv_quadRadius a p u hu)
  exact (hasDerivAt_quadRatio a p t h).congr_of_eventuallyEq heq

theorem deriv_deriv_quadRadius (a p t : ℝ) (h : 0 < (t-p)^2+a) :
    deriv (deriv (quadRadius a p)) t = a / (quadRadius a p t)^3 :=
  (hasDerivAt_deriv_quadRadius a p t h).deriv

theorem hasDerivAt_x (x w y p q : ℝ) (hy : 0 < y) :
    HasDerivAt (fun t => radius t w y p q)
      ((x-p) / radius x w y p q) x := by
  have h : 0 < (x-p)^2 + ((w-q)^2+y^2) := by positivity
  simpa only [quadRadius_def, radius, add_assoc] using
    hasDerivAt_quadRadius ((w-q)^2+y^2) p x h

theorem hasDerivAt_w (x w y p q : ℝ) (hy : 0 < y) :
    HasDerivAt (fun t => radius x t y p q)
      ((w-q) / radius x w y p q) w := by
  have h : 0 < (w-q)^2 + ((x-p)^2+y^2) := by positivity
  simpa only [quadRadius_def, radius, add_assoc, add_left_comm] using
    hasDerivAt_quadRadius ((x-p)^2+y^2) q w h

theorem hasDerivAt_y (x w y p q : ℝ) (hy : 0 < y) :
    HasDerivAt (fun t => radius x w t p q)
      (y / radius x w y p q) y := by
  have h : 0 < (y-0)^2 + ((x-p)^2+(w-q)^2) := by
    simp only [sub_zero]
    positivity
  simpa only [quadRadius_def, radius, sub_zero, add_assoc, add_comm, add_left_comm] using
    hasDerivAt_quadRadius ((x-p)^2+(w-q)^2) 0 y h

theorem deriv_x (x w y p q : ℝ) (hy : 0 < y) :
    deriv (fun t => radius t w y p q) x = (x-p) / radius x w y p q :=
  (hasDerivAt_x x w y p q hy).deriv

theorem deriv_w (x w y p q : ℝ) (hy : 0 < y) :
    deriv (fun t => radius x t y p q) w = (w-q) / radius x w y p q :=
  (hasDerivAt_w x w y p q hy).deriv

theorem deriv_y (x w y p q : ℝ) (hy : 0 < y) :
    deriv (fun t => radius x w t p q) y = y / radius x w y p q :=
  (hasDerivAt_y x w y p q hy).deriv

theorem deriv_xx (x w y p q : ℝ) (hy : 0 < y) :
    deriv (deriv (fun t => radius t w y p q)) x =
      ((w-q)^2+y^2) / (radius x w y p q)^3 := by
  have h : 0 < (x-p)^2 + ((w-q)^2+y^2) := by positivity
  simpa only [quadRadius_def, radius, add_assoc] using
    deriv_deriv_quadRadius ((w-q)^2+y^2) p x h

theorem deriv_ww (x w y p q : ℝ) (hy : 0 < y) :
    deriv (deriv (fun t => radius x t y p q)) w =
      ((x-p)^2+y^2) / (radius x w y p q)^3 := by
  have h : 0 < (w-q)^2 + ((x-p)^2+y^2) := by positivity
  simpa only [quadRadius_def, radius, add_assoc, add_left_comm] using
    deriv_deriv_quadRadius ((x-p)^2+y^2) q w h

theorem deriv_yy (x w y p q : ℝ) (hy : 0 < y) :
    deriv (deriv (fun t => radius x w t p q)) y =
      ((x-p)^2+(w-q)^2) / (radius x w y p q)^3 := by
  have h : 0 < (y-0)^2 + ((x-p)^2+(w-q)^2) := by
    simp only [sub_zero]
    positivity
  simpa only [quadRadius_def, radius, sub_zero, add_assoc, add_comm, add_left_comm] using
    deriv_deriv_quadRadius ((x-p)^2+(w-q)^2) 0 y h

/-- The sum of actual coordinate second derivatives is 2/R in y > 0. -/
theorem laplacian_radius (x w y p q : ℝ) (hy : 0 < y) :
    deriv (deriv (fun t => radius t w y p q)) x +
      deriv (deriv (fun t => radius x t y p q)) w +
      deriv (deriv (fun t => radius x w t p q)) y =
        2 / radius x w y p q := by
  rw [deriv_xx x w y p q hy, deriv_ww x w y p q hy, deriv_yy x w y p q hy]
  have hr : radius x w y p q ≠ 0 := ne_of_gt (radius_pos x w y p q hy)
  have hr2 := radius_sq x w y p q
  have heq : ((w-q)^2+y^2) + ((x-p)^2+y^2) + ((x-p)^2+(w-q)^2) =
      2 * (radius x w y p q)^2 := by nlinarith [hr2]
  field_simp
  rw [heq]
  ring

#print axioms deriv_x
#print axioms deriv_w
#print axioms deriv_y
#print axioms deriv_xx
#print axioms deriv_ww
#print axioms deriv_yy
#print axioms laplacian_radius

end KWRadiusDerivatives
