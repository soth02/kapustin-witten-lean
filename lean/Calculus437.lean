import Radii437
set_option autoImplicit false
noncomputable section
namespace KWBarrier437
open KWCoordinateLaplacian
noncomputable def ga (a : ℝ) (p : Point) : ℝ := prodR p+a*p.2.2^2
noncomputable def ua (a : ℝ) (p : Point) : ℝ := Real.log (p.2.2*ga a p)
noncomputable def dp (s t r v : ℝ) : ℝ := s/r*v+r*(t/v)
noncomputable def ddp (s t r v : ℝ) : ℝ :=
 (1/r-s^2/r^3)*v+2*(s/r)*(t/v)+r*(1/v-t^2/v^3)

theorem ga_pos (a : ℝ) (p : Point) (ha : 0 ≤ a) (hy : 0 < p.2.2) : 0 < ga a p :=
 add_pos_of_pos_of_nonneg (prodR_pos p hy) (mul_nonneg ha (sq_nonneg _))

theorem log_const_jet (f : ℝ → ℝ) (x y d e : ℝ) (h : Jet f x d e) (hy : y ≠ 0) (hf : f x ≠ 0) :
 Jet (fun t => Real.log (y*f t)) x (d/f x) (e/f x-d^2/(f x)^2) := by
 have hj := ((jet_const y x).mul h).log (mul_ne_zero hy hf)
 convert hj using 1 <;> dsimp <;> field_simp <;> ring

theorem log_id_jet (f : ℝ → ℝ) (x d e : ℝ) (h : Jet f x d e) (hx : x ≠ 0) (hf : f x ≠ 0) :
 Jet (fun t => Real.log (t*f t)) x (1/x+d/f x) (-1/x^2+e/f x-d^2/(f x)^2) := by
 have hj := ((jet_id x).mul h).log (mul_ne_zero hx hf)
 convert hj using 1 <;> dsimp <;> field_simp <;> ring

theorem ua_xsecond (a : ℝ) (p : Point) (ha : 0 ≤ a) (hy : 0 < p.2.2) :
 deriv (deriv (xSlice (ua a) p)) p.1 =
 ddp (p.1-4) (p.1-(-4)) (rr 4 p) (rr (-4) p)/ga a p -
 (dp (p.1-4) (p.1-(-4)) (rr 4 p) (rr (-4) p))^2/(ga a p)^2 := by
 have h := ((jet_rx 4 p hy).mul (jet_rx (-4) p hy)).add (jet_const (a*p.2.2^2) p.1)
 have hj := log_const_jet _ p.1 p.2.2 _ _ h hy.ne' (ga_pos a p ha hy).ne'
 simpa only [ua,ga,prodR,rr,xSlice,dp,ddp,add_zero] using hj.second

theorem ua_wsecond (a : ℝ) (p : Point) (ha : 0 ≤ a) (hy : 0 < p.2.2) :
 deriv (deriv (wSlice (ua a) p)) p.2.1 =
 ddp p.2.1 p.2.1 (rr 4 p) (rr (-4) p)/ga a p -
 (dp p.2.1 p.2.1 (rr 4 p) (rr (-4) p))^2/(ga a p)^2 := by
 have h := ((jet_rw 4 p hy).mul (jet_rw (-4) p hy)).add (jet_const (a*p.2.2^2) p.2.1)
 have hj := log_const_jet _ p.2.1 p.2.2 _ _ h hy.ne' (ga_pos a p ha hy).ne'
 simpa only [ua,ga,prodR,rr,wSlice,dp,ddp,add_zero] using hj.second

theorem ua_ysecond (a : ℝ) (p : Point) (ha : 0 ≤ a) (hy : 0 < p.2.2) :
 deriv (deriv (ySlice (ua a) p)) p.2.2 = -1/p.2.2^2+
 (ddp p.2.2 p.2.2 (rr 4 p) (rr (-4) p)+2*a)/ga a p -
 (dp p.2.2 p.2.2 (rr 4 p) (rr (-4) p)+2*a*p.2.2)^2/(ga a p)^2 := by
 have hq : Jet (fun t => a*t^2) p.2.2 (2*a*p.2.2) (2*a) := by
   have h := (jet_const a p.2.2).mul (jet_quad 0 0 p.2.2)
   convert h using 1 <;> dsimp
   · funext t; ring
   · ring
   · ring
 have h := ((jet_ry 4 p hy).mul (jet_ry (-4) p hy)).add hq
 have hj := log_id_jet _ p.2.2 _ _ h hy.ne' (ga_pos a p ha hy).ne'
 simpa only [ua,ga,prodR,rr,ySlice,dp,ddp] using hj.second

theorem upper_eq_ua : upper = ua (1/3) := by
 funext p
 unfold upper ua ga
 congr 2
 ring
end KWBarrier437
