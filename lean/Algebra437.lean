import Calculus437
set_option autoImplicit false
noncomputable section
namespace KWBarrier437

theorem ddp_sum (x w y r v : ℝ) (hr : r ≠ 0) (hv : v ≠ 0)
 (hR : (x-4)^2+w^2+y^2=r^2) (hV : (x-(-4))^2+w^2+y^2=v^2) :
 ddp (x-4) (x-(-4)) r v+ddp w w r v+ddp y y r v = (3*(r^2+v^2)-64)/(r*v) := by
 have hc : (x-4)*(x-(-4))+w^2+y^2 = (r^2+v^2-64)/2 := by nlinarith
 calc
  _ = (3/r-((x-4)^2+w^2+y^2)/r^3)*v +
      2*((x-4)*(x-(-4))+w^2+y^2)/(r*v) +
      r*(3/v-((x-(-4))^2+w^2+y^2)/v^3) := by unfold ddp; field_simp <;> ring
  _ = _ := by rw [hR,hV,hc]; field_simp <;> ring

theorem dp_sq_sum (x w y r v : ℝ) (hr : r ≠ 0) (hv : v ≠ 0)
 (hR : (x-4)^2+w^2+y^2=r^2) (hV : (x-(-4))^2+w^2+y^2=v^2) :
 (dp (x-4) (x-(-4)) r v)^2+(dp w w r v)^2+(dp y y r v)^2 = 2*(r^2+v^2)-64 := by
 have hc : (x-4)*(x-(-4))+w^2+y^2 = (r^2+v^2-64)/2 := by nlinarith
 calc
  _ = ((x-4)^2+w^2+y^2)*v^2/r^2+r^2*((x-(-4))^2+w^2+y^2)/v^2+
       2*((x-4)*(x-(-4))+w^2+y^2) := by unfold dp; field_simp <;> ring
  _ = _ := by rw [hR,hV,hc]; field_simp <;> ring

theorem dp_y (y r v : ℝ) (hr : r ≠ 0) (hv : v ≠ 0) : dp y y r v=y*(r^2+v^2)/(r*v) := by
 unfold dp
 field_simp
 <;> ring

theorem lap_formula (a : ℝ) (p : KWCoordinateLaplacian.Point) (ha : 0 ≤ a) (hy : 0 < p.2.2) :
 KWCoordinateLaplacian.laplacian (ua a) p = -1/p.2.2^2+
 ((3*((rr 4 p)^2+(rr (-4) p)^2)-64)/(prodR p)+2*a)/(ga a p)-
 (2*((rr 4 p)^2+(rr (-4) p)^2)-64+4*a*p.2.2^2*((rr 4 p)^2+(rr (-4) p)^2)/(prodR p)+4*a^2*p.2.2^2)/(ga a p)^2 := by
 have hr := (rr_pos 4 p hy).ne'
 have hv := (rr_pos (-4) p hy).ne'
 have hR : (p.1-4)^2+p.2.1^2+p.2.2^2=(rr 4 p)^2 := (Real.sq_sqrt (by positivity)).symm
 have hV : (p.1-(-4))^2+p.2.1^2+p.2.2^2=(rr (-4) p)^2 := (Real.sq_sqrt (by positivity)).symm
 have hd := ddp_sum p.1 p.2.1 p.2.2 (rr 4 p) (rr (-4) p) hr hv hR hV
 have hs := dp_sq_sum p.1 p.2.1 p.2.2 (rr 4 p) (rr (-4) p) hr hv hR hV
 have hdY := dp_y p.2.2 (rr 4 p) (rr (-4) p) hr hv
 unfold KWCoordinateLaplacian.laplacian
 rw [ua_xsecond a p ha hy,ua_wsecond a p ha hy,ua_ysecond a p ha hy]
 change _ = -1/p.2.2^2+((3*((rr 4 p)^2+(rr (-4) p)^2)-64)/(rr 4 p*rr (-4) p)+2*a)/ga a p-
  (2*((rr 4 p)^2+(rr (-4) p)^2)-64+4*a*p.2.2^2*((rr 4 p)^2+(rr (-4) p)^2)/(rr 4 p*rr (-4) p)+4*a^2*p.2.2^2)/(ga a p)^2
 calc
  _ = -1/p.2.2^2+(ddp (p.1-4) (p.1-(-4)) (rr 4 p) (rr (-4) p)+ddp p.2.1 p.2.1 (rr 4 p) (rr (-4) p)+ddp p.2.2 p.2.2 (rr 4 p) (rr (-4) p)+2*a)/ga a p-
   ((dp (p.1-4) (p.1-(-4)) (rr 4 p) (rr (-4) p))^2+(dp p.2.1 p.2.1 (rr 4 p) (rr (-4) p))^2+(dp p.2.2 p.2.2 (rr 4 p) (rr (-4) p))^2+4*a*p.2.2*dp p.2.2 p.2.2 (rr 4 p) (rr (-4) p)+4*a^2*p.2.2^2)/(ga a p)^2 := by ring
  _ = _ := by rw [hd,hs,hdY]; ring
end KWBarrier437
