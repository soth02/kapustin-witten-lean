import Jets437
import Bounds437
set_option autoImplicit false
noncomputable section
namespace KWBarrier437
open KWCoordinateLaplacian

theorem jet_quad (c k x : ℝ) : Jet (fun t => (t-c)^2+k) x (2*(x-c)) 2 := by
 have h := (jet_id x).add (jet_const (-c) x)
 have h2 := (h.mul h).add (jet_const k x)
 convert h2 using 1 <;> dsimp
 · funext t; ring
 · ring
 · ring

theorem jet_radius (c k x : ℝ) (hp : 0 < (x-c)^2+k) :
 Jet (fun t => Real.sqrt ((t-c)^2+k)) x
 ((x-c)/Real.sqrt ((x-c)^2+k))
 (1/Real.sqrt ((x-c)^2+k)-(x-c)^2/(Real.sqrt ((x-c)^2+k))^3) := by
 have hs := (Real.sqrt_pos.2 hp).ne'
 convert (jet_quad c k x).sqrt hp using 1 <;> field_simp <;> ring

noncomputable def rr (c : ℝ) (p : Point) : ℝ := Real.sqrt ((p.1-c)^2+p.2.1^2+p.2.2^2)

theorem rr_pos (c : ℝ) (p : Point) (hy : 0 < p.2.2) : 0 < rr c p := by
 apply Real.sqrt_pos.2
 nlinarith [sq_nonneg (p.1-c),sq_nonneg p.2.1,sq_pos_of_pos hy]

theorem jet_rx (c : ℝ) (p : Point) (hy : 0 < p.2.2) :
 Jet (fun t => rr c (t,p.2.1,p.2.2)) p.1 ((p.1-c)/rr c p)
 (1/rr c p-(p.1-c)^2/(rr c p)^3) := by
 have hp : 0 < (p.1-c)^2+(p.2.1^2+p.2.2^2) := by
   nlinarith [sq_nonneg (p.1-c),sq_nonneg p.2.1,sq_pos_of_pos hy]
 simpa only [rr,add_assoc] using jet_radius c (p.2.1^2+p.2.2^2) p.1 hp

theorem jet_rw (c : ℝ) (p : Point) (hy : 0 < p.2.2) :
 Jet (fun t => rr c (p.1,t,p.2.2)) p.2.1 (p.2.1/rr c p)
 (1/rr c p-p.2.1^2/(rr c p)^3) := by
 have hp : 0 < (p.2.1-0)^2+((p.1-c)^2+p.2.2^2) := by
   nlinarith [sq_nonneg (p.1-c),sq_nonneg p.2.1,sq_pos_of_pos hy]
 have h := jet_radius 0 ((p.1-c)^2+p.2.2^2) p.2.1 hp
 simpa only [rr,sub_zero,add_comm,add_left_comm,add_assoc] using h

theorem jet_ry (c : ℝ) (p : Point) (hy : 0 < p.2.2) :
 Jet (fun t => rr c (p.1,p.2.1,t)) p.2.2 (p.2.2/rr c p)
 (1/rr c p-p.2.2^2/(rr c p)^3) := by
 have hp : 0 < (p.2.2-0)^2+((p.1-c)^2+p.2.1^2) := by
   nlinarith [sq_nonneg (p.1-c),sq_nonneg p.2.1,sq_pos_of_pos hy]
 have h := jet_radius 0 ((p.1-c)^2+p.2.1^2) p.2.2 hp
 simpa only [rr,sub_zero,add_comm,add_left_comm,add_assoc] using h
end KWBarrier437
