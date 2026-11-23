import KnotValueDefinitions
import OrdinaryScalarEquation

/-! Actual simple-knot reference, including the nonvanishing other-root
factor. This calculation is valid above the knot axis as well as off it. -/
set_option autoImplicit false
noncomputable section
namespace KWKnotEquation
open KWCoordinateLaplacian KWTargetApproximation KWMinimumTarget KWKnotValue
open Set Filter
open scoped Topology ContDiff

def fullSquare (a : ℝ) (p : KWCoordinateLaplacian.Point) : ℝ :=
  (p.1-a)^2+p.2.1^2+p.2.2^2

def fullLog (a : ℝ) (p : KWCoordinateLaplacian.Point) : ℝ :=
  Real.log (fullSquare a p)

def reference (d : Data) (j : Fin 2) (p : KWCoordinateLaplacian.Point) : ℝ :=
  KWTargetOrdinaryScalar.logHeight p + (1/2:ℝ)*
    (KWTargetOrdinaryScalar.planarLog (center d (Fin.rev j)) p + fullLog (center d j) p)

theorem full_square_positive (a : ℝ) (p : KWCoordinateLaplacian.Point)
    (hy : 0<p.2.2) : 0<fullSquare a p := by
  dsimp [fullSquare]
  nlinarith [sq_nonneg (p.1-a),sq_nonneg p.2.1,sq_pos_of_pos hy]

theorem quadratic_log_second (a x b : ℝ) (hp : 0<(x-a)^2+b) :
    SliceRegular1 (fun t=>Real.log ((t-a)^2+b)) x ∧
    deriv (deriv (fun t=>Real.log ((t-a)^2+b))) x =
      (2*((x-a)^2+b)-(2*(x-a))^2)/((x-a)^2+b)^2 := by
  have hd (t : ℝ) : HasDerivAt (fun t=> (t-a)^2+b) (2*(t-a)) t := by
    simpa using (((hasDerivAt_id t).sub_const a).pow 2).add_const b
  have hc : Continuous (fun t : ℝ=>(t-a)^2+b) := by fun_prop
  have he : ∀ᶠ t in 𝓝 x, HasDerivAt (fun t=>(t-a)^2+b) (2*(t-a)) t ∧
      (t-a)^2+b≠0 :=
    (hc.continuousAt.eventually (eventually_ne_nhds (ne_of_gt hp))).mono
      (fun t ht=>⟨hd t,ht⟩)
  have hdd : HasDerivAt (fun t : ℝ=>2*(t-a)) 2 x := by
    simpa using ((hasDerivAt_id x).sub_const a).const_mul 2
  exact ⟨KWPhysicalComparison.sliceRegular1_log_of_jets _ _ _ _ he hdd,
    KWLogResidual.deriv_deriv_log _ _ _ _ he hdd⟩

theorem full_log_regular_laplacian (a : ℝ) (p : KWCoordinateLaplacian.Point)
    (hp : 0<fullSquare a p) :
    SliceRegular (fullLog a) p ∧ laplacian (fullLog a) p=2/fullSquare a p := by
  rcases p with ⟨x,w,y⟩
  have hx := quadratic_log_second a x (w^2+y^2) (by simpa [fullSquare,add_assoc] using hp)
  have hw := quadratic_log_second 0 w ((x-a)^2+y^2) (by
    dsimp [fullSquare] at hp
    simpa only [sub_zero] using (show 0<w^2+((x-a)^2+y^2) by nlinarith))
  have hy := quadratic_log_second 0 y ((x-a)^2+w^2) (by
    dsimp [fullSquare] at hp
    simpa only [sub_zero] using (show 0<y^2+((x-a)^2+w^2) by nlinarith))
  have ex : (fun t : ℝ=>Real.log ((t-a)^2+(w^2+y^2)))=
      (fun t=>Real.log ((t-a)^2+w^2+y^2)) := by funext t; congr 1; ring
  have ew : (fun t : ℝ=>Real.log ((t-0)^2+((x-a)^2+y^2)))=
      (fun t=>Real.log ((x-a)^2+t^2+y^2)) := by funext t; congr 1; ring
  have ey : (fun t : ℝ=>Real.log ((t-0)^2+((x-a)^2+w^2)))=
      (fun t=>Real.log ((x-a)^2+w^2+t^2)) := by funext t; congr 1; ring
  rw [ex] at hx
  rw [ew] at hw
  rw [ey] at hy
  refine ⟨⟨hx.1,hw.1,hy.1⟩,?_⟩
  change deriv (deriv (fun t=>Real.log ((t-a)^2+w^2+y^2))) x +
    deriv (deriv (fun t=>Real.log ((x-a)^2+t^2+y^2))) w +
    deriv (deriv (fun t=>Real.log ((x-a)^2+w^2+t^2))) y = _
  rw [hx.2,hw.2,hy.2]
  dsimp [fullSquare]
  simp only [sub_zero]
  rw [show (x-a)^2+(w^2+y^2)=(x-a)^2+w^2+y^2 by ring,
    show w^2+((x-a)^2+y^2)=(x-a)^2+w^2+y^2 by ring,
    show y^2+((x-a)^2+w^2)=(x-a)^2+w^2+y^2 by ring]
  have hn : (x-a)^2+w^2+y^2≠0 := ne_of_gt hp
  field_simp [hn]
  ring

theorem reference_regular_laplacian (d : Data) (j : Fin 2)
    (p : KWCoordinateLaplacian.Point) (hy : 0<p.2.2)
    (ho : 0<KWTargetOrdinaryScalar.planarSquare (center d (Fin.rev j)) p) :
    SliceRegular (reference d j) p ∧ laplacian (reference d j) p=
      -1/p.2.2^2+1/fullSquare (center d j) p := by
  have hh := KWTargetOrdinaryScalar.log_height_regular_laplacian p hy
  have hother := KWTargetOrdinaryScalar.planar_log_regular_harmonic _ p ho
  have hr := full_log_regular_laplacian (center d j) p (full_square_positive _ _ hy)
  have hsum := sliceRegular_add hother.1 hr.1
  have hscale := KWFinitePunctureComparison.scaled_regular_laplacian
    (fun q=>KWTargetOrdinaryScalar.planarLog (center d (Fin.rev j)) q+fullLog (center d j) q)
    p (1/2) hsum
  refine ⟨sliceRegular_add hh.1 hscale.1,?_⟩
  unfold reference
  rw [laplacian_add hh.1 hscale.1,hh.2,hscale.2,
    laplacian_add hother.1 hr.1,hother.2,hr.2]
  ring

theorem reference_eq_literal (d : Data) (j : Fin 2)
    (p : KWCoordinateLaplacian.Point) (hy : 0<p.2.2)
    (ho : 0<KWTargetOrdinaryScalar.planarSquare (center d (Fin.rev j)) p) :
    reference d j p =
      Real.log (KWTargetOrdinaryBound.planarDistance d (Fin.rev j)
        (boundaryPoint (spatialPoint p)))+
      Real.log ((spatialPoint p) 3*distance d j (spatialPoint p)) := by
  have hr := full_square_positive (center d j) p hy
  change _ = Real.log (Real.sqrt (KWTargetOrdinaryScalar.planarSquare (center d (Fin.rev j)) p))+
    Real.log (p.2.2*Real.sqrt (fullSquare (center d j) p))
  rw [Real.log_mul (ne_of_gt hy) (ne_of_gt (Real.sqrt_pos.mpr hr)),
    Real.log_sqrt ho.le,Real.log_sqrt hr.le]
  dsimp [reference,KWTargetOrdinaryScalar.logHeight,KWTargetOrdinaryScalar.planarLog,fullLog]
  ring

end KWKnotEquation
