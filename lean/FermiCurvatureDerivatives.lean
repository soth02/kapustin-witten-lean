import FermiCoreGeometry
import StaticKWDerivatives

/-! Actual spatial derivatives of the Fermi curvature coefficient. The frame
bracket below is the coordinate Lie-bracket formula, evaluated using actual
coordinate derivatives. The divergence is the coordinate formula for the
volume density H. Identifying these with the physical Euclidean frame and
physical source remains a separate geometric theorem. No scalar jet or PDE
is assumed here. Time derivatives are neither specified nor set to zero. -/
noncomputable section
namespace KWTargetFermiCurvature
open KWTargetApproximation KWTargetPerturbation KWTargetFermiCoreGeometry
open KWStaticKWDerivatives (HasCoordDeriv coordDeriv slice)

def coefficient (d : Data) (s : Amplitude) (j : Fin 2) (p : Point) : ℝ :=
  curvature d s j (p 0)/(1-curvature d s j (p 0)*p 2)

def factor (d : Data) (s : Amplitude) (j : Fin 2) (p : Point) : ℝ :=
  tangentFactor d s j (boundaryPoint p)

private theorem factor_formula (d : Data) (s : Amplitude) (j : Fin 2) (p : Point) :
    factor d s j p=alpha d s j (p 0)*(1-curvature d s j (p 0)*p 2) := rfl

private theorem alpha_ne (d : Data) (s : Amplitude) (j : Fin 2) (t : ℝ) :
    alpha d s j t≠0 := ne_of_gt (by unfold alpha; positivity)

theorem factor_ne_zero (d : Data) (s : Amplitude) (j : Fin 2) (p : Point)
    (hn : 1-curvature d s j (p 0)*p 2≠0) : factor d s j p≠0 := by
  exact mul_ne_zero (alpha_ne d s j (p 0)) hn

/-- Genuine slice derivatives; no smoothness of the time profile is needed
when differentiating only x,w,y at fixed t. -/
theorem coefficient_has_spatial_derivatives (d : Data) (s : Amplitude)
    (j : Fin 2) (p : Point) (hn : 1-curvature d s j (p 0)*p 2≠0) :
    HasCoordDeriv (coefficient d s j) p 1 0 ∧
    HasCoordDeriv (coefficient d s j) p 2 ((coefficient d s j p)^2) ∧
    HasCoordDeriv (coefficient d s j) p 3 0 := by
  constructor
  · simpa [HasCoordDeriv,slice,coefficient] using
      hasDerivAt_const (p 1) (coefficient d s j p)
  constructor
  · change HasDerivAt (fun r : ℝ => curvature d s j (p 0)/(1-curvature d s j (p 0)*r))
      ((curvature d s j (p 0)/(1-curvature d s j (p 0)*p 2))^2) (p 2)
    have hh := (hasDerivAt_const (p 2) (curvature d s j (p 0))).div
      ((hasDerivAt_const (p 2) (1:ℝ)).sub
        ((hasDerivAt_id (p 2)).const_mul (curvature d s j (p 0)))) hn
    convert hh using 1
    dsimp
    field_simp
    ring
  · simpa [HasCoordDeriv,slice,coefficient] using
      hasDerivAt_const (p 3) (coefficient d s j p)

theorem coefficient_spatial_derivatives (d : Data) (s : Amplitude)
    (j : Fin 2) (p : Point) (hn : 1-curvature d s j (p 0)*p 2≠0) :
    coordDeriv (coefficient d s j) p 1=0 ∧
    coordDeriv (coefficient d s j) p 2=(coefficient d s j p)^2 ∧
    coordDeriv (coefficient d s j) p 3=0 := by
  obtain ⟨hx,hw,hy⟩ := coefficient_has_spatial_derivatives d s j p hn
  exact ⟨hx.deriv,hw.deriv,hy.deriv⟩

private theorem factor_has_w_derivative (d : Data) (s : Amplitude)
    (j : Fin 2) (p : Point) :
    HasCoordDeriv (factor d s j) p 2
      (-alpha d s j (p 0)*curvature d s j (p 0)) := by
  change HasDerivAt (fun r : ℝ => alpha d s j (p 0)*(1-curvature d s j (p 0)*r))
    (-alpha d s j (p 0)*curvature d s j (p 0)) (p 2)
  have hh := ((hasDerivAt_const (p 2) (1:ℝ)).sub
    ((hasDerivAt_id (p 2)).const_mul (curvature d s j (p 0)))).const_mul
      (alpha d s j (p 0))
  simpa [mul_comm] using hh

theorem factor_w_derivative (d : Data) (s : Amplitude) (j : Fin 2) (p : Point) :
    coordDeriv (factor d s j) p 2 =
      -alpha d s j (p 0)*curvature d s j (p 0) :=
  (factor_has_w_derivative d s j p).deriv

private theorem inverse_factor_has_w_derivative (d : Data) (s : Amplitude)
    (j : Fin 2) (p : Point) (hn : 1-curvature d s j (p 0)*p 2≠0) :
    HasCoordDeriv (fun q => (factor d s j q)⁻¹) p 2
      (coefficient d s j p*(factor d s j p)⁻¹) := by
  have hh := (factor_has_w_derivative d s j p).inv (factor_ne_zero d s j p hn)
  change HasDerivAt (fun r : ℝ => (alpha d s j (p 0)*(1-curvature d s j (p 0)*r))⁻¹)
    (coefficient d s j p*(factor d s j p)⁻¹) (p 2)
  change HasDerivAt (fun r : ℝ => (alpha d s j (p 0)*(1-curvature d s j (p 0)*r))⁻¹)
    (-(-alpha d s j (p 0)*curvature d s j (p 0))/(factor d s j p)^2) (p 2) at hh
  convert hh using 1
  dsimp [coefficient]
  rw [factor_formula]
  have ha := alpha_ne d s j (p 0)
  field_simp [ha,hn]
  ring

theorem inverse_factor_w_derivative (d : Data) (s : Amplitude)
    (j : Fin 2) (p : Point) (hn : 1-curvature d s j (p 0)*p 2≠0) :
    coordDeriv (fun q => (factor d s j q)⁻¹) p 2 =
      coefficient d s j p*(factor d s j p)⁻¹ :=
  (inverse_factor_has_w_derivative d s j p hn).deriv

abbrev CoordinateVectorField := Point → Point

/-- Coordinate coefficients of e0=H⁻¹∂t and ei=∂i for i=1,2,3. -/
def coordinateFrame (d : Data) (s : Amplitude) (j : Fin 2)
    (i : Fin 4) : CoordinateVectorField :=
  fun p => if i=0 then ![(factor d s j p)⁻¹,0,0,0] else Pi.single i 1

/-- Standard coordinate Lie bracket, with actual derivative evaluators. -/
def coordinateBracket (X Y : CoordinateVectorField) (p : Point) : Point :=
  fun k => ∑ i : Fin 4,
    (X p i*coordDeriv (fun q => Y q k) p i-
      Y p i*coordDeriv (fun q => X q k) p i)

private theorem derivative_const (v : ℝ) (p : Point) (i : Fin 4) :
    coordDeriv (fun _ => v) p i=0 := by
  exact (hasDerivAt_const (p i) v).deriv

/-- The only needed nonzero frame bracket has the frozen negative sign.
This is a coordinate-frame calculation, not a physical-source pullback. -/
theorem frame_bracket_02 (d : Data) (s : Amplitude) (j : Fin 2)
    (p : Point) (hn : 1-curvature d s j (p 0)*p 2≠0) :
    coordinateBracket (coordinateFrame d s j 0) (coordinateFrame d s j 2) p =
      (-coefficient d s j p) • coordinateFrame d s j 0 p := by
  have hw := inverse_factor_w_derivative d s j p hn
  ext k
  fin_cases k <;>
    simp [coordinateBracket,coordinateFrame,Fin.sum_univ_four,Pi.single_apply,
      derivative_const,Pi.smul_apply,hw,Matrix.vecHead,Matrix.vecTail]

/-- Coordinate volume-divergence formula for density H. It agrees with a
positive volume density on H>0; no physical divergence identification is
asserted by this definition. -/
def volumeDivergence (d : Data) (s : Amplitude) (j : Fin 2)
    (X : CoordinateVectorField) (p : Point) : ℝ :=
  (factor d s j p)⁻¹ * ∑ i : Fin 4,
    coordDeriv (fun q => factor d s j q*X q i) p i

theorem frame2_volume_divergence (d : Data) (s : Amplitude) (j : Fin 2)
    (p : Point) (hn : 1-curvature d s j (p 0)*p 2≠0) :
    volumeDivergence d s j (coordinateFrame d s j 2) p =
      -coefficient d s j p := by
  simp only [volumeDivergence,coordinateFrame,show (2:Fin 4)≠0 by decide,if_false,
    Fin.sum_univ_four,Pi.single_apply]
  simp only [show (0:Fin 4)≠2 by decide,show (1:Fin 4)≠2 by decide,
    show (3:Fin 4)≠2 by decide,if_false,if_true,mul_zero,mul_one,
    derivative_const,zero_add,add_zero]
  rw [factor_w_derivative,factor_formula]
  dsimp [coefficient]
  have ha := alpha_ne d s j (p 0)
  field_simp
  ring

end KWTargetFermiCurvature
