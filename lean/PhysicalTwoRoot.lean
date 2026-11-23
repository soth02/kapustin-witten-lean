import RadiusDerivatives

/-! Physical first and second derivatives of the two-root polarized polynomial.
This module does not assert a logarithmic residual sign or a comparison theorem. -/

noncomputable section
namespace KWPhysicalTwoRoot

open KWGeometryBounds
open scoped Topology

def physicalF (x w y p q u v : ℝ) : ℝ :=
  y * radius x w y p q * radius x w y u v + y^3/3

def firstX (x w y p q u v : ℝ) : ℝ :=
  y * (radius x w y u v * ((x-p) / radius x w y p q) +
    radius x w y p q * ((x-u) / radius x w y u v))

def firstW (x w y p q u v : ℝ) : ℝ :=
  y * (radius x w y u v * ((w-q) / radius x w y p q) +
    radius x w y p q * ((w-v) / radius x w y u v))

def firstY (x w y p q u v : ℝ) : ℝ :=
  y * (radius x w y u v * (y / radius x w y p q) +
    radius x w y p q * (y / radius x w y u v)) +
    (radius x w y p q * radius x w y u v + y^2)

theorem hasDerivAt_x (x w y p q u v : ℝ) (hy : 0 < y) :
    HasDerivAt (fun t => physicalF t w y p q u v) (firstX x w y p q u v) x := by
  have hr := KWRadiusDerivatives.hasDerivAt_x x w y p q hy
  have hs := KWRadiusDerivatives.hasDerivAt_x x w y u v hy
  have hd := ((hr.const_mul y).mul hs).add_const (y^3/3)
  convert hd using 1
  dsimp only [firstX]
  ring

theorem hasDerivAt_w (x w y p q u v : ℝ) (hy : 0 < y) :
    HasDerivAt (fun t => physicalF x t y p q u v) (firstW x w y p q u v) w := by
  have hr := KWRadiusDerivatives.hasDerivAt_w x w y p q hy
  have hs := KWRadiusDerivatives.hasDerivAt_w x w y u v hy
  have hd := ((hr.const_mul y).mul hs).add_const (y^3/3)
  convert hd using 1
  dsimp only [firstW]
  ring

theorem hasDerivAt_y (x w y p q u v : ℝ) (hy : 0 < y) :
    HasDerivAt (fun t => physicalF x w t p q u v) (firstY x w y p q u v) y := by
  have hr := KWRadiusDerivatives.hasDerivAt_y x w y p q hy
  have hs := KWRadiusDerivatives.hasDerivAt_y x w y u v hy
  have hd := (((hasDerivAt_id y).mul hr).mul hs).add
    ((hasDerivAt_id y).pow 3 |>.div_const 3)
  convert hd using 1
  dsimp only [firstY, id_eq]
  norm_num
  ring

theorem deriv_x (x w y p q u v : ℝ) (hy : 0 < y) :
    deriv (fun t => physicalF t w y p q u v) x = firstX x w y p q u v :=
  (hasDerivAt_x x w y p q u v hy).deriv

theorem deriv_w (x w y p q u v : ℝ) (hy : 0 < y) :
    deriv (fun t => physicalF x t y p q u v) w = firstW x w y p q u v :=
  (hasDerivAt_w x w y p q u v hy).deriv

theorem deriv_y (x w y p q u v : ℝ) (hy : 0 < y) :
    deriv (fun t => physicalF x w t p q u v) y = firstY x w y p q u v :=
  (hasDerivAt_y x w y p q u v hy).deriv

def radiusXX (x w y p q : ℝ) : ℝ :=
  deriv (deriv (fun t => radius t w y p q)) x

def radiusWW (x w y p q : ℝ) : ℝ :=
  deriv (deriv (fun t => radius x t y p q)) w

def radiusYY (x w y p q : ℝ) : ℝ :=
  deriv (deriv (fun t => radius x w t p q)) y

theorem hasDerivAt_ratioX (x w y p q : ℝ) (hy : 0 < y) :
    HasDerivAt (fun t => (t-p) / radius t w y p q) (radiusXX x w y p q) x := by
  unfold radiusXX
  rw [KWRadiusDerivatives.deriv_xx x w y p q hy]
  have h : 0 < (x-p)^2 + ((w-q)^2+y^2) := by positivity
  simpa only [KWRadiusDerivatives.quadRadius_def, radius, add_assoc] using
    KWRadiusDerivatives.hasDerivAt_quadRatio ((w-q)^2+y^2) p x h

theorem hasDerivAt_ratioW (x w y p q : ℝ) (hy : 0 < y) :
    HasDerivAt (fun t => (t-q) / radius x t y p q) (radiusWW x w y p q) w := by
  unfold radiusWW
  rw [KWRadiusDerivatives.deriv_ww x w y p q hy]
  have h : 0 < (w-q)^2 + ((x-p)^2+y^2) := by positivity
  simpa only [KWRadiusDerivatives.quadRadius_def, radius, add_assoc, add_left_comm] using
    KWRadiusDerivatives.hasDerivAt_quadRatio ((x-p)^2+y^2) q w h

theorem hasDerivAt_ratioY (x w y p q : ℝ) (hy : 0 < y) :
    HasDerivAt (fun t => t / radius x w t p q) (radiusYY x w y p q) y := by
  unfold radiusYY
  rw [KWRadiusDerivatives.deriv_yy x w y p q hy]
  have h : 0 < (y-0)^2 + ((x-p)^2+(w-q)^2) := by
    simp only [sub_zero]
    positivity
  simpa only [KWRadiusDerivatives.quadRadius_def, radius, sub_zero, add_assoc,
    add_comm, add_left_comm] using
    KWRadiusDerivatives.hasDerivAt_quadRatio ((x-p)^2+(w-q)^2) 0 y h

def secondX (x w y p q u v : ℝ) : ℝ :=
  y * (radius x w y u v * radiusXX x w y p q +
    2 * ((x-p)/radius x w y p q) * ((x-u)/radius x w y u v) +
    radius x w y p q * radiusXX x w y u v)

def secondW (x w y p q u v : ℝ) : ℝ :=
  y * (radius x w y u v * radiusWW x w y p q +
    2 * ((w-q)/radius x w y p q) * ((w-v)/radius x w y u v) +
    radius x w y p q * radiusWW x w y u v)

def secondY (x w y p q u v : ℝ) : ℝ :=
  y * (radius x w y u v * radiusYY x w y p q +
    2 * (y/radius x w y p q) * (y/radius x w y u v) +
    radius x w y p q * radiusYY x w y u v) +
    2 * (radius x w y u v * (y/radius x w y p q) +
      radius x w y p q * (y/radius x w y u v)) + 2*y

theorem hasDerivAt_firstX (x w y p q u v : ℝ) (hy : 0 < y) :
    HasDerivAt (fun t => firstX t w y p q u v) (secondX x w y p q u v) x := by
  have hr := KWRadiusDerivatives.hasDerivAt_x x w y p q hy
  have hs := KWRadiusDerivatives.hasDerivAt_x x w y u v hy
  have hd := ((hs.mul (hasDerivAt_ratioX x w y p q hy)).add
    (hr.mul (hasDerivAt_ratioX x w y u v hy))).const_mul y
  convert hd using 1
  dsimp only [secondX]
  ring

theorem hasDerivAt_firstW (x w y p q u v : ℝ) (hy : 0 < y) :
    HasDerivAt (fun t => firstW x t y p q u v) (secondW x w y p q u v) w := by
  have hr := KWRadiusDerivatives.hasDerivAt_w x w y p q hy
  have hs := KWRadiusDerivatives.hasDerivAt_w x w y u v hy
  have hd := ((hs.mul (hasDerivAt_ratioW x w y p q hy)).add
    (hr.mul (hasDerivAt_ratioW x w y u v hy))).const_mul y
  convert hd using 1
  dsimp only [secondW]
  ring

theorem hasDerivAt_firstY (x w y p q u v : ℝ) (hy : 0 < y) :
    HasDerivAt (fun t => firstY x w t p q u v) (secondY x w y p q u v) y := by
  have hr := KWRadiusDerivatives.hasDerivAt_y x w y p q hy
  have hs := KWRadiusDerivatives.hasDerivAt_y x w y u v hy
  have hd := ((hasDerivAt_id y).mul
    ((hs.mul (hasDerivAt_ratioY x w y p q hy)).add
      (hr.mul (hasDerivAt_ratioY x w y u v hy)))).add
        ((hr.mul hs).add ((hasDerivAt_id y).pow 2))
  convert hd using 1
  dsimp only [secondY, id_eq]
  norm_num
  ring

theorem deriv_xx (x w y p q u v : ℝ) (hy : 0 < y) :
    deriv (deriv (fun t => physicalF t w y p q u v)) x = secondX x w y p q u v := by
  have heq : deriv (fun t => physicalF t w y p q u v) =ᶠ[𝓝 x]
      (fun t => firstX t w y p q u v) :=
    Filter.Eventually.of_forall (fun t => deriv_x t w y p q u v hy)
  exact ((hasDerivAt_firstX x w y p q u v hy).congr_of_eventuallyEq heq).deriv

theorem deriv_ww (x w y p q u v : ℝ) (hy : 0 < y) :
    deriv (deriv (fun t => physicalF x t y p q u v)) w = secondW x w y p q u v := by
  have heq : deriv (fun t => physicalF x t y p q u v) =ᶠ[𝓝 w]
      (fun t => firstW x t y p q u v) :=
    Filter.Eventually.of_forall (fun t => deriv_w x t y p q u v hy)
  exact ((hasDerivAt_firstW x w y p q u v hy).congr_of_eventuallyEq heq).deriv

theorem deriv_yy (x w y p q u v : ℝ) (hy : 0 < y) :
    deriv (deriv (fun t => physicalF x w t p q u v)) y = secondY x w y p q u v := by
  have hp : ∀ᶠ t in 𝓝 y, 0 < t :=
    (isOpen_lt continuous_const continuous_id).mem_nhds hy
  have heq : deriv (fun t => physicalF x w t p q u v) =ᶠ[𝓝 y]
      (fun t => firstY x w t p q u v) :=
    hp.mono (fun t ht => deriv_y x w t p q u v ht)
  exact ((hasDerivAt_firstY x w y p q u v hy).congr_of_eventuallyEq heq).deriv

def radialDot (x w y p q u v : ℝ) : ℝ :=
  ((x-p)/radius x w y p q) * ((x-u)/radius x w y u v) +
  ((w-q)/radius x w y p q) * ((w-v)/radius x w y u v) +
  (y/radius x w y p q) * (y/radius x w y u v)

theorem laplacian_physicalF (x w y p q u v : ℝ) (hy : 0 < y) :
    deriv (deriv (fun t => physicalF t w y p q u v)) x +
    deriv (deriv (fun t => physicalF x t y p q u v)) w +
    deriv (deriv (fun t => physicalF x w t p q u v)) y =
    y * (4 * radius x w y u v / radius x w y p q +
      4 * radius x w y p q / radius x w y u v +
      2 * radialDot x w y p q u v + 2) := by
  rw [deriv_xx x w y p q u v hy, deriv_ww x w y p q u v hy,
    deriv_yy x w y p q u v hy]
  have hr : radiusXX x w y p q + radiusWW x w y p q + radiusYY x w y p q =
      2 / radius x w y p q := KWRadiusDerivatives.laplacian_radius x w y p q hy
  have hs : radiusXX x w y u v + radiusWW x w y u v + radiusYY x w y u v =
      2 / radius x w y u v := KWRadiusDerivatives.laplacian_radius x w y u v hy
  calc
    _ = y * (radius x w y u v * (radiusXX x w y p q + radiusWW x w y p q +
        radiusYY x w y p q) + radius x w y p q * (radiusXX x w y u v +
        radiusWW x w y u v + radiusYY x w y u v) + 2 * radialDot x w y p q u v) +
        2 * (radius x w y u v * (y/radius x w y p q) +
          radius x w y p q * (y/radius x w y u v)) + 2*y := by
      dsimp only [secondX, secondW, secondY, radialDot]
      ring
    _ = _ := by rw [hr, hs]; ring

#print axioms hasDerivAt_firstX
#print axioms hasDerivAt_firstW
#print axioms hasDerivAt_firstY
#print axioms deriv_xx
#print axioms deriv_ww
#print axioms deriv_yy
#print axioms laplacian_physicalF
end KWPhysicalTwoRoot
