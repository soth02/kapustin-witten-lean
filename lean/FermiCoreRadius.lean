import FermiCoreGeometry
import OrdinaryScalarBound

/-! The actual nearest root and spatial radius on a strict strand core.
Nearest-root selection is derived from the separated cutoffs in ValidData,
not supplied as a hypothesis. No scalar or field assumption is used. -/
noncomputable section
namespace KWTargetFermiCoreRadius
open KWTargetPerturbation KWTargetApproximation KWTargetOrdinaryBound
open KWTargetFermiCoreGeometry

private theorem radius_square (d : Data) (j : Fin 2) (p : Point) :
    (distance d j p)^2=(planarDistance d j (boundaryPoint p))^2+(p 3)^2 := by
  unfold distance planarDistance boundaryPoint
  rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  rfl

/-- The root labelling of a strict core agrees with the actual minimum of
the two planar distances. Both +a and −a cases are proved from ValidData. -/
theorem root_distance_on_core (d : Data) (hd : ValidData d) (j : Fin 2)
    (p : Point) (hcore : boundaryPoint p∈core d j) :
    rootDistance d (boundaryPoint p)=planarDistance d j (boundaryPoint p) := by
  have ha := hd.1
  have hr1 := hd.2.1
  have hr12 := hd.2.2.1
  have hr2 := hd.2.2.2.1
  have hr : d.r1<d.a := by linarith
  change (p 1-center d j)^2+(p 2)^2<d.r1^2 at hcore
  have hx : -d.r1<p 1-center d j ∧ p 1-center d j<d.r1 := by
    constructor <;> nlinarith [sq_nonneg (p 2)]
  fin_cases j
  · have hxp : 0<p 1 := by simp [center] at hx; linarith
    have hle : planarDistance d 0 (boundaryPoint p)≤planarDistance d 1 (boundaryPoint p) := by
      apply Real.sqrt_le_sqrt
      simp [center,boundaryPoint]
      nlinarith [mul_pos ha hxp]
    exact min_eq_left hle
  · have hxp : p 1<0 := by simp [center] at hx; linarith
    have hle : planarDistance d 1 (boundaryPoint p)≤planarDistance d 0 (boundaryPoint p) := by
      apply Real.sqrt_le_sqrt
      simp [center,boundaryPoint]
      nlinarith [mul_neg_of_pos_of_neg ha hxp]
    exact min_eq_right hle

/-- On the thin side y≤d(z), the actual spatial radius to the selected root
is at most twice d(z). Positive height is an explicit domain condition. -/
theorem thin_radius_bound (d : Data) (hd : ValidData d) (j : Fin 2)
    (p : Point) (hp : p∈halfSpace) (hcore : boundaryPoint p∈core d j)
    (hthin : p 3≤rootDistance d (boundaryPoint p)) :
    distance d j p≤2*rootDistance d (boundaryPoint p) := by
  have he := root_distance_on_core d hd j p hcore
  have hs := radius_square d j p
  have hy : 0<p 3 := hp
  have hr : 0≤planarDistance d j (boundaryPoint p) := Real.sqrt_nonneg _
  have hR : 0≤distance d j p := Real.sqrt_nonneg _
  rw [he] at hthin ⊢
  nlinarith

/-- On the complementary north side c*d(z)≤y, the spatial radius is
bounded by (1+1/c)y. The constant depends only on the chosen collar width. -/
theorem north_radius_bound (d : Data) (hd : ValidData d) (j : Fin 2)
    (p : Point) (hp : p∈halfSpace) (hcore : boundaryPoint p∈core d j)
    (c : ℝ) (hc : 0<c) (hnorth : c*rootDistance d (boundaryPoint p)≤p 3) :
    distance d j p≤(1+1/c)*p 3 := by
  have he := root_distance_on_core d hd j p hcore
  have hs := radius_square d j p
  have hy : 0<p 3 := hp
  have hr : 0≤planarDistance d j (boundaryPoint p) := Real.sqrt_nonneg _
  have hR : 0≤distance d j p := Real.sqrt_nonneg _
  have htriangle : distance d j p≤planarDistance d j (boundaryPoint p)+p 3 := by
    nlinarith [mul_nonneg hr hy.le]
  rw [he] at hnorth
  have hplane : planarDistance d j (boundaryPoint p)≤p 3/c :=
    (le_div_iff₀ hc).mpr (by simpa [mul_comm] using hnorth)
  calc
    distance d j p≤planarDistance d j (boundaryPoint p)+p 3 := htriangle
    _ ≤ p 3/c+p 3 := add_le_add_right hplane _
    _ = (1+1/c)*p 3 := by ring

end KWTargetFermiCoreRadius
