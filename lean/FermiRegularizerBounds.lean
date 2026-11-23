import FermiResidualProfile

/-! Bounds for the actual rational regularizer. They use only the two-root
geometry, positive height and an ordinary boundary projection. Constants
are numerical and independent of the distance to the roots. No scalar PDE,
derivative rate, source estimate or integrability is assumed or proved. -/
noncomputable section
namespace KWTargetFermiRegularizerBounds
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary
open KWTargetOrdinaryBound KWTargetFermiResidualProfile

private theorem full_square (d : Data) (p : Point) (j : Fin 2) :
    (distance d j p)^2=(planarDistance d j (boundaryPoint p))^2+(p 3)^2 := by
  unfold distance planarDistance boundaryPoint
  rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  rfl

private theorem product_square (d : Data) (p : Point) :
    (distanceProduct d p)^2=
      ((planarDistance d 0 (boundaryPoint p))^2+(p 3)^2)*
      ((planarDistance d 1 (boundaryPoint p))^2+(p 3)^2) := by
  rw [distanceProduct,mul_pow,full_square,full_square]

private theorem distance_positive (d : Data) (p : Point) (hp : p∈halfSpace) :
    0<distanceProduct d p := by
  have hy : 0<p 3 := hp
  unfold distanceProduct distance
  positivity

private theorem modulus_le_product (d : Data) (p : Point) :
    boundaryModulus d (boundaryPoint p)≤distanceProduct d p := by
  have hh (j : Fin 2) : planarDistance d j (boundaryPoint p)≤distance d j p := by
    have hs := full_square d p j
    have h0 : 0≤planarDistance d j (boundaryPoint p) := Real.sqrt_nonneg _
    have h1 : 0≤distance d j p := Real.sqrt_nonneg _
    nlinarith [sq_nonneg (p 3)]
  rw [modulus_product]
  exact mul_le_mul (hh 0) (hh 1) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- The normalized polynomial modulus is positive and at most one.
Ordinary projection is needed for strict positivity, not for the upper bound. -/
theorem modulus_ratio_bounds (d : Data) (p : Point) (hp : p∈halfSpace)
    (ho : boundaryPoint p∈ordinaryBoundary d) :
    0<modulusRatio d p ∧ modulusRatio d p≤1 := by
  have hD := distance_positive d p hp
  have hB : 0<boundaryModulus d (boundaryPoint p) := ho
  exact ⟨div_pos hB hD,(div_le_one hD).mpr (modulus_le_product d p)⟩

private theorem root_positive (d : Data) (p : Point)
    (ho : boundaryPoint p∈ordinaryBoundary d) :
    0<rootDistance d (boundaryPoint p) := by
  have hB : 0<boundaryModulus d (boundaryPoint p) := ho
  rw [modulus_product] at hB
  have h0 : 0≤planarDistance d 0 (boundaryPoint p) := Real.sqrt_nonneg _
  have h1 : 0≤planarDistance d 1 (boundaryPoint p) := Real.sqrt_nonneg _
  apply lt_min <;> nlinarith

private theorem denominator_lower (d : Data) (p : Point) :
    (rootDistance d (boundaryPoint p))^2*
      ((planarDistance d 0 (boundaryPoint p))^2+
        (planarDistance d 1 (boundaryPoint p))^2+(p 3)^2) ≤
      distanceProduct d p*(distanceProduct d p+boundaryModulus d (boundaryPoint p)) := by
  let a := planarDistance d 0 (boundaryPoint p)
  let b := planarDistance d 1 (boundaryPoint p)
  let m := rootDistance d (boundaryPoint p)
  have ha : 0≤a := Real.sqrt_nonneg _
  have hb : 0≤b := Real.sqrt_nonneg _
  have hm : 0≤m := le_min ha hb
  have hma : m≤a := min_le_left _ _
  have hmb : m≤b := min_le_right _ _
  have hma2 : m^2≤a^2 := (sq_le_sq₀ hm ha).mpr hma
  have hmb2 : m^2≤b^2 := (sq_le_sq₀ hm hb).mpr hmb
  have hA := mul_le_mul_of_nonneg_right hmb2 (sq_nonneg a)
  have hB := mul_le_mul_of_nonneg_right hma2 (sq_nonneg b)
  have hY := mul_le_mul_of_nonneg_right hma2 (sq_nonneg (p 3))
  have hprod := product_square d p
  have hmod := modulus_product d (boundaryPoint p)
  have hbound := modulus_le_product d p
  have hmod0 : 0≤boundaryModulus d (boundaryPoint p) := Real.sqrt_nonneg _
  have hcross := mul_le_mul_of_nonneg_right hbound hmod0
  change m^2*(a^2+b^2+(p 3)^2)≤_
  change (distanceProduct d p)^2=(a^2+(p 3)^2)*(b^2+(p 3)^2) at hprod
  change boundaryModulus d (boundaryPoint p)=a*b at hmod
  rw [hmod] at hcross ⊢
  nlinarith [mul_nonneg (sq_nonneg b) (sq_nonneg (p 3)),sq_nonneg ((p 3)^2)]

/-- The cancelled height discrepancy is bounded by y/d(z)^2 with constant
ONE. This holds at every positive height; no y≤d(z) restriction is needed. -/
theorem height_discrepancy_bounds (d : Data) (p : Point) (hp : p∈halfSpace)
    (ho : boundaryPoint p∈ordinaryBoundary d) :
    0≤heightDiscrepancy d p ∧
      heightDiscrepancy d p≤p 3/(rootDistance d (boundaryPoint p))^2 := by
  have hy : 0<p 3 := hp
  have hD := distance_positive d p hp
  have hB : 0<boundaryModulus d (boundaryPoint p) := ho
  have hm := root_positive d p ho
  have hden : 0<distanceProduct d p*(distanceProduct d p+boundaryModulus d (boundaryPoint p)) :=
    mul_pos hD (add_pos hD hB)
  constructor
  · unfold heightDiscrepancy
    positivity
  · unfold heightDiscrepancy
    apply (div_le_div_iff₀ hden (sq_pos_of_pos hm)).mpr
    have hh := mul_le_mul_of_nonneg_left (denominator_lower d p) hy.le
    nlinarith

end KWTargetFermiRegularizerBounds
