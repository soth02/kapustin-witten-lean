import MinimumTarget
import ScalarResponse

/-! Actual coarse ordinary-collar bound from the supplied global S2 bracket.
The geometry and logarithm arguments are proved from the actual polynomial
and radii. No scalar PDE, derivative estimate, or boundary rate is assumed. -/
noncomputable section
namespace KWTargetOrdinaryBound
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget

def planarDistance (d : Data) (j : Fin 2) (q : BoundaryPoint) : ℝ :=
  Real.sqrt ((q 1-center d j)^2+(q 2)^2)

def rootDistance (d : Data) (q : BoundaryPoint) : ℝ :=
  min (planarDistance d 0 q) (planarDistance d 1 q)

def ordinaryRemainder (d : Data) (q : BoundaryPoint) (y : ℝ) : ℝ :=
  U d (extendPoint q y)-Real.log (y*boundaryModulus d q)

private theorem planar_nonneg (d : Data) (j : Fin 2) (q : BoundaryPoint) :
    0 ≤ planarDistance d j q := Real.sqrt_nonneg _

private theorem planar_sq (d : Data) (j : Fin 2) (q : BoundaryPoint) :
    (planarDistance d j q)^2=(q 1-center d j)^2+(q 2)^2 := by
  exact Real.sq_sqrt (by positivity)

private theorem full_sq (d : Data) (j : Fin 2) (q : BoundaryPoint) (y : ℝ) :
    (distance d j (extendPoint q y))^2=(planarDistance d j q)^2+y^2 := by
  rw [planar_sq]
  exact Real.sq_sqrt (by positivity)

private theorem polynomial_parts (d : Data) (q : BoundaryPoint) :
    Pr d (extendPoint q 0)=(q 1)^2-(q 2)^2-d.a^2 ∧
    KWTargetApproximation.Pi d (extendPoint q 0)=2*q 1*q 2 := by
  simp [Pr,KWTargetApproximation.Pi,roots,KWScalarCoordinateBridge.polyRe,
    KWScalarCoordinateBridge.polyIm,KWComplexRootPotential.polynomial,
    KWComplexRootPotential.factor,extendPoint]
  constructor <;> ring

/-- The denominator really is the modulus of the fixed two-root polynomial. -/
theorem modulus_product (d : Data) (q : BoundaryPoint) :
    boundaryModulus d q=planarDistance d 0 q*planarDistance d 1 q := by
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _)
    (mul_nonneg (planar_nonneg d 0 q) (planar_nonneg d 1 q))).mp
  change (boundaryModulus d q)^2=_
  have hb : (boundaryModulus d q)^2=
      (Pr d (extendPoint q 0))^2+(KWTargetApproximation.Pi d (extendPoint q 0))^2 :=
    Real.sq_sqrt (by positivity)
  rw [hb,mul_pow,planar_sq,planar_sq,(polynomial_parts d q).1,(polynomial_parts d q).2]
  simp only [KWTargetApproximation.center]
  norm_num
  ring

theorem collar_nonvanishing (d : Data) (q : BoundaryPoint) (y : ℝ)
    (hy : 0<y) (hd : y≤rootDistance d q) :
    (∀ j : Fin 2, 0<planarDistance d j q) ∧
      0<boundaryModulus d q ∧ 0<y*boundaryModulus d q ∧
      0<y*distanceProduct d (extendPoint q y) := by
  have hp : ∀ j : Fin 2, 0<planarDistance d j q := by
    intro j
    fin_cases j
    · exact hy.trans_le (hd.trans (min_le_left _ _))
    · exact hy.trans_le (hd.trans (min_le_right _ _))
  have hb : 0<boundaryModulus d q := by
    rw [modulus_product]
    exact mul_pos (hp 0) (hp 1)
  refine ⟨hp,hb,mul_pos hy hb,?_⟩
  apply mul_pos hy
  apply mul_pos <;> apply Real.sqrt_pos.mpr <;>
    change 0<_^2+_^2+y^2 <;> positivity

private theorem factor_bounds (d : Data) (j : Fin 2) (q : BoundaryPoint) (y : ℝ)
    (hy : 0<y) (hd : y≤planarDistance d j q) :
    planarDistance d j q≤distance d j (extendPoint q y) ∧
      distance d j (extendPoint q y)≤Real.sqrt 2*planarDistance d j q := by
  have hpn := planar_nonneg d j q
  have hfn : 0≤distance d j (extendPoint q y) := Real.sqrt_nonneg _
  have hsq := full_sq d j q y
  have h2 : (Real.sqrt 2)^2=(2:ℝ) := Real.sq_sqrt (by norm_num)
  have h2n : 0≤Real.sqrt (2:ℝ) := Real.sqrt_nonneg _
  have hbound : y^2≤(planarDistance d j q)^2 := by nlinarith
  constructor
  · nlinarith [sq_nonneg y]
  · have hup : (distance d j (extendPoint q y))^2≤
        (Real.sqrt 2*planarDistance d j q)^2 := by
      rw [mul_pow,h2]
      linarith
    exact (sq_le_sq₀ hfn (mul_nonneg h2n hpn)).mp hup

theorem distance_product_ratio (d : Data) (q : BoundaryPoint) (y : ℝ)
    (hy : 0<y) (hd : y≤rootDistance d q) :
    1≤distanceProduct d (extendPoint q y)/boundaryModulus d q ∧
      distanceProduct d (extendPoint q y)/boundaryModulus d q≤2 := by
  obtain ⟨hp,hb,_,_⟩ := collar_nonvanishing d q y hy hd
  obtain ⟨h0,h0u⟩ := factor_bounds d 0 q y hy (hd.trans (min_le_left _ _))
  obtain ⟨h1,h1u⟩ := factor_bounds d 1 q y hy (hd.trans (min_le_right _ _))
  have hlo := mul_le_mul h0 h1 (hp 1).le (le_trans (hp 0).le h0)
  have hup := mul_le_mul h0u h1u (Real.sqrt_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (hp 0).le)
  have hs : (Real.sqrt 2*planarDistance d 0 q)*(Real.sqrt 2*planarDistance d 1 q)=
      2*(planarDistance d 0 q*planarDistance d 1 q) := by
    calc
      _ = (Real.sqrt 2)^2*(planarDistance d 0 q*planarDistance d 1 q) := by ring
      _ = _ := by rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  rw [hs,← modulus_product] at hup
  rw [← modulus_product] at hlo
  constructor
  · apply (le_div_iff₀ hb).mpr
    simpa [distanceProduct] using hlo
  · apply (div_le_iff₀ hb).mpr
    simpa [distanceProduct] using hup

theorem comparison_log_bound (d : Data) (q : BoundaryPoint) (y : ℝ)
    (hy : 0<y) (hd : y≤rootDistance d q) :
    |Real.log (y*distanceProduct d (extendPoint q y))-
      Real.log (y*boundaryModulus d q)|≤Real.log 2 := by
  obtain ⟨_,hb,hYB,hYD⟩ := collar_nonvanishing d q y hy hd
  obtain ⟨hlo,hup⟩ := distance_product_ratio d q y hy hd
  have hratio : 0<distanceProduct d (extendPoint q y)/boundaryModulus d q := by linarith
  have he : Real.log (y*distanceProduct d (extendPoint q y))-
      Real.log (y*boundaryModulus d q)=
      Real.log (distanceProduct d (extendPoint q y)/boundaryModulus d q) := by
    rw [← Real.log_div (ne_of_gt hYD) (ne_of_gt hYB)]
    congr 1
    field_simp
    ring
  rw [he,abs_of_nonneg (Real.log_nonneg hlo)]
  exact Real.log_le_log hratio hup

/-- Only the supplied pointwise S2 bound is needed for this local conclusion. -/
theorem coarse_bound (d : Data) (M : ℝ) (q : BoundaryPoint) (y : ℝ)
    (hy : 0<y) (hd : y≤rootDistance d q)
    (hS2 : |U d (extendPoint q y)-Real.log (y*distanceProduct d (extendPoint q y))|≤M) :
    |ordinaryRemainder d q y|≤M+Real.log 2 := by
  have he : ordinaryRemainder d q y=
      (U d (extendPoint q y)-Real.log (y*distanceProduct d (extendPoint q y)))+
      (Real.log (y*distanceProduct d (extendPoint q y))-Real.log (y*boundaryModulus d q)) := by
    unfold ordinaryRemainder
    ring
  rw [he]
  exact (abs_add _ _).trans (add_le_add hS2 (comparison_log_bound d q y hy hd))

theorem response_lower_bound (d : Data) (M : ℝ) (q : BoundaryPoint) (y : ℝ)
    (hy : 0<y) (hd : y≤rootDistance d q)
    (hS2 : |U d (extendPoint q y)-Real.log (y*distanceProduct d (extendPoint q y))|≤M) :
    0<2*Real.exp (-2*(M+Real.log 2)) ∧
      2*Real.exp (-2*(M+Real.log 2))≤KWScalarResponse.response (ordinaryRemainder d q y) := by
  have hM : 0≤M := (abs_nonneg _).trans hS2
  refine ⟨by positivity,?_⟩
  exact KWScalarResponse.lower_bound _ _
    (add_nonneg hM (Real.log_nonneg (by norm_num))) (coarse_bound d M q y hy hd hS2)

theorem coarse_bound_from_S2 (d : Data) (hS2 : S2 d) :
    ∃ M : ℝ, 0≤M ∧ ∀ q : BoundaryPoint, ∀ y : ℝ,
      0<y → y≤rootDistance d q → |ordinaryRemainder d q y|≤M+Real.log 2 := by
  obtain ⟨M,hM,hbound⟩ := hS2
  refine ⟨M,hM,?_⟩
  intro q y hy hd
  exact coarse_bound d M q y hy hd (hbound (extendPoint q y) hy)

private theorem reverse_triangle (d : Data) (j : Fin 2) (q0 q : BoundaryPoint) :
    planarDistance d j q0-planarDistance d j q≤
      Real.sqrt ((q 1-q0 1)^2+(q 2-q0 2)^2) := by
  let z0 : ℂ := ⟨q0 1-center d j,q0 2⟩
  let z : ℂ := ⟨q 1-center d j,q 2⟩
  have h := norm_sub_norm_le z0 z
  have he : ‖z0-z‖=Real.sqrt ((q 1-q0 1)^2+(q 2-q0 2)^2) := by
    rw [Complex.norm_def,Complex.normSq_apply]
    congr 1
    dsimp [z0,z]
    ring
  rw [he] at h
  simpa [planarDistance,z0,z,Complex.norm_def,Complex.normSq_apply,pow_two] using h

/-- A disk of radius one quarter of the center's root distance stays
uniformly away from both roots. The disk uses Euclidean squared distance. -/
theorem disk_root_distance (d : Data) (q0 q : BoundaryPoint)
    (hd0 : 0<rootDistance d q0)
    (hball : (q 1-q0 1)^2+(q 2-q0 2)^2<(rootDistance d q0/4)^2) :
    3*rootDistance d q0/4≤rootDistance d q := by
  have hs := Real.sq_sqrt (show 0≤(q 1-q0 1)^2+(q 2-q0 2)^2 by positivity)
  have hr : Real.sqrt ((q 1-q0 1)^2+(q 2-q0 2)^2)<rootDistance d q0/4 := by
    nlinarith [Real.sqrt_nonneg ((q 1-q0 1)^2+(q 2-q0 2)^2)]
  have h0 := reverse_triangle d 0 q0 q
  have h1 := reverse_triangle d 1 q0 q
  have hd0p : rootDistance d q0≤planarDistance d 0 q0 := min_le_left _ _
  have hd0m : rootDistance d q0≤planarDistance d 1 q0 := min_le_right _ _
  apply le_min <;> linarith

/-- The tapered domain's height bound y<=d0/8 lies inside the actual
coarse collar throughout the Euclidean disk, not just at its center. -/
theorem disk_height_le_rootDistance (d : Data) (q0 q : BoundaryPoint) (y : ℝ)
    (hd0 : 0<rootDistance d q0)
    (hball : (q 1-q0 1)^2+(q 2-q0 2)^2<(rootDistance d q0/4)^2)
    (hy : y≤rootDistance d q0/8) : y≤rootDistance d q := by
  have hd := disk_root_distance d q0 q hd0 hball
  linarith

end KWTargetOrdinaryBound
