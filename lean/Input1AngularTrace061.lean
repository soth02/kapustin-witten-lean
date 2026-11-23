import RadialDefinitions718
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
Input1 T6c-TRACE061 (card INPUT1-P-ANGULAR-TRACE-AT-SPHERE-POINTS-THE-LITER-Lean).

At a unit vector p.val, the literal radial-frame angular operator `angularAtRadius`
(RadialDefinitions718) of the radially constant field x ↦ G (‖x‖⁻¹ • x), where
G := ambientExtension (UinvCore xi) is the fixed 717 smooth ambient extension, equals the
literal `Omega xi p` (AngularOperator718).

The tangential derivative is compared directly at the unit vector: the radially constant
field composed with the straight line p + s•t is G composed with 717's `sphereCurve`, whose
velocity at 0 is t when ⟪p,t⟫ = 0 (`sphereCurve_deriv`). No smooth extension through the
origin is used and `nablaS_with_any_extension` is NOT applied to the radial field (it is not
smooth at 0).
-/

set_option autoImplicit false
open KWKerRealSourceBindCore717 KWKerRealRadialBind718
open scoped InnerProductSpace RealInnerProductSpace ContDiff

namespace Input1AngularTrace061

/-- Step 1: points of the unit sphere have norm one. -/
theorem unit_norm (p : Sphere) : ‖p.val‖ = 1 := mem_sphere_zero_iff_norm.mp p.property

/-- Step 1: normalization fixes unit vectors. -/
theorem normalize_unit (p : Sphere) : ‖p.val‖⁻¹ • p.val = p.val := by
  rw [unit_norm p, inv_one, one_smul]

/-- Step 2: the literal radial tangent vector at a unit vector is the 717 tangent projection
(this is ISpecIntertwine721.projected_direction at R = 1, reproduced inline). -/
theorem radialTangent_unit (p : Sphere) (i : Fin 3) :
    radialTangent p.val i = tangentProjection p (sigma i) := by
  have hi : ⟪p.val, sigma i⟫_ℝ = p.val i := by
    simp [sigma, EuclideanSpace.inner_single_right]
  rw [radialTangent, tangentProjection, hi, unit_norm p]
  simp

/-- Step 3a: normalization is differentiable at a unit vector. -/
theorem normalize_differentiableAt (p : Sphere) :
    DifferentiableAt ℝ (fun x : Space => ‖x‖⁻¹ • x) p.val := by
  have hn : ‖p.val‖ ≠ 0 := by rw [unit_norm p]; exact one_ne_zero
  have hp0 : p.val ≠ 0 := norm_ne_zero_iff.mp hn
  exact ((differentiableAt_id.norm ℝ hp0).inv hn).smul differentiableAt_id

/-- Step 3b: the tangential derivative of a radially constant composite at a unit vector,
in a direction orthogonal to that vector, is the derivative of the ambient map. -/
theorem tangential_derivative (G : Space → V) (hG : Differentiable ℝ G) (p : Sphere)
    (t : Space) (ht : ⟪p.val, t⟫_ℝ = 0) :
    fderiv ℝ (fun x : Space => G (‖x‖⁻¹ • x)) p.val t = fderiv ℝ G p.val t := by
  have hh : DifferentiableAt ℝ (fun x : Space => G (‖x‖⁻¹ • x)) p.val :=
    (hG _).comp p.val (normalize_differentiableAt p)
  have h1 : HasDerivAt (fun s : ℝ => G (‖p.val + s • t‖⁻¹ • (p.val + s • t)))
      (fderiv ℝ (fun x : Space => G (‖x‖⁻¹ • x)) p.val t) 0 :=
    hh.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (line_deriv p.val t) (by simp)
  have h2 : HasDerivAt (fun s : ℝ => G (‖p.val + s • t‖⁻¹ • (p.val + s • t)))
      (fderiv ℝ G p.val t) 0 :=
    (hG _).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (sphereCurve_deriv p t ht)
      (sphereCurve_zero p t).symm
  exact h1.unique h2

/-- Step 4: the source connection does not see the normal component removed by the
tangent projection; the projected row is the literal Cartesian model row. -/
theorem connection_projected (p : Sphere) (i : Fin 3) :
    connection p (tangentProjection p (sigma i)) = modelConnection p.val i := by
  rw [connection_source_restrict]
  simp only [connection, tangentProjection, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  congr 1
  ring

/-- Steps 3-4: the literal radial tangential covariant derivative of the radially constant
field at a unit vector is the literal 717 `nablaS` of `UinvCore xi`. -/
theorem nabla_trace (xi : Core) (p : Sphere) (i : Fin 3) :
    nablaRadialTangent (fun x : Space => ambientExtension (UinvCore xi) (‖x‖⁻¹ • x)) p.val i =
      nablaS (UinvCore xi) p i := by
  have hd := tangential_derivative (ambientExtension (UinvCore xi))
    ((ambientExtension_smooth _).differentiable (by simp)) p
    (tangentProjection p (sigma i)) (tangentProjection_orthogonal p _)
  change fderiv ℝ (fun x : Space => ambientExtension (UinvCore xi) (‖x‖⁻¹ • x)) p.val
      (radialTangent p.val i) +
    diagonalAd (modelConnection p.val i) (ambientExtension (UinvCore xi) (‖p.val‖⁻¹ • p.val)) =
    fderiv ℝ (ambientExtension (UinvCore xi)) p.val (tangentProjection p (sigma i)) +
    diagonalAd (connection p (tangentProjection p (sigma i))) ((UinvCore xi).val p)
  rw [radialTangent_unit, hd, connection_projected, normalize_unit, ambientExtension_restrict]

/-- Step 5: the literal Cartesian Higgs action at a sphere point is 718's `higgsAction`
(valid at every sphere point, the equator included). -/
theorem higgs_trace (eta : Core) (p : Sphere) (i : Fin 3) :
    diagonalAd (modelHiggs p.val i) (eta.val p) = higgsAction eta p i := by
  rw [modelHiggs_scaled p i, ← diagonalAd_balance]
  rfl

/-- T6c-TRACE061, exact frozen statement. -/
theorem angularAtRadius_sphere_trace (xi : Core) (p : Sphere) :
    angularAtRadius (fun x : Space => ambientExtension (UinvCore xi) (‖x‖⁻¹ • x)) p.val =
      Omega xi p := by
  simp only [angularAtRadius, Omega, angularOriginal]
  rw [normalize_unit, ambientExtension_restrict, unit_norm p, one_smul,
    nabla_trace, nabla_trace, nabla_trace, higgs_trace, higgs_trace, higgs_trace]

end Input1AngularTrace061
