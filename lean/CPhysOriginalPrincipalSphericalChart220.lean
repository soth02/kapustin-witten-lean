import CPhysSourceValueSmooth114
import CPhysHeightChartUnchanged567
set_option autoImplicit false
open scoped Matrix
open KWCPhys363
namespace CPhysOriginalPrincipalSphericalChart220

/-- A Cartesian coordinate derivative of a differentiable function is its Fréchet
derivative on the corresponding standard basis vector. -/
private theorem coordDeriv_eq_fderiv (f : Cartesian → ℝ) (hf : Differentiable ℝ f)
    (z : Cartesian) (axis : Fin 3) :
    KWA3StaticSlices.spatialCoordDeriv f z axis =
      fderiv ℝ f z (Pi.single axis (1 : ℝ)) := by
  unfold KWA3StaticSlices.spatialCoordDeriv
  have hc := hasDerivAt_update z axis (z axis)
  have hcomp := (hf (Function.update z axis (z axis))).hasFDerivAt.comp_hasDerivAt (z axis) hc
  rw [Function.update_eq_self] at hcomp
  exact hcomp.deriv

/-- Expansion of a linear functional on `Fin 3 → ℝ` in the standard basis. -/
private theorem clm_expand (L : Cartesian →L[ℝ] ℝ) (w : Cartesian) :
    L w = w 0 * L (Pi.single 0 (1 : ℝ)) + w 1 * L (Pi.single 1 (1 : ℝ)) +
      w 2 * L (Pi.single 2 (1 : ℝ)) := by
  have hw : w = w 0 • (Pi.single 0 (1 : ℝ) : Cartesian) +
      w 1 • (Pi.single 1 (1 : ℝ) : Cartesian) + w 2 • (Pi.single 2 (1 : ℝ) : Cartesian) := by
    ext i; fin_cases i <;> simp
  conv_lhs => rw [hw]
  simp only [map_add, map_smul, smul_eq_mul]

/-- Chain rule along a curve through `z`, read in the standard basis. -/
private theorem curve_deriv (f : Cartesian → ℝ) (hf : Differentiable ℝ f)
    (γ : ℝ → Cartesian) (γ' : Cartesian) (u0 : ℝ) (hγ : HasDerivAt γ γ' u0) :
    deriv (fun u => f (γ u)) u0 =
      γ' 0 * fderiv ℝ f (γ u0) (Pi.single 0 (1 : ℝ)) +
      γ' 1 * fderiv ℝ f (γ u0) (Pi.single 1 (1 : ℝ)) +
      γ' 2 * fderiv ℝ f (γ u0) (Pi.single 2 (1 : ℝ)) := by
  have hcomp := (hf (γ u0)).hasFDerivAt.comp_hasDerivAt u0 hγ
  rw [show (fun u => f (γ u)) = f ∘ γ from rfl, hcomp.deriv]
  exact clm_expand _ _

private theorem mvReal_eq (B : Mat24) (w : R24) : mvReal B w = B *ᵥ w := by
  ext i; simp [mvReal, Matrix.mulVec, dotProduct]

/-- The finite-dimensional algebra of the chart: coefficients only, actual vectors
`D0 D1 D2` arbitrary. -/
private theorem chart_algebra (e h sh c n : ℝ) (hs : sh ^ 2 = 1 - h ^ 2) (hs0 : sh ≠ 0)
    (hcs : n ^ 2 + c ^ 2 = 1) (D0 D1 D2 : R24) :
    e • (D2 + mvReal X D0 + mvReal Y D1) =
      mvReal (h • (1 : Mat24) + sh • (c • X + n • Y))
          (e • ((sh * c) • D0 + (sh * n) • D1 + h • D2)) +
        mvReal ((1 - h ^ 2) • (1 : Mat24) - (h * sh) • (c • X + n • Y))
          (e • ((-(h * sh⁻¹) * c) • D0 + (-(h * sh⁻¹) * n) • D1 + D2)) +
        mvReal (sh⁻¹ • ((-n) • X + c • Y))
          (e • ((-(sh * n)) • D0 + (sh * c) • D1)) := by
  have hsi : sh * sh⁻¹ = 1 := mul_inv_cancel₀ hs0
  simp only [mvReal_eq, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec_assoc,
    Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.one_mulVec]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination
    (e * h * sh * (c * D0 i + n * D1 i) -
        e * h ^ 2 * (c ^ 2 * (X *ᵥ D0) i + c * n * (X *ᵥ D1) i + c * n * (Y *ᵥ D0) i +
          n ^ 2 * (Y *ᵥ D1) i) -
        e * (n ^ 2 * (X *ᵥ D0) i - n * c * (X *ᵥ D1) i - c * n * (Y *ᵥ D0) i +
          c ^ 2 * (Y *ᵥ D1) i)) * hsi -
      (e * h * sh⁻¹ * (c * D0 i + n * D1 i) +
        e * (c ^ 2 * (X *ᵥ D0) i + c * n * (X *ᵥ D1) i + c * n * (Y *ᵥ D0) i +
          n ^ 2 * (Y *ᵥ D1) i)) * hs -
      e * ((X *ᵥ D0) i + (Y *ᵥ D1) i) * hcs

theorem original_principal_spherical_chart
    (v : KWA3StaticSlices.SliceCorrection)
    (hv : KWA3SliceCore.SliceCore v)
    (t h phi : ℝ) (hh0 : 0 < h) (hh1 : h < 1) :
    let z : Cartesian := Real.exp t •
      (![s h * Real.cos phi, s h * Real.sin phi, h] : Cartesian);
    let d : Fin 3 → R24 := fun axis k =>
      KWA3StaticSlices.spatialCoordDeriv
        (fun u => sourceValue v u k) z axis;
    let ft : R24 := fun k => deriv
      (fun u => sourceValue v (Real.exp u •
        (![s h * Real.cos phi, s h * Real.sin phi, h] : Cartesian)) k) t;
    let fh : R24 := fun k => deriv
      (fun u => sourceValue v (Real.exp t •
        (![s u * Real.cos phi, s u * Real.sin phi, u] : Cartesian)) k) h;
    let fa : R24 := fun k => deriv
      (fun u => sourceValue v (Real.exp t •
        (![s h * Real.cos u, s h * Real.sin u, h] : Cartesian)) k) phi;
    let B : Mat24 := Real.cos phi • X + Real.sin phi • Y;
    let E : Mat24 := (-Real.sin phi) • X + Real.cos phi • Y;
    Real.exp t • (d 2 + mvReal X (d 0) + mvReal Y (d 1)) =
      mvReal (h • (1 : Mat24) + s h • B) ft +
        mvReal (p h • (1 : Mat24) - (h * s h) • B) fh +
        mvReal ((s h)⁻¹ • E) fa := by
  intro z d ft fh fa B E
  have hf := CPhysSourceValueSmooth114.sourceValue_differentiable v hv
  have hp0 : 0 < p h := by unfold p; nlinarith
  have hs0 : 0 < s h := Real.sqrt_pos.2 hp0
  have hs2 : s h ^ 2 = 1 - h ^ 2 := by
    unfold s; rw [Real.sq_sqrt hp0.le]; rfl
  let D : Fin 3 → R24 := fun axis k =>
    fderiv ℝ (fun q : Cartesian => sourceValue v q k) z (Pi.single axis (1 : ℝ))
  have hd : d = D := by
    funext axis k
    exact coordDeriv_eq_fderiv _ (hf k) z axis
  -- radial direction
  have hft : ft = Real.exp t •
      ((s h * Real.cos phi) • D 0 + (s h * Real.sin phi) • D 1 + h • D 2) := by
    funext k
    have hγ : HasDerivAt (fun u : ℝ => Real.exp u •
        (![s h * Real.cos phi, s h * Real.sin phi, h] : Cartesian))
        (Real.exp t • (![s h * Real.cos phi, s h * Real.sin phi, h] : Cartesian)) t :=
      (Real.hasDerivAt_exp t).smul_const _
    have := curve_deriv _ (hf k) _ _ t hγ
    show deriv _ t = _
    rw [this]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, D, z]
    simp
    ring
  -- azimuth direction
  have hfa : fa = Real.exp t • ((-(s h * Real.sin phi)) • D 0 + (s h * Real.cos phi) • D 1) := by
    funext k
    have hγ0 : HasDerivAt (fun u : ℝ =>
        (![s h * Real.cos u, s h * Real.sin u, h] : Cartesian))
        (![s h * -Real.sin phi, s h * Real.cos phi, 0] : Cartesian) phi := by
      rw [hasDerivAt_pi]
      intro i
      fin_cases i
      · simpa using (Real.hasDerivAt_cos phi).const_mul (s h)
      · simpa using (Real.hasDerivAt_sin phi).const_mul (s h)
      · simpa using hasDerivAt_const phi h
    have hγ := hγ0.const_smul (Real.exp t)
    have := curve_deriv _ (hf k) _ _ phi hγ
    show deriv _ phi = _
    rw [this]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, D, z]
    simp
    ring
  -- height direction, from the accepted HCJ567 chart derivative
  have hfh : fh = Real.exp t • ((-(h * (s h)⁻¹) * Real.cos phi) • D 0 +
      (-(h * (s h)⁻¹) * Real.sin phi) • D 1 + D 2) := by
    funext k
    have hH := CPhysHeightChartUnchanged567.unchanged_height_chart v hv t
      ⟨h, hh0, hh1.le⟩ hh1 phi k
    simp only at hH
    have hH' := hH.const_mul (Real.exp (t / 2))⁻¹
    simp only [← mul_assoc, inv_mul_cancel₀ (Real.exp_pos (t / 2)).ne', one_mul] at hH'
    show deriv _ h = _
    have hfun : (fun u => sourceValue v (Real.exp t •
        (![s u * Real.cos phi, s u * Real.sin phi, u] : Cartesian)) k) =
        fun u => sourceValue v (Real.exp t •
        (![Real.sqrt (1 - u ^ 2) * Real.cos phi, Real.sqrt (1 - u ^ 2) * Real.sin phi, u] :
          Cartesian)) k := rfl
    rw [hfun, hH'.deriv, clm_expand]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, D, z]
    simp only [s, p] at *
    simp
    ring
  rw [hd, hft, hfh, hfa]
  exact chart_algebra (Real.exp t) h (s h) (Real.cos phi) (Real.sin phi) hs2 hs0.ne'
    (Real.sin_sq_add_cos_sq phi) (D 0) (D 1) (D 2)

end CPhysOriginalPrincipalSphericalChart220
