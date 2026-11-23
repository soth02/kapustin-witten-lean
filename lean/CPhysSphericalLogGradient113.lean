import CPhysData
import CPhysSphericalFrameSplit113

set_option autoImplicit false
open scoped BigOperators
namespace CPhysSphericalLogGradient113

/-- For differentiable `f`, the literal coordinate partial is the Fréchet derivative on the
basis vector `Pi.single i 1` (chain rule along `Function.update z i`). -/
theorem coordDeriv_eq_fderiv (f : KWA3StaticSlices.SpatialPoint → ℝ) (hf : Differentiable ℝ f)
    (z : KWA3StaticSlices.SpatialPoint) (i : Fin 3) :
    KWA3StaticSlices.spatialCoordDeriv f z i = fderiv ℝ f z (Pi.single i 1) := by
  have h1 := (hf (Function.update z i (z i))).hasFDerivAt.comp_hasDerivAt (z i)
    (hasDerivAt_update z i (z i))
  rw [Function.update_eq_self] at h1
  exact h1.deriv

/-- `D ![a, b, c] = a w₀ + b w₁ + c w₂` with `w i = spatialCoordDeriv f z i`. -/
theorem fderiv_vec (f : KWA3StaticSlices.SpatialPoint → ℝ) (hf : Differentiable ℝ f)
    (z : KWA3StaticSlices.SpatialPoint) (a b c : ℝ) :
    fderiv ℝ f z ![a, b, c] =
      a * KWA3StaticSlices.spatialCoordDeriv f z 0 + b * KWA3StaticSlices.spatialCoordDeriv f z 1 +
        c * KWA3StaticSlices.spatialCoordDeriv f z 2 := by
  have ha : (![a, b, c] : Fin 3 → ℝ) = a • (Pi.single 0 1 : Fin 3 → ℝ) +
      b • (Pi.single 1 1 : Fin 3 → ℝ) + c • (Pi.single 2 1 : Fin 3 → ℝ) := by
    funext j; fin_cases j <;> simp
  rw [ha]
  simp only [map_add, map_smul, smul_eq_mul, coordDeriv_eq_fderiv f hf]

/-- The final scalar bookkeeping: `exp (3t) = (exp (t/2))^6`, `exp t = (exp (t/2))^2`. -/
theorem final_alg (t h fz S A B C : ℝ) (hh : h ≠ 0) (hp : 1 - h ^ 2 ≠ 0)
    (hS : S = A ^ 2 + (1 - h ^ 2) * B ^ 2 + C ^ 2 / (1 - h ^ 2)) :
    Real.exp (3 * t) * (S + (fz / (Real.exp t * h)) ^ 2) =
      (Real.exp (t / 2) * (1 / 2) * fz + Real.exp (t / 2) ^ 3 * A - Real.exp (t / 2) * fz / 2) ^ 2 +
        (1 - h ^ 2) * (Real.exp (t / 2) ^ 3 * B) ^ 2 +
        (Real.exp (t / 2) ^ 3 * C) ^ 2 / (1 - h ^ 2) +
        (Real.exp (t / 2) * fz / h) ^ 2 := by
  have he1 : Real.exp t = Real.exp (t / 2) ^ 2 := by
    rw [sq, ← Real.exp_add]; ring_nf
  have he3 : Real.exp (3 * t) = Real.exp (t / 2) ^ 6 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hE0 : Real.exp (t / 2) ≠ 0 := (Real.exp_pos _).ne'
  subst hS
  rw [he1, he3]
  generalize Real.exp (t / 2) = E at *
  field_simp
  ring

theorem spherical_log_gradient_identity
    (f : KWA3StaticSlices.SpatialPoint → ℝ) (hf : Differentiable ℝ f)
    (t h φ : ℝ) (hh0 : 0 < h) (hh1 : h < 1) :
    let Φ : ℝ → ℝ → ℝ → KWA3StaticSlices.SpatialPoint := fun t h φ =>
      Real.exp t • ![Real.sqrt (1 - h ^ 2) * Real.cos φ,
        Real.sqrt (1 - h ^ 2) * Real.sin φ, h]
    let F : ℝ → ℝ → ℝ → ℝ := fun t h φ => Real.exp (t / 2) * f (Φ t h φ)
    Real.exp (3 * t) *
        ((∑ axis : Fin 3,
            (KWA3StaticSlices.spatialCoordDeriv f (Φ t h φ) axis) ^ 2) +
          (f (Φ t h φ) / (Φ t h φ) 2) ^ 2) =
      (deriv (fun t' => F t' h φ) t - F t h φ / 2) ^ 2 +
        (1 - h ^ 2) * (deriv (fun h' => F t h' φ) h) ^ 2 +
        (deriv (fun φ' => F t h φ') φ) ^ 2 / (1 - h ^ 2) +
        (F t h φ / h) ^ 2 := by
  intro Φ F
  simp only [Φ, F]
  have h1h : 0 < 1 - h ^ 2 := by nlinarith
  have hs : 0 < Real.sqrt (1 - h ^ 2) := Real.sqrt_pos.mpr h1h
  have hs2 : Real.sqrt (1 - h ^ 2) ^ 2 = 1 - h ^ 2 := Real.sq_sqrt h1h.le
  -- the base point and the chart vectors
  set v : KWA3StaticSlices.SpatialPoint :=
    ![Real.sqrt (1 - h ^ 2) * Real.cos φ, Real.sqrt (1 - h ^ 2) * Real.sin φ, h] with hv
  set z : KWA3StaticSlices.SpatialPoint := Real.exp t • v with hz
  have he1 : Real.exp t = Real.exp (t / 2) ^ 2 := by
    rw [sq, ← Real.exp_add]; ring_nf
  have hE : HasDerivAt (fun t' : ℝ => Real.exp (t' / 2)) (Real.exp (t / 2) * (1 / 2)) t :=
    ((hasDerivAt_id t).div_const 2).exp
  -- t-section
  have hγt : HasDerivAt (fun t' : ℝ => Real.exp t' • v) (Real.exp t • v) t :=
    (Real.hasDerivAt_exp t).smul_const v
  have hdt : deriv (fun t' : ℝ => Real.exp (t' / 2) * f (Real.exp t' • v)) t =
      Real.exp (t / 2) * (1 / 2) * f z + Real.exp (t / 2) ^ 3 *
        (KWA3StaticSlices.spatialCoordDeriv f z 0 * (Real.sqrt (1 - h ^ 2) * Real.cos φ) +
          KWA3StaticSlices.spatialCoordDeriv f z 1 * (Real.sqrt (1 - h ^ 2) * Real.sin φ) +
          KWA3StaticSlices.spatialCoordDeriv f z 2 * h) := by
    convert (hE.mul ((hf z).hasFDerivAt.comp_hasDerivAt t hγt)).deriv using 1
    simp only [Function.comp_apply]
    rw [map_smul, ← hz, smul_eq_mul, hv, fderiv_vec f hf, he1]
    ring
  -- h-section
  have hsq : HasDerivAt (fun x : ℝ => Real.sqrt (1 - x ^ 2))
      (-(2 * h) / (2 * Real.sqrt (1 - h ^ 2))) h := by
    have h0 : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * h)) h := by
      simpa using ((hasDerivAt_pow 2 h).const_sub 1)
    exact h0.sqrt (ne_of_gt h1h)
  have hvh : HasDerivAt (fun x : ℝ => (![Real.sqrt (1 - x ^ 2) * Real.cos φ,
        Real.sqrt (1 - x ^ 2) * Real.sin φ, x] : KWA3StaticSlices.SpatialPoint))
      ![(-(2 * h) / (2 * Real.sqrt (1 - h ^ 2))) * Real.cos φ,
        (-(2 * h) / (2 * Real.sqrt (1 - h ^ 2))) * Real.sin φ, 1] h := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa using hsq.mul_const (Real.cos φ)
    · simpa using hsq.mul_const (Real.sin φ)
    · simpa using hasDerivAt_id h
  have hdh : deriv (fun x : ℝ => Real.exp (t / 2) * f (Real.exp t • (![Real.sqrt (1 - x ^ 2) *
        Real.cos φ, Real.sqrt (1 - x ^ 2) * Real.sin φ, x] : KWA3StaticSlices.SpatialPoint))) h =
      Real.exp (t / 2) ^ 3 *
        (KWA3StaticSlices.spatialCoordDeriv f z 0 * (-h * Real.cos φ / Real.sqrt (1 - h ^ 2)) +
          KWA3StaticSlices.spatialCoordDeriv f z 1 * (-h * Real.sin φ / Real.sqrt (1 - h ^ 2)) +
          KWA3StaticSlices.spatialCoordDeriv f z 2) := by
    convert (((hf z).hasFDerivAt.comp_hasDerivAt h (hvh.const_smul (Real.exp t))).const_mul
      (Real.exp (t / 2))).deriv using 1
    rw [map_smul, smul_eq_mul, fderiv_vec f hf, he1]
    first
    | ring
    | (field_simp
       linear_combination (-(Real.exp (t / 2)) ^ 3 * 4 * h * Real.sqrt (1 - h ^ 2) *
          (KWA3StaticSlices.spatialCoordDeriv f z 0 * Real.cos φ +
            KWA3StaticSlices.spatialCoordDeriv f z 1 * Real.sin φ)) * hs2)
  -- φ-section
  have hvφ : HasDerivAt (fun x : ℝ => (![Real.sqrt (1 - h ^ 2) * Real.cos x,
        Real.sqrt (1 - h ^ 2) * Real.sin x, h] : KWA3StaticSlices.SpatialPoint))
      ![Real.sqrt (1 - h ^ 2) * -Real.sin φ, Real.sqrt (1 - h ^ 2) * Real.cos φ, 0] φ := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa using (Real.hasDerivAt_cos φ).const_mul (Real.sqrt (1 - h ^ 2))
    · simpa using (Real.hasDerivAt_sin φ).const_mul (Real.sqrt (1 - h ^ 2))
    · simpa using hasDerivAt_const φ h
  have hdφ : deriv (fun x : ℝ => Real.exp (t / 2) * f (Real.exp t • (![Real.sqrt (1 - h ^ 2) *
        Real.cos x, Real.sqrt (1 - h ^ 2) * Real.sin x, h] : KWA3StaticSlices.SpatialPoint))) φ =
      Real.exp (t / 2) ^ 3 *
        (KWA3StaticSlices.spatialCoordDeriv f z 0 * (-Real.sqrt (1 - h ^ 2) * Real.sin φ) +
          KWA3StaticSlices.spatialCoordDeriv f z 1 * (Real.sqrt (1 - h ^ 2) * Real.cos φ)) := by
    convert (((hf z).hasFDerivAt.comp_hasDerivAt φ (hvφ.const_smul (Real.exp t))).const_mul
      (Real.exp (t / 2))).deriv using 1
    rw [map_smul, smul_eq_mul, fderiv_vec f hf, he1]
    ring
  rw [hdt, hdh, hdφ]
  have hz2 : z 2 = Real.exp t * h := by simp [hz, hv]
  rw [hz2, Fin.sum_univ_three]
  have hP := CPhysSphericalFrameSplit113.spherical_frame_orthogonal_split
    (fun i => KWA3StaticSlices.spatialCoordDeriv f z i) h (Real.cos φ) (Real.sin φ)
    (Real.sqrt (1 - h ^ 2)) hs hs2 (Real.cos_sq_add_sin_sq φ)
  simp only [Fin.sum_univ_three] at hP
  exact final_alg t h (f z) _ _ _ _ hh0.ne' h1h.ne' hP

end CPhysSphericalLogGradient113
