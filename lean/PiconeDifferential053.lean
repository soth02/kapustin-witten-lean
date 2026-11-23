/-
Packet 053, lane A -- the pointwise Picone / derivative-weight identity from an
ACTUAL `HasDerivAt`, not an assumed jet.

Everything here is stated over the frozen interface `PiconeCoefficients053`:
the coefficient functions, the two algebraic side conditions
(`p_mul_alpha053`, `riccati053`) and the domain positivity facts are imported,
never re-proved.  This lane adds

  * `beta_hasDerivAt053`      -- the real derivative of `t ↦ (1-t^2)/t - k*t`;
  * `boundary_hasDerivAt053`  -- product/chain rule for `t ↦ beta * (z t)^2`,
                                 with the factor two kept explicit;
  * `picone_pointwise053`     -- `p*(z')^2 = p*(z'-alpha*z)^2 + lambda*z^2 + (beta*z^2)'`;
  * the packaged version returning the derivative fact and the identity together;
  * the three literal coefficient instantiations `k = 0, 1, 2`;
  * a non-vacuity witness with a nonzero boundary term.
-/
import PiconeCoefficients053
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

set_option autoImplicit false

namespace KWPicone053

/-! ### 1.  The boundary weight really is differentiable, with the claimed derivative. -/

/-- `beta053 k` has derivative `betaDeriv053 k h = -(1/h^2) - 1 - k` at every `0 < h < 1`.
    Proved from `hasDerivAt_inv` after rewriting `(1-t^2)/t` as `(1-t^2) * t⁻¹`;
    no derivative is assumed. -/
theorem beta_hasDerivAt053 {k h : ℝ} (h0 : 0 < h) (h1 : h < 1) :
    HasDerivAt (beta053 k) (betaDeriv053 k h) h := by
  have hh : h ≠ 0 := h_ne_zero053 h0
  have hfun : beta053 k = fun t : ℝ => (1 - t ^ 2) * t⁻¹ - k * t := by
    funext t
    simp only [beta053, div_eq_mul_inv]
  have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * h) h := by
    simpa using hasDerivAt_pow 2 h
  have hnum : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * h)) h := hsq.const_sub 1
  have hinv : HasDerivAt (fun t : ℝ => t⁻¹) (-(h ^ 2)⁻¹) h := hasDerivAt_inv hh
  have hid : HasDerivAt (fun t : ℝ => t) 1 h := hasDerivAt_id' h
  have hlin : HasDerivAt (fun t : ℝ => k * t) k h := by
    simpa using hid.const_mul k
  have hmain : HasDerivAt (fun t : ℝ => (1 - t ^ 2) * t⁻¹ - k * t)
      (-(2 * h) * h⁻¹ + (1 - h ^ 2) * -(h ^ 2)⁻¹ - k) h := (hnum.mul hinv).sub hlin
  have hval : betaDeriv053 k h = -(2 * h) * h⁻¹ + (1 - h ^ 2) * -(h ^ 2)⁻¹ - k := by
    simp only [betaDeriv053]
    field_simp
    ring
  rw [hfun, hval]
  exact hmain

/-! ### 2.  Product rule for the boundary term, factor two explicit. -/

/-- The ordinary product/chain rule derivative of `t ↦ beta053 k t * (z t)^2`, namely
    `betaDeriv * z^2 + beta * (2 * z * z')`.  `hz` is a genuine `HasDerivAt` for `z`,
    so `zd` is the derivative of `z`, not an independent jet. -/
theorem boundary_hasDerivAt053 {k h : ℝ} {z zd : ℝ → ℝ} (h0 : 0 < h) (h1 : h < 1)
    (hz : HasDerivAt z (zd h) h) :
    HasDerivAt (boundary053 k z) (boundaryDeriv053 k z zd h) h := by
  have hb : HasDerivAt (beta053 k) (betaDeriv053 k h) h := beta_hasDerivAt053 h0 h1
  have hz2 : HasDerivAt (fun t : ℝ => z t ^ 2) (2 * z h * zd h) h := by
    have := hz.pow 2
    convert this using 1
    push_cast
    ring
  have hfun : boundary053 k z = fun t : ℝ => beta053 k t * z t ^ 2 := by
    funext t
    simp only [boundary053]
  have hmain : HasDerivAt (fun t : ℝ => beta053 k t * z t ^ 2)
      (betaDeriv053 k h * z h ^ 2 + beta053 k h * (2 * z h * zd h)) h := hb.mul hz2
  rw [hfun]
  simpa only [boundaryDeriv053] using hmain

/-! ### 3.  The pointwise identity. -/

/-- **The pointwise Picone / derivative-weight identity.**

`p * (z')^2 = p * (z' - alpha*z)^2 + lambda * z^2 + (beta * z^2)'` on `0 < h < 1`.

The proof is pure algebra over the frozen `p_mul_alpha053` and `riccati053`: the
cross terms `-2*p*alpha*z*z'` and `+2*beta*z*z'` cancel because `p*alpha = beta`,
and the `z^2` coefficient is `p*alpha^2 + lambda + beta' = 0`.  `hz` is not used
by the algebra but is kept in the statement so that the identity is about the
actual derivative of `z`. -/
theorem picone_pointwise053 {k h : ℝ} {z zd : ℝ → ℝ} (h0 : 0 < h) (h1 : h < 1)
    (hz : HasDerivAt z (zd h) h) :
    energy053 z zd h = residual053 k z zd h + boundaryDeriv053 k z zd h := by
  have hpa : p053 h * alpha053 k h = beta053 k h := p_mul_alpha053 h0 h1
  have hric : p053 h * alpha053 k h ^ 2 + lambda053 k h + betaDeriv053 k h = 0 :=
    riccati053 h0 h1
  simp only [energy053, residual053, boundaryDeriv053]
  linear_combination (2 * z h * zd h) * hpa + (-(z h ^ 2)) * hric

/-- Packaged form: the boundary derivative fact and the pointwise identity together.
    This is what the integral capstone consumes (FTC needs the `HasDerivAt`, the
    integrand rearrangement needs the identity). -/
theorem picone_pointwise_hasDerivAt053 {k h : ℝ} {z zd : ℝ → ℝ} (h0 : 0 < h) (h1 : h < 1)
    (hz : HasDerivAt z (zd h) h) :
    HasDerivAt (boundary053 k z) (boundaryDeriv053 k z zd h) h
      ∧ energy053 z zd h = residual053 k z zd h + boundaryDeriv053 k z zd h :=
  ⟨boundary_hasDerivAt053 h0 h1 hz, picone_pointwise053 h0 h1 hz⟩

/-! ### 4.  The three actual coefficient values, stated with real literals. -/

theorem picone_pointwise053_zero {h : ℝ} {z zd : ℝ → ℝ} (h0 : 0 < h) (h1 : h < 1)
    (hz : HasDerivAt z (zd h) h) :
    energy053 z zd h = residual053 (0 : ℝ) z zd h + boundaryDeriv053 (0 : ℝ) z zd h :=
  picone_pointwise053 h0 h1 hz

theorem picone_pointwise053_one {h : ℝ} {z zd : ℝ → ℝ} (h0 : 0 < h) (h1 : h < 1)
    (hz : HasDerivAt z (zd h) h) :
    energy053 z zd h = residual053 (1 : ℝ) z zd h + boundaryDeriv053 (1 : ℝ) z zd h :=
  picone_pointwise053 h0 h1 hz

theorem picone_pointwise053_two {h : ℝ} {z zd : ℝ → ℝ} (h0 : 0 < h) (h1 : h < 1)
    (hz : HasDerivAt z (zd h) h) :
    energy053 z zd h = residual053 (2 : ℝ) z zd h + boundaryDeriv053 (2 : ℝ) z zd h :=
  picone_pointwise053 h0 h1 hz

/-- Packaged versions at the three literal coefficient values. -/
theorem picone_pointwise_hasDerivAt053_zero {h : ℝ} {z zd : ℝ → ℝ} (h0 : 0 < h) (h1 : h < 1)
    (hz : HasDerivAt z (zd h) h) :
    HasDerivAt (boundary053 (0 : ℝ) z) (boundaryDeriv053 (0 : ℝ) z zd h) h
      ∧ energy053 z zd h = residual053 (0 : ℝ) z zd h + boundaryDeriv053 (0 : ℝ) z zd h :=
  picone_pointwise_hasDerivAt053 h0 h1 hz

theorem picone_pointwise_hasDerivAt053_one {h : ℝ} {z zd : ℝ → ℝ} (h0 : 0 < h) (h1 : h < 1)
    (hz : HasDerivAt z (zd h) h) :
    HasDerivAt (boundary053 (1 : ℝ) z) (boundaryDeriv053 (1 : ℝ) z zd h) h
      ∧ energy053 z zd h = residual053 (1 : ℝ) z zd h + boundaryDeriv053 (1 : ℝ) z zd h :=
  picone_pointwise_hasDerivAt053 h0 h1 hz

theorem picone_pointwise_hasDerivAt053_two {h : ℝ} {z zd : ℝ → ℝ} (h0 : 0 < h) (h1 : h < 1)
    (hz : HasDerivAt z (zd h) h) :
    HasDerivAt (boundary053 (2 : ℝ) z) (boundaryDeriv053 (2 : ℝ) z zd h) h
      ∧ energy053 z zd h = residual053 (2 : ℝ) z zd h + boundaryDeriv053 (2 : ℝ) z zd h :=
  picone_pointwise_hasDerivAt053 h0 h1 hz

/-- `Fin 3`-indexed form covering exactly the three actual coefficient values. -/
theorem picone_pointwise053_fin {h : ℝ} {z zd : ℝ → ℝ} (k : Fin 3) (h0 : 0 < h) (h1 : h < 1)
    (hz : HasDerivAt z (zd h) h) :
    energy053 z zd h = residual053 ((k : ℕ) : ℝ) z zd h + boundaryDeriv053 ((k : ℕ) : ℝ) z zd h :=
  picone_pointwise053 h0 h1 hz

/-! ### 5.  Non-vacuity: a concrete profile with a NONZERO boundary term.

`z t = t^2`, `z' t = 2*t`, `k = 1`, `h = 1/2`.  There
`beta = 1`, `beta' = -6`, `z = 1/4`, `z' = 1`, so
`boundary = 1/16`, `boundaryDeriv = 1/8`, `energy = 3/4`, `residual = 5/8`:
the identity `3/4 = 5/8 + 1/8` holds with every displayed piece nonzero. -/

/-- The hypothesis `HasDerivAt z (zd h) h` is satisfiable at the witness. -/
theorem nonzero_witness053_hasDerivAt :
    HasDerivAt (fun t : ℝ => t ^ 2) ((fun t : ℝ => 2 * t) (1 / 2 : ℝ)) (1 / 2 : ℝ) := by
  have := hasDerivAt_pow 2 (1 / 2 : ℝ)
  convert this using 1
  norm_num

/-- The identity itself, instantiated at the witness (nothing is vacuous). -/
theorem nonzero_witness053_identity :
    energy053 (fun t : ℝ => t ^ 2) (fun t : ℝ => 2 * t) (1 / 2 : ℝ)
      = residual053 (1 : ℝ) (fun t : ℝ => t ^ 2) (fun t : ℝ => 2 * t) (1 / 2 : ℝ)
        + boundaryDeriv053 (1 : ℝ) (fun t : ℝ => t ^ 2) (fun t : ℝ => 2 * t) (1 / 2 : ℝ) :=
  picone_pointwise053_one (by norm_num) (by norm_num) nonzero_witness053_hasDerivAt

theorem nonzero_witness053_boundaryDeriv :
    boundaryDeriv053 (1 : ℝ) (fun t : ℝ => t ^ 2) (fun t : ℝ => 2 * t) (1 / 2 : ℝ) ≠ 0 := by
  norm_num [boundaryDeriv053, betaDeriv053, beta053]

theorem nonzero_witness053_boundary :
    boundary053 (1 : ℝ) (fun t : ℝ => t ^ 2) (1 / 2 : ℝ) ≠ 0 := by
  norm_num [boundary053, beta053]

theorem nonzero_witness053_energy :
    energy053 (fun t : ℝ => t ^ 2) (fun t : ℝ => 2 * t) (1 / 2 : ℝ) ≠ 0 := by
  norm_num [energy053, p053]

theorem nonzero_witness053_residual :
    residual053 (1 : ℝ) (fun t : ℝ => t ^ 2) (fun t : ℝ => 2 * t) (1 / 2 : ℝ) ≠ 0 := by
  norm_num [residual053, p053, alpha053, lambda053]

/-- The witness also satisfies the packaged conclusion. -/
theorem nonzero_witness053_packaged :
    HasDerivAt (boundary053 (1 : ℝ) (fun t : ℝ => t ^ 2))
        (boundaryDeriv053 (1 : ℝ) (fun t : ℝ => t ^ 2) (fun t : ℝ => 2 * t) (1 / 2 : ℝ))
        (1 / 2 : ℝ)
      ∧ energy053 (fun t : ℝ => t ^ 2) (fun t : ℝ => 2 * t) (1 / 2 : ℝ)
          = residual053 (1 : ℝ) (fun t : ℝ => t ^ 2) (fun t : ℝ => 2 * t) (1 / 2 : ℝ)
            + boundaryDeriv053 (1 : ℝ) (fun t : ℝ => t ^ 2) (fun t : ℝ => 2 * t) (1 / 2 : ℝ) :=
  picone_pointwise_hasDerivAt053_one (by norm_num) (by norm_num) nonzero_witness053_hasDerivAt

end KWPicone053
