import Margin378

/-!
# Job 398: 295's `φ_D` in Lean on a `diskD1` disk, and `ThetaBranch d D r θ_D`

295 (STATEMENT.md:19, RESULT.md:24): `φ_D(w) = Arg P(c) + Arg(1+(w−c)/(c−a)) + Arg(1+(w−c)/(c+a))`,
`θ_D(z) := χ_D(z0,z1)·φ_D(z0 + i z1)` with `χ_D = 1` on `B(c, ρ + m/4)`.
Here `thetaD d c z := φ_D(z0 + i z1)` (the cutoff is omitted; it equals 295's `θ_D` on the open set
`B(c, ρ+m/4) ⊇ D` that contains every strip base point, which is all `ThetaBranch`/`GBound` read).
`q r c z = factor r z / factor r c` equals 295's `1 + (w−c)/(c−r)` (`q_eq_295`).
`ThetaBranch` holds at every point once `c` is not a root (it only uses `‖u‖ e^{i arg u} = u`).
No `maxHeartbeats` option.
-/

set_option autoImplicit false

noncomputable section

namespace KWTheta398

open KWA3StaticSlices KWHEntAtoms348 KWR3Grad360 KWMargin378 Complex

/-- `(w − r)/(c − r)` in 378's `factor` form (both roots `r = (±a, 0)`). -/
def q (r c : ℝ × ℝ) (z : SpatialPoint) : ℂ :=
  KWComplexRootPotential.factor r (z 0) (z 1) / KWComplexRootPotential.factor r c.1 c.2

/-- 295's `φ_D` (as a function of the spatial point, `y`-independent). -/
def thetaD (d : KWTargetApproximation.Data) (c : ℝ × ℝ) (z : SpatialPoint) : ℝ :=
  arg (KWComplexRootPotential.polynomial (KWTargetApproximation.roots d) c.1 c.2)
    + arg (q (d.a, 0) c z) + arg (q (-d.a, 0) c z)

/-- Faithfulness row: `q` is 295's `1 + (w − c)/(c − r)`. -/
theorem q_eq_295 (r c : ℝ × ℝ) (z : SpatialPoint) (hc : KWComplexRootPotential.factor r c.1 c.2 ≠ 0) :
    q r c z = 1 + KWComplexRootPotential.factor c (z 0) (z 1) / KWComplexRootPotential.factor r c.1 c.2 := by
  unfold q
  rw [factor_split r c (z 0) (z 1)]
  field_simp

theorem poly_roots (d : KWTargetApproximation.Data) (x w : ℝ) :
    KWComplexRootPotential.polynomial (KWTargetApproximation.roots d) x w =
      KWComplexRootPotential.factor (d.a, 0) x w * KWComplexRootPotential.factor (-d.a, 0) x w := by
  simp [KWComplexRootPotential.polynomial, KWTargetApproximation.roots]

theorem poly_split (d : KWTargetApproximation.Data) (c : ℝ × ℝ) (z : SpatialPoint)
    (h1 : KWComplexRootPotential.factor (d.a, 0) c.1 c.2 ≠ 0)
    (h2 : KWComplexRootPotential.factor (-d.a, 0) c.1 c.2 ≠ 0) :
    KWComplexRootPotential.polynomial (KWTargetApproximation.roots d) (z 0) (z 1) =
      KWComplexRootPotential.polynomial (KWTargetApproximation.roots d) c.1 c.2 * q (d.a, 0) c z *
        q (-d.a, 0) c z := by
  rw [poly_roots, poly_roots]
  unfold q
  field_simp
  ring

theorem polar3 (u v w : ℂ) :
    u * v * w = ((‖u‖ * ‖v‖ * ‖w‖ : ℝ) : ℂ) * exp (((arg u + arg v + arg w : ℝ) : ℂ) * I) := by
  have e : u * v * w = (‖u‖ * exp (arg u * I)) * (‖v‖ * exp (arg v * I)) * (‖w‖ * exp (arg w * I)) := by
    rw [norm_mul_exp_arg_mul_I, norm_mul_exp_arg_mul_I, norm_mul_exp_arg_mul_I]
  rw [e]
  push_cast
  rw [add_mul, add_mul, exp_add, exp_add]
  ring

theorem pR_eq (d : KWTargetApproximation.Data) (z : SpatialPoint) :
    KWHEntAtoms340.pR d z = (KWComplexRootPotential.polynomial (KWTargetApproximation.roots d) (z 0) (z 1)).re :=
  rfl

theorem pI_eq (d : KWTargetApproximation.Data) (z : SpatialPoint) :
    KWHEntAtoms340.pI d z = (KWComplexRootPotential.polynomial (KWTargetApproximation.roots d) (z 0) (z 1)).im :=
  rfl

/-- Pointwise branch identity (no disk needed): `c` not a root. -/
theorem branch_at (d : KWTargetApproximation.Data) (c : ℝ × ℝ) (z : SpatialPoint)
    (h1 : KWComplexRootPotential.factor (d.a, 0) c.1 c.2 ≠ 0)
    (h2 : KWComplexRootPotential.factor (-d.a, 0) c.1 c.2 ≠ 0) :
    Real.cos (thetaD d c z) * Real.sqrt (KWHEntAtoms340.pR d z ^ 2 + KWHEntAtoms340.pI d z ^ 2) =
        KWHEntAtoms340.pR d z ∧
      Real.sin (thetaD d c z) * Real.sqrt (KWHEntAtoms340.pR d z ^ 2 + KWHEntAtoms340.pI d z ^ 2) =
        KWHEntAtoms340.pI d z := by
  rw [pR_eq, pI_eq, ← Complex.norm_eq_sqrt_sq_add_sq, poly_split d c z h1 h2]
  set u := KWComplexRootPotential.polynomial (KWTargetApproximation.roots d) c.1 c.2
  set v := q (d.a, 0) c z
  set w := q (-d.a, 0) c z
  have ht : thetaD d c z = arg u + arg v + arg w := rfl
  have hn : ‖u * v * w‖ = ‖u‖ * ‖v‖ * ‖w‖ := by rw [norm_mul, norm_mul]
  rw [ht, hn, polar3 u v w, re_ofReal_mul, im_ofReal_mul, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
  constructor <;> ring

/-- `c` is not a root when `0 < margin d c ρ` and `0 < ρ`. -/
theorem factor_ne_of_margin (d : KWTargetApproximation.Data) (c : ℝ × ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hm : 0 < margin d c ρ) :
    KWComplexRootPotential.factor (d.a, 0) c.1 c.2 ≠ 0 ∧ KWComplexRootPotential.factor (-d.a, 0) c.1 c.2 ≠ 0 := by
  unfold margin at hm
  have h1 := min_le_left ‖KWComplexRootPotential.factor (d.a, 0) c.1 c.2‖
    ‖KWComplexRootPotential.factor (-d.a, 0) c.1 c.2‖
  have h2 := min_le_right ‖KWComplexRootPotential.factor (d.a, 0) c.1 c.2‖
    ‖KWComplexRootPotential.factor (-d.a, 0) c.1 c.2‖
  constructor
  · intro h
    have h0 : ‖KWComplexRootPotential.factor (d.a, 0) c.1 c.2‖ = 0 := by rw [h, norm_zero]
    linarith
  · intro h
    have h0 : ‖KWComplexRootPotential.factor (-d.a, 0) c.1 c.2‖ = 0 := by rw [h, norm_zero]
    linarith

/-- **(b1)** `ThetaBranch d D r θ_D` on a `diskD1` disk, destructured through 378's `rootMargin_354`
(no disk-uniqueness lemma needed: `θ_D` depends only on the recovered center `c`). -/
theorem thetaBranch_354 (d : KWTargetApproximation.Data) (hsd : KWMinimumTarget.ScalarData d)
    (D : Set (ℝ × ℝ)) (hD : KWEnergyStepC3S11Lean245.diskD1 d D) :
    ∃ (c : ℝ × ℝ) (ρ : ℝ), 0 < ρ ∧ D = disk c ρ ∧ 0 < margin d c ρ ∧ RootMargin d D (margin d c ρ) ∧
      ∀ r : ℝ, ThetaBranch d D r (thetaD d c) := by
  obtain ⟨c, ρ, hρ, hDe, hm, hmar⟩ := rootMargin_354 d hsd D hD
  obtain ⟨h1, h2⟩ := factor_ne_of_margin d c ρ hρ hm
  exact ⟨c, ρ, hρ, hDe, hm, hmar, fun r z _ => branch_at d c z h1 h2⟩

end KWTheta398
