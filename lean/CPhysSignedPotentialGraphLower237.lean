import CPhysLiteralSignedPotentialQuadratic223
import CPhysMeridianLowerBoundCompletion584
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysSignedPotentialGraphLower237

/-- `s(h)^2 = p(h)` on the strict window `0 < h < 1`. -/
theorem s_sq (h : ℝ) (hh1 : h < 1) (hhm : -1 < h) : s h ^ 2 = p h := by
  unfold s
  rw [Real.sq_sqrt]
  unfold p
  nlinarith

/-- First discriminator, scalar part: `litQbar h (s h) = q h`. -/
theorem litQbar_s (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) :
    ZPN209.litQbar h (s h) = q h := by
  unfold ZPN209.litQbar
  rw [s_sq h hh1 (by linarith)]
  unfold p q
  ring

/-- First discriminator, matrix part: `litBbar h (s h) = p h • Tx + (1 + 3h²) • Tt`. -/
theorem litBbar_s (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) :
    ZPN209.litBbar h (s h) =
      p h • (kr Kmat0 adXf + kr Kmat1 adYf) + (1 + 3 * h ^ 2) • kr Kmat2 adT := by
  unfold ZPN209.litBbar ZPN209.litTx ZPN209.litTt
  rw [s_sq h hh1 (by linarith)]
  have : p h + 4 * h ^ 2 = 1 + 3 * h ^ 2 := by unfold p; ring
  rw [this]

/-- After substituting `r = s h`, `litN` is exactly the ordered `N` of
`CPhysMeridianLowerBoundCompletion584.literal_application`. -/
theorem litN_s (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) :
    let Tx : Mat24 := kr Kmat0 adXf + kr Kmat1 adYf;
    let Tt : Mat24 := kr Kmat2 adT;
    let B0 : Mat24 := p h • Tx + (1 + 3 * h^2) • Tt;
    ZPN209.litN h (s h) =
      (-8 * h^2 * q h) • Tt
        + (q h + 8 * h^2 / 3) • B0
        - (16 * s h * h^3 / 3) • (Y * L)
        - (16 * h^4 / 3) • (X * Y * L)
        + X * ((2 * s h * h * q h) • (Tx + Tt) - (2 * s h * h) • B0)
        + Y * ((2 * s h * h * q h) • (L * Tx - Tx * L)
            - (2 * s h * h) • (L * B0 - B0 * L))
        + B0 * B0 := by
  intro Tx Tt B0
  have hB : ZPN209.litBbar h (s h) = B0 := litBbar_s h hh0 hh1
  unfold ZPN209.litN
  rw [litQbar_s h hh0 hh1, hB]
  rfl

/-- The ordered double pairing of a lifted real matrix equals the `mv` pairing. -/
theorem pair_lift_eq_mv (N : Mat24) (u : C24) :
    (∑ i : Fin 24, ∑ j : Fin 24,
      star (u i) * (CPhysOutputHermitianSymmetries134.lift N i j) * u j) =
    ∑ i : Fin 24, star (u i) * mv N u i := by
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mv, Finset.mul_sum, CPhysOutputHermitianSymmetries134.lift,
    Matrix.map_apply, Complex.ofRealHom_eq_coe, mul_assoc]

theorem literal_signed_potential_graph_lower
    (n : ℤ) (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) (u : C24) :
    let Z : ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun v =>
      CPhysOutputHermitianSymmetries134.lift
        (CPhysOutputHermitianSymmetries134.R v) +
      (Complex.I * (n : ℂ)) • CPhysOutputHermitianSymmetries134.lift
        (CPhysOutputHermitianSymmetries134.B v);
    let K : ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun v =>
      (s v : ℂ) • (CPhysOutputHermitianSymmetries134.lift X * Z v);
    let Kp : Matrix (Fin 24) (Fin 24) ℂ := fun i j =>
      deriv (fun v : ℝ => K v i j) h;
    square (fun k => Complex.I * (n : ℂ) * u k +
      mv G u k + (a h : ℂ) * mv L u k) / p h -
        (51 / 4 : ℝ) * square u ≤
      (∑ i : Fin 24, ∑ j : Fin 24,
        star (u i) * (((Z h).conjTranspose * Z h - Kp) i j) * u j).re := by
  intro Z K Kp
  -- accepted SPQ exact signed potential quadratic identity (same literal current)
  have hspq : (∑ i : Fin 24, ∑ j : Fin 24,
        star (u i) * (((Z h).conjTranspose * Z h - Kp) i j) * u j).re =
      square (fun k => Complex.I * (n : ℂ) * u k +
        mv G u k + (a h : ℂ) * mv L u k) / p h +
      (∑ i : Fin 24, ∑ j : Fin 24,
        star (u i) * (CPhysOutputHermitianSymmetries134.lift
          (ZPN209.litN h (s h)) i j) * u j).re /
        (h ^ 2 * (q h) ^ 2) + square u / 4 :=
    CPhysLiteralSignedPotentialQuadratic223.literal_signed_potential_quadratic n h hh0 hh1 u
  -- accepted W13 completion584 minus13 bound on the full ordered numerator
  have hw := CPhysMeridianLowerBoundCompletion584.literal_application h hh0 hh1 u
  have hN := litN_s h hh0 hh1
  simp only at hw hN
  rw [← hN, ← pair_lift_eq_mv] at hw
  rw [hspq]
  linarith
end CPhysSignedPotentialGraphLower237
