import CPhysRealZeroMultiplierAlgebra159

set_option autoImplicit false
open scoped BigOperators Matrix
namespace CPhysRealZeroLiteralDensity159
open KWCPhys363 CPhysRealZeroMultiplierAlgebra159
open CPhysOutputHermitianSymmetries134

noncomputable def realR (t : ℝ) : Mat24 :=
  (M t).transpose * C t * (G + a t • L) +
    (M t).transpose * V0 t - (1 / 2 : ℝ) • 1
theorem realR_formula (t : ℝ) : realR t =
    (M t).transpose * C t * (G + a t • L) +
      (M t).transpose * V0 t - (1 / 2 : ℝ) • 1 := rfl
noncomputable def realK (t : ℝ) : Mat24 := s t • (X * realR t)
noncomputable def realKp (h : ℝ) : Mat24 := fun i j => deriv (fun t => realK t i j) h
noncomputable def profile (g : P0) (t : ℝ) : R24 :=
  fun i => (extend (realInclusion g) t i).re
noncomputable def velocity (g : P0) (h : ℝ) : R24 :=
  fun i => (heightDeriv (realInclusion g) h i).re

theorem extend_cast (g : P0) (t : ℝ) :
    extend (realInclusion g) t = fun i => (profile g t i : ℂ) := by
  funext i
  exact (extend_real g t i).symm

theorem velocity_cast (g : P0) (hg : D0r g) (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    heightDeriv (realInclusion g) h = fun i => (velocity g h i : ℂ) := by
  funext i
  exact (derivative_real g hg h h0 h1 i).symm

theorem realK_entry (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    ∀ i j, DifferentiableAt ℝ (fun t => realK t i j) h :=
  CPhysLiteralCurrentDerivative140.entry_smul
    (CPhysLiteralCurrentDerivative140.s_differentiableAt h h0 h1)
    (CPhysLiteralCurrentDerivative140.entry_mul
      (CPhysLiteralCurrentDerivative140.entry_const X h)
      (CPhysLiteralCurrentDerivative140.R_entry h h0 h1))

theorem lift_realK (t : ℝ) :
    (s t : ℂ) • (lift X * lift (realR t)) = lift (realK t) := by
  rw [realK, lift_smul, lift_mul]

theorem lift_entries (A : Mat24) : (fun i j => (A i j : ℂ)) = lift A := rfl

theorem lift_realK_deriv (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    (fun i j => deriv (fun t => lift (realK t) i j) h) = lift (realKp h) := by
  ext i j
  exact ((realK_entry h h0 h1 i j).hasDerivAt.ofReal_comp).deriv

theorem realK_symmetric (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    (realK h).transpose = realK h := by
  have hs := literal_current_hermitian 0 h h0 h1
  dsimp only at hs
  simp only [Int.cast_zero, mul_zero, zero_mul, add_zero] at hs
  change ((s h : ℂ) • (lift X * lift (realR h))).conjTranspose =
    (s h : ℂ) • (lift X * lift (realR h)) at hs
  rw [lift_realK, lift_conjTranspose] at hs
  ext i j
  have hij := congrArg Complex.re (congrFun (congrFun hs i) j)
  exact hij

theorem real_current_eq (g : P0) (t : ℝ) :
    (∑ i : Fin 24, ∑ j : Fin 24,
      star (extend (realInclusion g) t i) * lift (realK t) i j *
        extend (realInclusion g) t j).re = quad (realK t) (profile g t) (profile g t) := by
  rw [extend_cast]
  exact quad_lift _ _ _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem actual_real_zero_square (g : P0) (hg : D0r g) (h : ℝ)
    (h0 : 0 < h) (h1 : h < 1) :
    square (Tn 0 (realInclusion g) h - (1 / 2 : ℂ) • extend (realInclusion g) h) =
      p h * (velocity g h ⬝ᵥ velocity g h) +
        quad ((realR h).transpose * realR h - realKp h) (profile g h) (profile g h) +
        deriv (fun t => quad (realK t) (profile g t) (profile g t)) h := by
  have hs := CPhysLiteralOutputSquare140.literal_output_square 0 (realInclusion g)
    (CPhysRealZeroDomainInclusion107.real_zero_domain_to_complex g hg) h h0 h1
  dsimp only at hs
  simp only [Int.cast_zero, mul_zero, zero_mul, add_zero] at hs
  simp only [← realR_formula, lift_entries, lift_realK] at hs
  rw [lift_realK_deriv h h0 h1, lift_conjTranspose, ← lift_mul, ← lift_sub] at hs
  simp only [real_current_eq] at hs
  rw [velocity_cast g hg h h0 h1, square_real, extend_cast] at hs
  simp only [lift, Matrix.map_apply, Complex.ofRealHom_eq_coe] at hs
  rw [quad_lift] at hs
  simpa only [extend_cast] using hs

theorem square_mv_real (A : Mat24) (v : R24) :
    square (mv A (fun i => (v i : ℂ))) = quad (A.transpose * A) v v := by
  rw [CPhysLiteralOutputSquare140.mv_eq_mulVec,
    CPhysLiteralOutputSquare140.square_mulVec, lift_conjTranspose, ← lift_mul,
    ← CPhysLiteralOutputSquare140.quad_eq]
  exact quad_lift _ _ _

theorem actual_real_zero_input_density (g : P0) (hg : D0r g) (h : ℝ)
    (h0 : 0 < h) (h1 : h < 1) :
    AnDensity 0 (realInclusion g) h =
      p h * (velocity g h ⬝ᵥ velocity g h) +
        quad (((1 / 4 + 1 / h ^ 2 : ℝ) • (1 : Mat24)) +
          (p h)⁻¹ • (G.transpose * G)) (profile g h) (profile g h) := by
  have hang : angular 0 (realInclusion g) h = mv G (extend (realInclusion g) h) := by
    funext i
    simp [angular]
  rw [AnDensity, hang, velocity_cast g hg h h0 h1, extend_cast, square_real,
    square_mv_real, quad_add, quad_smul, quad_smul, quad_one]
  rw [square_real]
  ring

end CPhysRealZeroLiteralDensity159
