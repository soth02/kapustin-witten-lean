import CPhysLiteralSignedPotentialQuadratic223
import CPhysRealification140
import CPhysLow074FullPolynomialPSD238
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysLow074PhysicalResidual238
open CPhysOutputHermitianSymmetries134 (lift)
open CPhysLiteralSignedPotentialQuadratic223 (pair)

noncomputable def H (z : ℝ) : ℝ := 2 * z / (1 + z ^ 2)
noncomputable def scale (z : ℝ) : ℝ :=
  16 * z ^ 2 * (1 - z ^ 2) ^ 2 * (3 + 10 * z ^ 2 + 3 * z ^ 4) ^ 2
noncomputable def Fn (m : ℤ) (h : ℝ) : Matrix (Fin 24) (Fin 24) ℂ :=
  (Complex.I * (m : ℂ)) • 1 + lift (G + a h • L)
noncomputable def Mn (m : ℤ) : Matrix (Fin 24) (Fin 24) ℂ :=
  (m : ℂ) • 1 - Complex.I • lift G
noncomputable def E (m : ℤ) (h : ℝ) : Matrix (Fin 24) (Fin 24) ℂ :=
  (((p h)⁻¹ : ℝ) : ℂ) • ((Fn m h).conjTranspose * Fn m h) +
  (((h ^ 2 * (q h) ^ 2)⁻¹ : ℝ) : ℂ) • lift (ZPN209.litN h (s h)) +
  ((1 / (4 * h ^ 2) : ℝ) : ℂ) • 1 +
  (2 : ℂ) • Mn m - ((h ^ 2 / p h : ℝ) : ℂ) • (Mn m * Mn m)
noncomputable def realify (A : Matrix (Fin 24) (Fin 24) ℂ) :
    Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun i j =>
  Fin.addCases
    (fun r => Fin.addCases (fun c => (A r c).re) (fun c => -(A r c).im) j)
    (fun r => Fin.addCases (fun c => (A r c).im) (fun c => (A r c).re) j) i
noncomputable def Q (m : ℤ) (z : ℝ) : Matrix (Fin (24+24)) (Fin (24+24)) ℝ :=
  let idx := CPhysLow074FullPolynomialPSD238.idxL
  let tab := if m = 2 then CPhysLow074FullPolynomialPSD238.tab2
    else CPhysLow074FullPolynomialPSD238.tab3
  fun i j => ∑ b : Fin 8, if i.val ∈ idx b ∧ j.val ∈ idx b then
    B557.pev (B557.pget (tab b) ((idx b).idxOf i.val) ((idx b).idxOf j.val)) z else 0

theorem inverse_chart (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) :
    0 < h / (1 + s h) ∧ h / (1 + s h) < 1 ∧ H (h / (1 + s h)) = h := by
  have hp : 0 < p h := by unfold p; nlinarith
  have hs : 0 < s h := Real.sqrt_pos.2 hp
  have hs2 : (s h)^2 = 1-h^2 := Real.sq_sqrt hp.le
  have hd : 0 < 1+s h := by linarith
  refine ⟨div_pos hh0 hd, (div_lt_one hd).2 (by linarith), ?_⟩
  unfold H
  apply (div_eq_iff (by positivity : 1+(h/(1+s h))^2 ≠ 0)).2
  have key : (1+s h)^2+h^2 = 2*(1+s h) := by nlinarith [hs2]
  field_simp
  rw [key]
  ring

theorem scale_pos (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : 0 < scale z := by
  have hb : 0 < 1-z^2 := by nlinarith
  have hk : 0 < 3+10*z^2+3*z^4 := by positivity
  unfold scale
  exact mul_pos (mul_pos (mul_pos (by norm_num) (pow_pos hz0 2)) (pow_pos hb 2))
    (pow_pos hk 2)

theorem Q_nonneg (m : ℤ) (hm : m=2 ∨ m=3) (z : ℝ)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (x : Fin (24+24) → ℝ) :
    0 ≤ ∑ i, ∑ j, Q m z i j * x i * x j :=
  CPhysLow074FullPolynomialPSD238.literal_low074_full_polynomial_psd m hm z hz0 hz1 x

noncomputable def Z (m : ℤ) (h : ℝ) : Matrix (Fin 24) (Fin 24) ℂ :=
  lift (CPhysOutputHermitianSymmetries134.R h) +
    (Complex.I * (m : ℂ)) • lift (CPhysOutputHermitianSymmetries134.B h)
noncomputable def K (m : ℤ) (h : ℝ) : Matrix (Fin 24) (Fin 24) ℂ :=
  (s h : ℂ) • (lift X * Z m h)
noncomputable def Kp (m : ℤ) (h : ℝ) : Matrix (Fin 24) (Fin 24) ℂ :=
  fun i j => deriv (fun v : ℝ => K m v i j) h
noncomputable def residual (m : ℤ) (h : ℝ) : Matrix (Fin 24) (Fin 24) ℂ :=
  (Z m h).conjTranspose * Z m h - Kp m h +
  ((1 / (4 * h ^ 2) + 3 / 4 : ℝ) : ℂ) • 1 +
  (2 : ℂ) • Mn m - ((h ^ 2 / p h : ℝ) : ℂ) • (Mn m * Mn m)

theorem Fn_action (m : ℤ) (h : ℝ) (x : C24) (k : Fin 24) :
    ∑ j : Fin 24, Fn m h k j * x j =
      Complex.I * (m : ℂ) * x k + mv G x k + (a h : ℂ) * mv L x k := by
  simp only [Fn, lift, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
    Matrix.one_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
    mv, Complex.ofRealHom_eq_coe, Complex.ofReal_add, Complex.ofReal_mul,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum]
  ring

theorem derivative_pairing (m : ℤ) (h : ℝ) (hh0 : 0<h) (hh1 : h<1) (x : C24) :
    (pair x ((Z m h).conjTranspose * Z m h - Kp m h)).re =
      square (fun k => Complex.I * (m : ℂ) * x k +
        mv G x k + (a h : ℂ) * mv L x k) / p h +
      (pair x (lift (ZPN209.litN h (s h)))).re / (h^2*(q h)^2) + square x / 4 :=
  CPhysLiteralSignedPotentialQuadratic223.literal_signed_potential_quadratic m h hh0 hh1 x

theorem residual_pairing (m : ℤ) (h : ℝ) (hh0 : 0<h) (hh1 : h<1) (x : C24) :
    (pair x (E m h)).re = (pair x (residual m h)).re - square x := by
  have hg := CPhysLiteralSignedPotentialQuadratic223.pair_gram x _ (Fn m h) (Fn_action m h x)
  have hd := derivative_pairing m h hh0 hh1 x
  simp only [CPhysLiteralSignedPotentialQuadratic223.pair_sub, Complex.sub_re] at hd
  unfold E residual
  simp only [CPhysLiteralSignedPotentialQuadratic223.pair_add,
    CPhysLiteralSignedPotentialQuadratic223.pair_sub,
    CPhysLiteralSignedPotentialQuadratic223.pair_smul,
    CPhysLiteralSignedPotentialQuadratic223.pair_one, hg, Complex.add_re,
    Complex.sub_re, Complex.re_ofReal_mul,
    CPhysLiteralSignedPotentialQuadratic223.re_sum_star_mul_self]
  rw [hd]
  push_cast
  ring
end CPhysLow074PhysicalResidual238
