import CPhysOutputHermitianSymmetries134
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.RealDeriv

set_option autoImplicit false
open scoped Matrix
noncomputable section
namespace CPhysCurrentCoefficientDerivative146
open KWCPhys363
open CPhysOutputHermitianSymmetries134 (lift)

abbrev CMat24 := Matrix (Fin 24) (Fin 24) ℂ

theorem p_pos (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : 0 < p h := by
  unfold p
  nlinarith

theorem q_ne_zero (h : ℝ) : q h ≠ 0 := by
  unfold q
  nlinarith [sq_nonneg h]

theorem s_square (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : s h ^ 2 = p h :=
  Real.sq_sqrt (le_of_lt (p_pos h hh0 hh1))

theorem p_hasDerivAt (h : ℝ) : HasDerivAt p (-2 * h) h := by
  convert (hasDerivAt_const h (1 : ℝ)).sub ((hasDerivAt_id h).pow 2) using 1 <;>
    simp [p] <;> ring

theorem q_hasDerivAt (h : ℝ) : HasDerivAt q (2 * h / 3) h := by
  convert (hasDerivAt_const h (1 : ℝ)).add
    (((hasDerivAt_id h).pow 2).div_const 3) using 1 <;> simp [q]

theorem s_hasDerivAt (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) :
    HasDerivAt s (-h / s h) h := by
  convert (p_hasDerivAt h).sqrt (ne_of_gt (p_pos h hh0 hh1)) using 1
  change -h / s h = (-2 * h) / (2 * s h)
  ring

theorem a_hasDerivAt (h : ℝ) : HasDerivAt a (16 * h / (3 * q h ^ 2)) h := by
  convert ((p_hasDerivAt h).const_mul (-2)).div (q_hasDerivAt h) (q_ne_zero h) using 1
  field_simp [q_ne_zero h]
  unfold p q
  ring

theorem hq_hasDerivAt (h : ℝ) :
    HasDerivAt (fun u : ℝ => u * q u) (q h + h * (2 * h / 3)) h := by
  simpa using (hasDerivAt_id h).mul (q_hasDerivAt h)

theorem b_hasDerivAt (h : ℝ) (hh0 : 0 < h) :
    HasDerivAt (fun u : ℝ => p u / (u * q u))
      (((-2 * h) * h * q h - p h * (q h + h * (2 * h / 3))) /
        (h * q h) ^ 2) h := by
  convert (p_hasDerivAt h).div (hq_hasDerivAt h)
    (mul_ne_zero (ne_of_gt hh0) (q_ne_zero h)) using 1 <;> ring

theorem c_hasDerivAt (h : ℝ) (hh0 : 0 < h) :
    HasDerivAt (fun u : ℝ => (1 + 3 * u ^ 2) / (u * q u))
      ((6 * h ^ 2 * q h - (1 + 3 * h ^ 2) *
        (q h + h * (2 * h / 3))) / (h * q h) ^ 2) h := by
  have dc : HasDerivAt (fun u : ℝ => 1 + 3 * u ^ 2) (6 * h) h := by
    convert (hasDerivAt_const h (1 : ℝ)).add
      (((hasDerivAt_id h).pow 2).const_mul 3) using 1 <;> simp <;> ring
  convert dc.div (hq_hasDerivAt h) (mul_ne_zero (ne_of_gt hh0) (q_ne_zero h)) using 1 <;>
    ring

theorem hs_hasDerivAt (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) :
    HasDerivAt (fun u : ℝ => u * s u) ((1 - 2 * h ^ 2) / s h) h := by
  convert (hasDerivAt_id h).mul (s_hasDerivAt h hh0 hh1) using 1
  have hs := CPhysOutputHermitianSymmetries134.s_ne_zero h hh0 hh1
  have hsq := s_square h hh0 hh1
  field_simp [hs]
  unfold p at hsq
  nlinarith

/-- Ordinary scalar product rule, summed over the literal Fin 24 matrix index. -/
theorem entry_mul_hasDerivAt (A B : ℝ → CMat24) (Ap Bp : CMat24) (h : ℝ)
    (dA : ∀ i j, HasDerivAt (fun u => A u i j) (Ap i j) h)
    (dB : ∀ i j, HasDerivAt (fun u => B u i j) (Bp i j) h) (i j : Fin 24) :
    HasDerivAt (fun u => (A u * B u) i j) ((Ap * B h + A h * Bp) i j) h := by
  simpa only [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib] using
    (HasDerivAt.sum (u := Finset.univ) (fun k _ => (dA i k).mul (dB k j)))

theorem s_X_Mt (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) :
    s h • (X * (M h).transpose) = p h • (1 : Mat24) + (h * s h) • X := by
  rw [CPhysOutputHermitianSymmetries134.M_transpose]
  simp only [mul_sub, mul_smul_comm, mul_one,
    CPhysOutputFrameCommutators134.X_square, smul_sub, smul_smul,
    smul_neg, sub_neg_eq_add, smul_add, smul_smul]
  have hs : s h * s h = p h := by nlinarith [s_square h hh0 hh1]
  rw [hs]
  module

/-- Finite algebraic cancellation on the strict interior; no differentiability premise. -/
theorem cancelled_current (n : ℤ) (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) :
    (s h : ℂ) • (lift X * (lift (CPhysOutputHermitianSymmetries134.R h) +
      (Complex.I * (n : ℂ)) • lift (CPhysOutputHermitianSymmetries134.B h))) =
    ((h : ℂ) • (lift X * lift Y) + (s h : ℂ) • lift Y) *
      ((Complex.I * (n : ℂ)) • 1 + lift G + (a h : ℂ) • lift L) +
    ((p h : ℂ) • 1 + ((h * s h : ℝ) : ℂ) • lift X) * lift (V0 h) -
      ((s h / 2 : ℝ) : ℂ) • lift X := by
  have hs := CPhysOutputHermitianSymmetries134.s_ne_zero h hh0 hh1
  have hd := congrArg lift (CPhysOutputHermitianSymmetries134.D_formula h hs)
  have he := congrArg lift (s_X_Mt h hh0 hh1)
  have hone : lift (1 : Mat24) = (1 : CMat24) := by
    ext i j
    simp [lift, Matrix.one_apply]
  simp only [CPhysOutputHermitianSymmetries134.D,
    CPhysOutputHermitianSymmetries134.lift_smul,
    CPhysOutputHermitianSymmetries134.lift_mul,
    CPhysOutputHermitianSymmetries134.lift_add, hone] at hd he
  simp only [CPhysOutputHermitianSymmetries134.R,
    CPhysOutputHermitianSymmetries134.Pm,
    CPhysOutputHermitianSymmetries134.F,
    CPhysOutputHermitianSymmetries134.lift_sub,
    CPhysOutputHermitianSymmetries134.lift_add,
    CPhysOutputHermitianSymmetries134.lift_mul,
    CPhysOutputHermitianSymmetries134.lift_smul, hone]
  calc
    _ = ((s h : ℂ) • (lift X * lift (CPhysOutputHermitianSymmetries134.B h))) *
        ((Complex.I * (n : ℂ)) • 1 + lift G + (a h : ℂ) • lift L) +
        ((s h : ℂ) • (lift X * lift (M h).transpose)) * lift (V0 h) -
        ((s h / 2 : ℝ) : ℂ) • lift X := by
      simp only [mul_add, mul_sub, mul_smul_comm, smul_add, smul_sub,
        smul_smul, mul_one, smul_mul_assoc, mul_assoc]
      push_cast
      module
    _ = _ := by rw [hd, he]

theorem literal_current_entry_hasDerivAt
    (n : ℤ) (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1)
    (i j : Fin 24) :
    let B : ℝ → Mat24 := fun u => (M u).transpose * C u
    let R : ℝ → Mat24 := fun u => B u * (G + a u • L) +
      (M u).transpose * V0 u - (1 / 2 : ℝ) • (1 : Mat24)
    let Z : ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun u i j =>
      (R u i j : ℂ) + Complex.I * (n : ℂ) * (B u i j : ℂ)
    let Xc : Matrix (Fin 24) (Fin 24) ℂ := fun i j => (X i j : ℂ)
    let Yc : Matrix (Fin 24) (Fin 24) ℂ := fun i j => (Y i j : ℂ)
    let Lc : Matrix (Fin 24) (Fin 24) ℂ := fun i j => (L i j : ℂ)
    let Gc : Matrix (Fin 24) (Fin 24) ℂ := fun i j => (G i j : ℂ)
    let K : ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun u =>
      (s u : ℂ) • (Xc * Z u)
    let Fn : Matrix (Fin 24) (Fin 24) ℂ :=
      (Complex.I * (n : ℂ)) • 1 + Gc + (a h : ℂ) • Lc
    let D : Matrix (Fin 24) (Fin 24) ℂ :=
      (h : ℂ) • (Xc * Yc) + (s h : ℂ) • Yc
    let Dp : Matrix (Fin 24) (Fin 24) ℂ :=
      Xc * Yc - ((h / s h : ℝ) : ℂ) • Yc
    let E : Matrix (Fin 24) (Fin 24) ℂ :=
      (p h : ℂ) • 1 + ((h * s h : ℝ) : ℂ) • Xc
    let Ep : Matrix (Fin 24) (Fin 24) ℂ :=
      ((-2 * h : ℝ) : ℂ) • 1 +
        (((1 - 2 * h ^ 2) / s h : ℝ) : ℂ) • Xc
    let Tx : Mat24 := kr Kmat0 adXf + kr Kmat1 adYf
    let Tt : Mat24 := kr Kmat2 adT
    let bp : ℝ := ((-2 * h) * h * q h -
      p h * (q h + h * (2 * h / 3))) / (h * q h) ^ 2
    let cp : ℝ := (6 * h ^ 2 * q h -
      (1 + 3 * h ^ 2) * (q h + h * (2 * h / 3))) / (h * q h) ^ 2
    let Vc : Matrix (Fin 24) (Fin 24) ℂ := fun i j => (V0 h i j : ℂ)
    let Vpc : Matrix (Fin 24) (Fin 24) ℂ := fun i j =>
      ((bp * Tx i j + cp * Tt i j : ℝ) : ℂ)
    HasDerivAt (fun u : ℝ => K u i j)
      ((Dp * Fn + D * (((16 * h / (3 * (q h) ^ 2) : ℝ) : ℂ) • Lc) +
        Ep * Vc + E * Vpc +
        (((h / (2 * s h) : ℝ) : ℂ) • Xc)) i j) h := by
  intro B R Z Xc Yc Lc Gc K Fn D Dp E Ep Tx Tt bp cp Vc Vpc
  let Df : ℝ → CMat24 := fun u =>
    (u : ℂ) • (Xc * Yc) + (s u : ℂ) • Yc
  let Ff : ℝ → CMat24 := fun u =>
    (Complex.I * (n : ℂ)) • 1 + Gc + (a u : ℂ) • Lc
  let Ef : ℝ → CMat24 := fun u =>
    (p u : ℂ) • 1 + ((u * s u : ℝ) : ℂ) • Xc
  let Vf : ℝ → CMat24 := fun u i j => (V0 u i j : ℂ)
  have ds := s_hasDerivAt h hh0 hh1
  have dD : ∀ i j, HasDerivAt (fun u => Df u i j) (Dp i j) h := by
    intro i j
    simpa [Df, Dp, Matrix.smul_apply, smul_eq_mul, neg_div, sub_eq_add_neg] using
      (((hasDerivAt_id h).ofReal_comp.mul_const ((Xc * Yc) i j)).add
        (ds.ofReal_comp.mul_const (Yc i j)))
  have dF : ∀ i j, HasDerivAt (fun u => Ff u i j)
      ((((16 * h / (3 * q h ^ 2) : ℝ) : ℂ) • Lc) i j) h := by
    intro i j
    simpa [Ff, Matrix.smul_apply, smul_eq_mul] using
      (hasDerivAt_const h (((Complex.I * (n : ℂ)) • (1 : CMat24) + Gc) i j)).add
        ((a_hasDerivAt h).ofReal_comp.mul_const (Lc i j))
  have dE : ∀ i j, HasDerivAt (fun u => Ef u i j) (Ep i j) h := by
    intro i j
    simpa [Ef, Ep, Matrix.smul_apply, smul_eq_mul] using
      (((p_hasDerivAt h).ofReal_comp.mul_const ((1 : CMat24) i j)).add
        ((hs_hasDerivAt h hh0 hh1).ofReal_comp.mul_const (Xc i j)))
  have dV : ∀ i j, HasDerivAt (fun u => Vf u i j) (Vpc i j) h := by
    intro i j
    simpa only [Vf, Vpc, V0, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      bp, cp, Tx, Tt] using
      ((((b_hasDerivAt h hh0).mul_const (Tx i j)).add
        ((c_hasDerivAt h hh0).mul_const (Tt i j))).ofReal_comp)
  have dleft := entry_mul_hasDerivAt Df Ff Dp
    (((16 * h / (3 * q h ^ 2) : ℝ) : ℂ) • Lc) h dD dF i j
  have dright := entry_mul_hasDerivAt Ef Vf Ep Vpc h dE dV i j
  have dshift := (ds.div_const 2).ofReal_comp.mul_const (Xc i j)
  have dc := (dleft.add dright).sub dshift
  have hs := CPhysOutputHermitianSymmetries134.s_ne_zero h hh0 hh1
  have coeff : -(((-h / s h) / 2 : ℝ) : ℂ) = ((h / (2 * s h) : ℝ) : ℂ) := by
    push_cast
    ring
  have dc' : HasDerivAt
      (fun u => (Df u * Ff u + Ef u * Vf u - ((s u / 2 : ℝ) : ℂ) • Xc) i j)
      ((Dp * Fn + D * (((16 * h / (3 * q h ^ 2) : ℝ) : ℂ) • Lc) +
        Ep * Vc + E * Vpc + ((h / (2 * s h) : ℝ) : ℂ) • Xc) i j) h := by
    convert dc using 1
    change
        ((Dp * Fn + D * (((16 * h / (3 * q h ^ 2) : ℝ) : ℂ) • Lc) +
          Ep * Vc + E * Vpc + ((h / (2 * s h) : ℝ) : ℂ) • Xc) i j) =
        ((Dp * Fn + D * (((16 * h / (3 * q h ^ 2) : ℝ) : ℂ) • Lc)) i j +
          (Ep * Vc + E * Vpc) i j - (((-h / s h) / 2 : ℝ) : ℂ) * Xc i j)
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [sub_eq_add_neg, ← neg_mul, coeff]
    ring
  apply dc'.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds (show h ∈ Set.Ioo (0 : ℝ) 1 from ⟨hh0, hh1⟩)]
    with u hu
  have he := cancelled_current n u hu.1 hu.2
  change ((s u : ℂ) • (lift X *
    (lift (CPhysOutputHermitianSymmetries134.R u) +
      (Complex.I * (n : ℂ)) • lift (CPhysOutputHermitianSymmetries134.B u)))) i j = _
  exact congrArg (fun A : CMat24 => A i j) he

end CPhysCurrentCoefficientDerivative146
