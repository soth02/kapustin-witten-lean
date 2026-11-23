import CPhysZeroMeridianOutputClearing175
import CPhysZeroMeridianCurrentClearing175
import CPhysZeroCartesianPolynomialRowsZeroToTwo209
import CPhysZeroCartesianPolynomialRows03To05214
import CPhysZeroCartesianPolynomialRows06To08214
import CPhysZeroCartesianPolynomialRows09To11214
import CPhysZeroCartesianPolynomialRows12To14214
import CPhysZeroCartesianPolynomialRows15To17214
import CPhysZeroCartesianPolynomialRows18To20214
import CPhysZeroCartesianPolynomialRows21To23214
set_option autoImplicit false
open scoped Matrix BigOperators
open KWCPhys363
namespace CPhysLiteralZeroPotentialCartesian214
open CPhysOutputHermitianSymmetries134 (R F lift)

theorem sphere_relation (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) :
    (s h)^2 + h^2 - 1 = 0 := by
  rw [CPhysCurrentCoefficientDerivative146.s_square h hh0 hh1]
  unfold p
  ring

theorem full_cartesian_delta_zero (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) :
    ZPN209.litDelta h (s h) = 0 := by
  have hz := sphere_relation h hh0 hh1
  ext i j
  change ZPN209.litDelta h (s h) i j = 0
  by_cases hi0 : i.val < 3
  · have hf := CPhysZeroCartesianPolynomialRowsZeroToTwo209.literal_cartesian_delta_factor_rows_zero_to_two h (s h) i j hi0
    dsimp only at hf
    rw [hz, zero_mul] at hf
    exact hf
  ·
    by_cases hi1 : i.val < 6
    · have hf := CPhysZeroCartesianPolynomialRows03To05214.literal_cartesian_delta_factor_rows_03_to_05 h (s h) i j (by omega) hi1
      dsimp only at hf
      rw [hz, zero_mul] at hf
      exact hf
    ·
      by_cases hi2 : i.val < 9
      · have hf := CPhysZeroCartesianPolynomialRows06To08214.literal_cartesian_delta_factor_rows_06_to_08 h (s h) i j (by omega) hi2
        dsimp only at hf
        rw [hz, zero_mul] at hf
        exact hf
      ·
        by_cases hi3 : i.val < 12
        · have hf := CPhysZeroCartesianPolynomialRows09To11214.literal_cartesian_delta_factor_rows_09_to_11 h (s h) i j (by omega) hi3
          dsimp only at hf
          rw [hz, zero_mul] at hf
          exact hf
        ·
          by_cases hi4 : i.val < 15
          · have hf := CPhysZeroCartesianPolynomialRows12To14214.literal_cartesian_delta_factor_rows_12_to_14 h (s h) i j (by omega) hi4
            dsimp only at hf
            rw [hz, zero_mul] at hf
            exact hf
          ·
            by_cases hi5 : i.val < 18
            · have hf := CPhysZeroCartesianPolynomialRows15To17214.literal_cartesian_delta_factor_rows_15_to_17 h (s h) i j (by omega) hi5
              dsimp only at hf
              rw [hz, zero_mul] at hf
              exact hf
            ·
              by_cases hi6 : i.val < 21
              · have hf := CPhysZeroCartesianPolynomialRows18To20214.literal_cartesian_delta_factor_rows_18_to_20 h (s h) i j (by omega) hi6
                dsimp only at hf
                rw [hz, zero_mul] at hf
                exact hf
              ·
                have hf := CPhysZeroCartesianPolynomialRows21To23214.literal_cartesian_delta_factor_rows_21_to_23 h (s h) i j (by omega) i.isLt
                dsimp only at hf
                rw [hz, zero_mul] at hf
                exact hf

theorem cleared_output (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) :
    ZPN209.litAc h (s h) = (h * s h * q h) • R h := by
  exact CPhysZeroMeridianOutputClearing175.literal_zero_output_meridian_clearing h hh0 hh1

theorem cleared_current (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) :
    ZPN209.litJc h (s h) = (h^2 * (s h)^2 * (q h)^2) •
      CPhysZeroMeridianCurrentClearing175.realDerivative h := by
  have hc := CPhysZeroMeridianCurrentClearing175.literal_zero_current_meridian_clearing h hh0 hh1
  dsimp only at hc
  have hk : (fun i j => deriv (fun u : ℝ => s u * (X * R u) i j) h) =
      CPhysZeroMeridianCurrentClearing175.realDerivative h := by
    ext i j
    exact (CPhysZeroMeridianCurrentClearing175.real_current_entry_hasDerivAt h hh0 hh1 i j).deriv
  rw [hk] at hc
  exact hc

theorem scalar_cancellation (h t qv pv a k f n e : ℝ)
    (hh : h ≠ 0) (ht : t ≠ 0) (hq : qv ≠ 0) (hp : pv ≠ 0)
    (hs : t^2 = pv)
    (hc : (h*t*qv)^2*a - (h^2*t^2*qv^2)*k + (h^2*qv^2)*f -
      (h^2*t^2*qv^2/4)*e - t^2*n = 0) :
    a-k = -pv⁻¹*f + (h^2*qv^2)⁻¹*n + (1/4)*e := by
  rw [← hs] at hp ⊢
  field_simp
  nlinarith [hc]

theorem real_zero_potential (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) :
    (R h).transpose * R h - CPhysZeroMeridianCurrentClearing175.realDerivative h =
      (-(p h)⁻¹) • (F h * F h) + (h^2*(q h)^2)⁻¹ • ZPN209.litN h (s h) +
        (1/4 : ℝ) • (1 : Mat24) := by
  have hd := full_cartesian_delta_zero h hh0 hh1
  unfold ZPN209.litDelta at hd
  rw [cleared_output h hh0 hh1, cleared_current h hh0 hh1] at hd
  have hH : ZPN209.litH h (s h) = q h • F h :=
    CPhysZeroMeridianOutputClearing175.H_eq h
  rw [hH] at hd
  simp only [Matrix.transpose_smul, smul_mul_assoc, mul_smul_comm, smul_smul] at hd
  have hs := CPhysCurrentCoefficientDerivative146.s_square h hh0 hh1
  ext i j
  have hc := congrArg (fun A : Mat24 => A i j) hd
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.zero_apply] at hc ⊢
  apply scalar_cancellation h (s h) (q h) (p h) _ _ _ _ _
    (ne_of_gt hh0) (CPhysOutputHermitianSymmetries134.s_ne_zero h hh0 hh1)
    (CPhysCurrentCoefficientDerivative146.q_ne_zero h)
    (ne_of_gt (CPhysCurrentCoefficientDerivative146.p_pos h hh0 hh1)) hs
  convert hc using 1 <;> ring

theorem current_complex_derivative (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) :
    (fun i j => deriv (fun u : ℝ => ((s u : ℂ) • (lift X * lift (R u))) i j) h) =
      lift (CPhysZeroMeridianCurrentClearing175.realDerivative h) := by
  ext i j
  rw [CPhysZeroMeridianCurrentClearing175.zjc179_current_cast]
  exact (CPhysZeroMeridianCurrentClearing175.real_current_entry_hasDerivAt h hh0 hh1 i j).ofReal_comp.deriv

theorem literal_zero_potential_numerator
    (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) :
  let Tx : Mat24 := kr Kmat0 adXf + kr Kmat1 adYf;
  let Tt : Mat24 := kr Kmat2 adT;
  let B0 : Mat24 := p h • Tx + (1 + 3 * h^2) • Tt;
  let N : Mat24 :=
    (-8 * h^2 * q h) • Tt
      + (q h + 8 * h^2 / 3) • B0
      - (16 * s h * h^3 / 3) • (Y * L)
      - (16 * h^4 / 3) • (X * Y * L)
      + X * ((2 * s h * h * q h) • (Tx + Tt) - (2 * s h * h) • B0)
      + Y * ((2 * s h * h * q h) • (L * Tx - Tx * L)
          - (2 * s h * h) • (L * B0 - B0 * L))
      + B0 * B0;
  let Z : ℝ → Matrix (Fin 24) (Fin 24) ℂ :=
    fun u => CPhysOutputHermitianSymmetries134.lift
      (CPhysOutputHermitianSymmetries134.R u);
  let K : ℝ → Matrix (Fin 24) (Fin 24) ℂ :=
    fun u => (s u : ℂ) • (CPhysOutputHermitianSymmetries134.lift X * Z u);
  let Kp : Matrix (Fin 24) (Fin 24) ℂ :=
    fun (i j : Fin 24) => deriv (fun (u : ℝ) => K u i j) h;
  @Sub.sub (Matrix (Fin 24) (Fin 24) ℂ) inferInstance
      ((Z h).conjTranspose * Z h) Kp
    = CPhysOutputHermitianSymmetries134.lift
      ((-(p h)⁻¹) •
          (CPhysOutputHermitianSymmetries134.F h *
            CPhysOutputHermitianSymmetries134.F h)
        + (h^2 * (q h)^2)⁻¹ • N + (1 / 4 : ℝ) • (1 : Mat24)) := by
  intro Tx Tt B0 N Z K Kp
  have hs := CPhysCurrentCoefficientDerivative146.s_square h hh0 hh1
  have hb : ZPN209.litBbar h (s h) = B0 := by
    dsimp only [ZPN209.litBbar, ZPN209.litTx, ZPN209.litTt, B0, Tx, Tt]
    rw [hs]
    have hp : p h + 4*h^2 = 1+3*h^2 := by unfold p; ring
    rw [hp]
  have hq : ZPN209.litQbar h (s h) = q h := by
    dsimp only [ZPN209.litQbar]
    rw [hs]
    unfold p q
    ring
  have hn : ZPN209.litN h (s h) = N := by
    unfold ZPN209.litN
    rw [hb, hq]
    rfl
  have hr := real_zero_potential h hh0 hh1
  rw [hn] at hr
  have hk : Kp = lift (CPhysZeroMeridianCurrentClearing175.realDerivative h) :=
    current_complex_derivative h hh0 hh1
  change (lift (R h)).conjTranspose * lift (R h) - Kp = _
  rw [hk, CPhysOutputHermitianSymmetries134.lift_conjTranspose,
    ← CPhysOutputHermitianSymmetries134.lift_mul,
    ← CPhysOutputHermitianSymmetries134.lift_sub, hr]

end CPhysLiteralZeroPotentialCartesian214
