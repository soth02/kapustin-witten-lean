import CPhysZeroLowerPhysicalBridge602
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysZeroBlock0LowerMatching602
open CPhysZeroLowerCoefficients602
open CPhysZeroLowerCoefficientCheck602
theorem basis_restrict (M : Mat24) (a b : Fin 4) :
    (CPhysZeroFixedCorrection169Application.basis.transpose * M * CPhysZeroFixedCorrection169Application.basis) (idx a) (idx b) =
      (O4.transpose * M * O4) a b := rfl
theorem nn_eval (t : ℝ) (a b : Fin 4) : B557.pev (nn a b) t = ((Nev t).transpose * Nev t) a b := by
  simp only [nn, sumP_eval, B557.pev_pmul, Matrix.mul_apply, Matrix.transpose_apply, Nev, numerator_data]
theorem xn_eval (t : ℝ) (a b : Fin 4) : B557.pev (xn nr a b) t = (Matrix.map xl (Int.cast : ℤ → ℝ) * Nev t) a b := by
  simp only [xn, sumP_eval, B557.pev_psc, Matrix.mul_apply, Matrix.map_apply, Nev, numerator_data]
theorem xnp_eval (t : ℝ) (a b : Fin 4) : B557.pev (xn nrp a b) t = (Matrix.map xl (Int.cast : ℤ → ℝ) * Npev t) a b := by
  simp only [xn, sumP_eval, B557.pev_psc, Matrix.mul_apply, Matrix.map_apply, Npev, numeratorp_data]
noncomputable def inner4 (t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun a b => (O4.transpose * Mrhs t * O4) a b -
    (4 * (1-t^2) * (3*t^4+10*t^2+3)^2 * (1+t^2)^2) *
      (t * CPhysZeroFixedCorrection169Application.primeMatrix t (idx a) (idx b) -
        CPhysZeroFixedCorrection169Application.evalMatrix t (idx a) (idx b))
theorem mrhs_restrict (t : ℝ) : O4.transpose * Mrhs t * O4 =
    (2 : ℝ) • ((1/4 : ℝ) • ((Nev t).transpose * Nev t)) -
    (1-t^2) • ((2*t*(1+t^2)*(3*t^4+10*t^2+3)) • ((1/2 : ℝ) • (Matrix.map xl (Int.cast : ℤ → ℝ) * Npev t)) -
      ((2+6*t^2)*(3*t^4+10*t^2+3)+2*t*(1+t^2)*(12*t^3+20*t)) •
        ((1/2 : ℝ) • (Matrix.map xl (Int.cast : ℤ → ℝ) * Nev t))) -
    ((1/100 : ℝ) * (2*t^2*(1-t^2)^2*(3*t^4+10*t^2+3)^2 +
      2*(1-t^2)^2*(3*t^4+10*t^2+3)^2*(1+t^2)^2)) • Matrix.map gamma (Int.cast : ℤ → ℝ) -
    ((8/100 : ℝ)*t^2*(3*t^4+10*t^2+3)^2*(1+t^2)^2) • ((1/4 : ℝ) • Matrix.map ggram (Int.cast : ℤ → ℝ)) := by
  have hn : O4.transpose * ((CPhysZeroCurrentDerivativeClearing168.numerator t).transpose *
      CPhysZeroCurrentDerivativeClearing168.numerator t) * O4 = (1/4 : ℝ) • ((Nev t).transpose * Nev t) := by
    simpa only [Matrix.mul_assoc] using num_gram t
  have hx : O4.transpose * (X * CPhysZeroCurrentDerivativeClearing168.numerator t) * O4 =
      (1/2 : ℝ) • (Matrix.map xl (Int.cast : ℤ → ℝ) * Nev t) := by simpa only [Matrix.mul_assoc] using x_num t
  have hxp : O4.transpose * (X * CPhysZeroCurrentDerivativeClearing168.numeratorp t) * O4 =
      (1/2 : ℝ) • (Matrix.map xl (Int.cast : ℤ → ℝ) * Npev t) := by simpa only [Matrix.mul_assoc] using x_nump t
  have hg : O4.transpose * (G.transpose * G) * O4 = (1/4 : ℝ) • Matrix.map ggram (Int.cast : ℤ → ℝ) := by
    simpa only [Matrix.mul_assoc] using ggram_cast
  unfold Mrhs
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [hn, hx, hxp, Matrix.mul_one, gamma_cast, hg]
theorem mc_eval (t : ℝ) (a b : Fin 4) : B557.pev (mc a b) t = 1600 * inner4 t a b := by
  simp only [mc, B557.pev_padd, B557.pev_psc, B557.pev_pmul, B557.pev_psub]
  rw [nn_eval, xn_eval, xnp_eval]
  simp only [bp, rp, kp, tp, d, dp, B557.pev_cons, B557.pev_nil]
  rw [← hs_eval, ← hsp_eval]
  simp only [inner4, mrhs_restrict, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  push_cast
  ring
theorem local_index (a : Fin 4) : CPhysZeroFixedCorrection169Application.localIndex (idx a) = a := by
  fin_cases a <;> rfl
theorem delta_eval (t : ℝ) (a : Fin 4) : B557.pev (delta a) t = if a = 0 then 1 else 1-t := by
  unfold delta
  split_ifs <;> simp only [B557.pev_cons, B557.pev_nil] <;> push_cast <;> ring
theorem dt_sandwich (t : ℝ) (M : Mat24) (a b : Fin 4) :
    (Dt t * M * Dt t) (idx a) (idx b) = B557.pev (delta a) t * M (idx a) (idx b) * B557.pev (delta b) t := by
  simp only [Dt, Matrix.diagonal_mul, Matrix.mul_diagonal, local_index, delta_eval]
theorem coefficient_evaluation (t : ℝ) (a b : Fin 4) :
    B557.pev (B557.pget BZB.P_zbg0 (a.val+4) (b.val+4)) t * (1-t)^2 = B557.pev (cleared a b) t := by
  fin_cases a <;> fin_cases b
  · exact evaluated_0_0 t
  · exact evaluated_0_1 t
  · exact evaluated_0_2 t
  · exact evaluated_0_3 t
  · exact evaluated_1_0 t
  · exact evaluated_1_1 t
  · exact evaluated_1_2 t
  · exact evaluated_1_3 t
  · exact evaluated_2_0 t
  · exact evaluated_2_1 t
  · exact evaluated_2_2 t
  · exact evaluated_2_3 t
  · exact evaluated_3_0 t
  · exact evaluated_3_1 t
  · exact evaluated_3_2 t
  · exact evaluated_3_3 t
theorem lower_cleared (t : ℝ) (a b : Fin 4) :
    B557.pev (B557.pget BZB.P_zbg0 (a.val+4) (b.val+4)) t * (1-t)^2 =
      1600 * (Dt t * (CPhysZeroFixedCorrection169Application.basis.transpose * Mrhs t *
          CPhysZeroFixedCorrection169Application.basis -
        (4*(1-t^2)*(3*t^4+10*t^2+3)^2*(1+t^2)^2) •
          (t • CPhysZeroFixedCorrection169Application.primeMatrix t - CPhysZeroFixedCorrection169Application.evalMatrix t)) * Dt t) (idx a) (idx b) := by
  rw [coefficient_evaluation, cleared, B557.pev_pmul, B557.pev_pmul, mc_eval, dt_sandwich]
  simp only [inner4, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, basis_restrict]
  ring
theorem lower_match (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) (a b : Fin 4) :
    B557.pev (B557.pget BZB.P_zbg0 (a.val+4) (b.val+4)) t = 1600 * Chat t (idx a) (idx b) := by
  rw [chat_eq_poly t ht0 ht1]
  have hne : (1-t)^2 ≠ 0 := pow_ne_zero 2 (ne_of_gt (sub_pos.mpr ht1))
  have hc := (eq_div_iff hne).2 (lower_cleared t a b)
  simpa only [ChatPoly, Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hc
end CPhysZeroBlock0LowerMatching602
