import GmActualOrderedBlock207
import GmAffineEntrySumNorm1301
open scoped BigOperators
open GmAffineEntrySumNorm1301
set_option autoImplicit false
namespace GmActualFiveRows211

theorem jet_zero (F : ℝ → Mat) : J 0 F = F 0 := by
  ext p q
  exact congrFun (iteratedDeriv_zero (f := fun t => F t p q)) 0

theorem predecessor_power (r : ℝ) (hr : 0 < r) (m : ℕ) (hm : 1 ≤ m) :
    (r⁻¹)^(m-1) = r * (r⁻¹)^m := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  simp only [Nat.add_sub_cancel, pow_succ]
  field_simp

theorem base_row_bound (r C E : ℝ) (hr : 1 ≤ r) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (K : ℝ → Mat) (hK : ∀ m : ℕ, m ≤ 6 → N (J m K) ≤ C * (r⁻¹)^m * E)
    (m : ℕ) (hm : m ≤ 6) :
    N (J m K) ≤ C * (r * (r⁻¹)^m) * E := by
  apply (hK m hm).trans
  have hp : 0 ≤ (r⁻¹)^m := pow_nonneg (inv_nonneg.mpr (by linarith)) _
  nlinarith [mul_nonneg hC hp, mul_nonneg (mul_nonneg hC hp) hE]

theorem affine_row_smooth (A B : Mat) (K : ℝ → Mat)
    (hK : ∀ p q : Fin 24, ContDiffAt ℝ 6 (fun t : ℝ => K t p q) 0) :
    ∀ p q : Fin 24, ContDiffAt ℝ 6
      (fun t : ℝ => ((A + (t : ℂ) • B) * K t) p q) 0 := by
  intro p q
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact ContDiffAt.sum (fun k _ =>
    (contDiffAt_const.add ((GmAffineScalar192.cast_cd 6 0).mul contDiffAt_const)).mul (hK k q))

-- A finite norm-transfer child, with arbitrary affine matrices and no physical profiles.
theorem affine_row_bound (r C E L : ℝ) (hr : 1 ≤ r) (hC : 0 ≤ C)
    (hE : 0 ≤ E) (hL : 0 ≤ L) (A B : Mat) (K : ℝ → Mat)
    (hK : ∀ p q : Fin 24, ContDiffAt ℝ 6 (fun t : ℝ => K t p q) 0)
    (hjets : ∀ m : ℕ, m ≤ 6 → N (J m K) ≤ C * (r⁻¹)^m * E)
    (hA : N A ≤ L*r) (hB : N B ≤ L) (m : ℕ) (hm : m ≤ 6) :
    N (J m (fun t => (A + (t : ℂ) • B) * K t)) ≤
      (7*L*C) * (r * (r⁻¹)^m) * E := by
  have hr0 : 0 < r := by linarith
  have hp : 0 ≤ (r⁻¹)^m := pow_nonneg (inv_nonneg.mpr hr0.le) _
  by_cases hm0 : m = 0
  · subst m
    rw [jet_zero]
    simp only [Complex.ofReal_zero, zero_smul, add_zero, pow_zero, mul_one]
    have hk0 := hjets 0 (by omega)
    rw [jet_zero] at hk0
    simp only [pow_zero, mul_one] at hk0
    have hb := (N_mul A (K 0)).trans
      (mul_le_mul hA hk0 (N_nonneg _) (by positivity : 0 ≤ L*r))
    nlinarith [mul_nonneg hL (mul_nonneg hC hE),
      mul_nonneg hr0.le (mul_nonneg hL (mul_nonneg hC hE))]
  · have hm1 : 1 ≤ m := by omega
    have hpred := hjets (m-1) (by omega)
    rw [predecessor_power r hr0 m hm1] at hpred
    have hx := ordered_affine_norm A B K hK m hm1 hm
    have ha := mul_le_mul hA (hjets m hm) (N_nonneg _) (by positivity : 0 ≤ L*r)
    have hb := mul_le_mul hB hpred (N_nonneg _) hL
    have hmc : (m : ℝ) ≤ 6 := by exact_mod_cast hm
    have hb' := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg m : (0:ℝ) ≤ m)
    have hn : 0 ≤ L * (C * (r * (r⁻¹)^m) * E) := by positivity
    have hlast := mul_le_mul_of_nonneg_right hmc hn
    nlinarith [ha, hb', hlast]
theorem scalar_row_smooth (a b : ℂ) (K : ℝ → Mat)
    (hK : ∀ p q : Fin 24, ContDiffAt ℝ 6 (fun t : ℝ => K t p q) 0) :
    ∀ p q : Fin 24, ContDiffAt ℝ 6
      (fun t : ℝ => ((a + (t : ℂ)*b) • K t) p q) 0 := by
  intro p q
  exact (contDiffAt_const.add ((GmAffineScalar192.cast_cd 6 0).mul contDiffAt_const)).mul (hK p q)

theorem scalar_row_norm (a b : ℂ) (K : ℝ → Mat)
    (hK : ∀ p q : Fin 24, ContDiffAt ℝ 6 (fun t : ℝ => K t p q) 0)
    (m : ℕ) (hm : 1 ≤ m) (hm6 : m ≤ 6) :
    N (J m (fun t => (a + (t : ℂ)*b) • K t)) ≤
      ‖a‖ * N (J m K) + (m : ℝ) * ‖b‖ * N (J (m-1) K) := by
  have he : J m (fun t => (a + (t : ℂ)*b) • K t) =
      a • J m K + (m : ℂ) • (b • J (m-1) K) := by
    ext p q
    simpa only [J, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_zero, zero_mul, add_zero, mul_assoc] using
      GmAffineScalar192.affine_sixjet (fun t => K t p q) a b 0 (hK p q) m hm hm6
  rw [he]
  apply (N_add _ _).trans
  simp only [N_smul]
  simp only [Complex.norm_natCast]
  exact le_of_eq (by ring)
end GmActualFiveRows211
