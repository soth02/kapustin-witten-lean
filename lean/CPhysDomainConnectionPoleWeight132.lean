import CPhysDomainAngularPoleBound123
import CPhysDomainPoleJetBound122

set_option autoImplicit false
open scoped BigOperators Matrix
namespace CPhysDomainConnectionPoleWeight132
open KWCPhys363

theorem square_add_le (x y : C24) : square (x + y) ≤ 2 * square x + 2 * square y := by
  have hk : ∀ k : Fin 24, ‖x k + y k‖ ^ 2 ≤ 2 * ‖x k‖ ^ 2 + 2 * ‖y k‖ ^ 2 := by
    intro k
    have ht := norm_add_le (x k) (y k)
    have hz := norm_nonneg (x k + y k)
    nlinarith [sq_nonneg (‖x k‖ - ‖y k‖), norm_nonneg (x k), norm_nonneg (y k)]
  calc
    square (x + y) ≤ ∑ k : Fin 24, (2 * ‖x k‖ ^ 2 + 2 * ‖y k‖ ^ 2) :=
      Finset.sum_le_sum fun k _ => hk k
    _ = 2 * square x + 2 * square y := by
      simp only [square, Finset.sum_add_distrib, Finset.mul_sum]

theorem square_real_smul (b : ℝ) (w : C24) :
    square ((b : ℂ) • w) = b ^ 2 * square w := by
  simp only [square, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs, Finset.mul_sum]

/-- Coordinate regrouping for the literal block matrix; no analytic premise. -/
noncomputable def e : Fin 8 × Fin 3 ≃ Fin 24 where
  toFun x := ⟨3 * x.1.val + x.2.val, by omega⟩
  invFun k := (slot k, fibre k)
  left_inv x := by
    rcases x with ⟨a, f⟩
    ext <;> simp [slot, fibre] <;> omega
  right_inv k := by
    ext; simp [slot, fibre]; omega

theorem slot_e (a : Fin 8) (f : Fin 3) : slot (e (a, f)) = a := by
  ext; simp [e, slot]; omega
theorem fibre_e (a : Fin 8) (f : Fin 3) : fibre (e (a, f)) = f := by
  ext; simp [e, fibre]
theorem mv_kr_e (B : Mat8) (D : Mat3) (u : C24) (a : Fin 8) (f : Fin 3) :
    mv (kr B D) u (e (a, f)) = ∑ b : Fin 8, ∑ g : Fin 3,
      ((B a b * D f g : ℝ) : ℂ) * u (e (b, g)) := by
  unfold mv
  rw [← e.sum_comp, Fintype.sum_prod_type]
  simp only [kr, slot_e, fibre_e]
theorem square_e (v : C24) : square v = ∑ a : Fin 8, ∑ f : Fin 3, ‖v (e (a, f))‖ ^ 2 := by
  unfold square
  rw [← e.sum_comp, Fintype.sum_prod_type]
theorem mv_L_e (u : C24) (a : Fin 8) (f : Fin 3) :
    mv L u (e (a, f)) = ∑ g : Fin 3, ((adT f g : ℝ) : ℂ) * u (e (a, g)) := by
  rw [L, mv_kr_e, Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [Matrix.one_apply, Ne.symm hb]
  · simp
theorem square_L_le (u : C24) : square (mv L u) ≤ square u := by
  rw [square_e, square_e]
  refine Finset.sum_le_sum fun a _ => ?_
  simp only [mv_L_e, Fin.sum_univ_three, adT]
  simp
  have h := fun f : Fin 3 => sq_nonneg ‖u (e (a, f))‖
  linarith [h 0]
theorem square_nonneg (u : C24) : 0 ≤ square u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Both boundary faces are included in this purely scalar estimate. -/
theorem a_square_le (h : ℝ) (hh : h ∈ Set.Icc (0 : ℝ) 1) :
    a h ^ 2 ≤ 4 * p h := by
  have hp : 0 ≤ p h := by unfold p; nlinarith [hh.1, hh.2]
  have hp1 : p h ≤ 1 := by unfold p; nlinarith [sq_nonneg h]
  have hq : 1 ≤ q h := by unfold q; nlinarith [sq_nonneg h]
  have hq0 : 0 < q h := by linarith
  have ha0 : a h ≤ 0 := by
    unfold a
    apply (div_le_iff₀ hq0).2
    nlinarith
  have ha1 : -2 * p h ≤ a h := by
    unfold a
    apply (le_div_iff₀ hq0).2
    nlinarith [mul_nonneg hp (sub_nonneg.mpr hq)]
  have ha_plus : 0 ≤ a h + 2 * p h := by linarith
  have ha_neg : 0 ≤ -a h := by linarith
  nlinarith [mul_nonneg ha_plus ha_neg,
    mul_nonneg hp (sub_nonneg.mpr hp1)]

theorem domain_connection_angular_pole_bound
    (n : ℤ) (g : KWCPhys363.P) (hg : KWCPhys363.Dn n g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, h ∈ Set.Ioo (0 : ℝ) 1 →
      KWCPhys363.square
          (KWCPhys363.angular n g h +
            (KWCPhys363.a h : ℂ) • KWCPhys363.mv KWCPhys363.L (KWCPhys363.extend g h)) ≤
        C * KWCPhys363.p h := by
  obtain ⟨CA, hCA, hA⟩ := CPhysDomainAngularPoleBound123.domain_angular_pole_bound n g hg
  obtain ⟨CJ, hCJ, hJ⟩ := CPhysDomainPoleJetBound122.domain_pole_jet_bound n g hg
  refine ⟨2 * CA + 8 * CJ, by positivity, fun h hh => ?_⟩
  have he : square (mv L (extend g h)) ≤ CJ :=
    (square_L_le _).trans (hJ h hh).1
  have hc : square ((a h : ℂ) • mv L (extend g h)) ≤ 4 * p h * CJ := by
    rw [square_real_smul]
    calc
      _ ≤ a h ^ 2 * CJ := mul_le_mul_of_nonneg_left he (sq_nonneg _)
      _ ≤ (4 * p h) * CJ := mul_le_mul_of_nonneg_right
        (a_square_le h ⟨le_of_lt hh.1, le_of_lt hh.2⟩) hCJ
  have hs := square_add_le (angular n g h) ((a h : ℂ) • mv L (extend g h))
  have ha := hA h ⟨hh.1, le_of_lt hh.2⟩
  nlinarith

end CPhysDomainConnectionPoleWeight132
