import ISpecHilbert722
set_option autoImplicit false
noncomputable section
namespace KWKerRealISpecOmegaBound722
open KWKerRealSourceBindCore717 KWKerRealRadialBind718
open MeasureTheory Filter
open scoped RealInnerProductSpace

theorem gamma1_norm (v : V) : ‖gamma1 v‖ = ‖v‖ := by
  have h := gamma1_skew v (gamma1 v)
  rw [gamma1_sq, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (gamma1 v), norm_nonneg v]

theorem gamma2_norm (v : V) : ‖gamma2 v‖ = ‖v‖ := by
  have h := gamma2_skew v (gamma2 v)
  rw [gamma2_sq, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (gamma2 v), norm_nonneg v]

theorem rho1_norm_sq (v : V) : ‖rho1 v‖ ^ 2 = ‖v‖ ^ 2 := by
  simp [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fintype.sum_prod_type,
    Fin.sum_univ_succ, rho1]
  <;> ring

theorem rho2_norm_sq (v : V) : ‖rho2 v‖ ^ 2 = ‖v‖ ^ 2 := by
  simp [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fintype.sum_prod_type,
    Fin.sum_univ_succ, rho2]
  <;> ring

theorem rho3_norm_sq (v : V) : ‖rho3 v‖ ^ 2 = ‖v‖ ^ 2 := by
  simp [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fintype.sum_prod_type,
    Fin.sum_univ_succ, rho3]
  <;> ring

theorem frame_inv_norm_sq (q : Space) (v : V) :
    ‖frame (-1) q v‖ ^ 2 = (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2) * ‖v‖ ^ 2 := by
  have h := frame_transpose q (frame (-1) q v) v
  rw [frame_inverse_numerator', real_inner_smul_left,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact h.symm

theorem Uinv_preserves_norm (p : Sphere) (v : V) : ‖Uinv p v‖ = ‖v‖ := by
  have h := U_preserves_norm p (Uinv p v)
  rw [U_Uinv] at h
  exact h.symm

theorem diagonalAd_norm_sq_identity (a : Space) (v : V) :
    ‖diagonalAd a v‖ ^ 2 = 4 * (‖a‖ ^ 2 * ‖v‖ ^ 2 -
      ∑ k : Fin 8, (a 0 * v (k,0) + a 1 * v (k,1) + a 2 * v (k,2)) ^ 2) := by
  simp [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fintype.sum_prod_type,
    Fin.sum_univ_succ, diagonalAd, taubesBracket]
  <;> ring

theorem diagonalAd_norm_sq_le (a : Space) (v : V) :
    ‖diagonalAd a v‖ ^ 2 ≤ 4 * ‖a‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [diagonalAd_norm_sq_identity]
  have hs : 0 ≤ ∑ k : Fin 8,
      (a 0 * v (k,0) + a 1 * v (k,1) + a 2 * v (k,2)) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  nlinarith

theorem scaledHiggs_sum_norm_sq (p : Sphere) :
    (∑ i : Fin 3, ‖scaledHiggs p i‖ ^ 2) ≤ (11/4 : ℝ) := by
  have hQ : Q2 p = p.val 0 ^ 2 + p.val 1 ^ 2 + (4/3 : ℝ) * p.val 2 ^ 2 := by
    have hs := sphere_squares p
    dsimp [Q2, tau]
    nlinarith
  have hn : (∑ i : Fin 3, ‖scaledHiggs p i‖ ^ 2) =
      (2 * (p.val 0 ^ 2 + p.val 1 ^ 2) ^ 2 +
        (p.val 0 ^ 2 + p.val 1 ^ 2 + 4 * p.val 2 ^ 2) ^ 2) /
          (4 * Q2 p ^ 2) := by
    simp [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_succ,
      scaledHiggs, sigma]
    field_simp [ne_of_gt (Q2_pos p)]
    <;> ring
  rw [hn]
  apply (div_le_iff₀ (by have hp := Q2_pos p; positivity : 0 < 4 * Q2 p ^ 2)).mpr
  rw [hQ]
  have hr : 0 ≤ p.val 0 ^ 2 + p.val 1 ^ 2 := by positivity
  nlinarith [sq_nonneg (p.val 0 ^ 2 + p.val 1 ^ 2),
    mul_nonneg hr (sq_nonneg (p.val 2)), sq_nonneg (p.val 2 ^ 2)]

theorem scaledHiggs_action_sum_sq (p : Sphere) (v : V) :
    (∑ i : Fin 3, ‖diagonalAd (scaledHiggs p i) v‖ ^ 2) ≤ 11 * ‖v‖ ^ 2 := by
  calc
    _ ≤ ∑ i : Fin 3, 4 * ‖scaledHiggs p i‖ ^ 2 * ‖v‖ ^ 2 :=
      Finset.sum_le_sum (fun i _ => diagonalAd_norm_sq_le _ _)
    _ = 4 * (∑ i : Fin 3, ‖scaledHiggs p i‖ ^ 2) * ‖v‖ ^ 2 := by
      simp only [Finset.sum_mul, Finset.mul_sum]
    _ ≤ 11 * ‖v‖ ^ 2 := by
      have h := mul_le_mul_of_nonneg_right (scaledHiggs_sum_norm_sq p) (sq_nonneg ‖v‖)
      nlinarith

theorem higgsAction_sum_sq (xi : Core) (p : Sphere) :
    (∑ i : Fin 3, ‖higgsAction xi p i‖ ^ 2) ≤ 11 * ‖(tau p)⁻¹ • xi.val p‖ ^ 2 :=
  scaledHiggs_action_sum_sq p _

theorem six_term_sq (v : Fin 6 → V) :
    ‖∑ i, v i‖ ^ 2 ≤ 6 * ∑ i, ‖v i‖ ^ 2 := by
  have h := norm_sum_le Finset.univ v
  calc
    _ ≤ (∑ i, ‖v i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ ≤ 6 * ∑ i, ‖v i‖ ^ 2 := by
      simpa [mul_comm] using (Finset.sum_mul_sq_le_sq_mul_sq
        Finset.univ (fun i : Fin 6 => ‖v i‖) (fun _ => (1 : ℝ)))

theorem angularOriginal_sq_bound (xi : Core) (p : Sphere) :
    ‖angularOriginal xi p‖ ^ 2 ≤
      6 * ((∑ i : Fin 3, ‖nablaS xi p i‖ ^ 2) +
        11 * ‖(tau p)⁻¹ • xi.val p‖ ^ 2) := by
  have h := six_term_sq ![nablaS xi p 2, gamma1 (nablaS xi p 0),
    gamma2 (nablaS xi p 1), rho1 (higgsAction xi p 0),
    rho2 (higgsAction xi p 1), rho3 (higgsAction xi p 2)]
  simp only [Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.sum_univ_zero, Finset.sum_empty, add_zero, gamma1_norm, gamma2_norm,
    rho1_norm_sq, rho2_norm_sq, rho3_norm_sq] at h
  have hg := higgsAction_sum_sq xi p
  simp only [Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.sum_univ_zero, Finset.sum_empty, add_zero] at hg ⊢
  change ‖higgsAction xi p 0‖ ^ 2 +
    (‖higgsAction xi p 1‖ ^ 2 + ‖higgsAction xi p 2‖ ^ 2) ≤ _ at hg
  change ‖angularOriginal xi p‖ ^ 2 ≤ 6 *
    ((‖nablaS xi p 0‖ ^ 2 + (‖nablaS xi p 1‖ ^ 2 + ‖nablaS xi p 2‖ ^ 2)) +
      11 * ‖(tau p)⁻¹ • xi.val p‖ ^ 2)
  have he : ‖angularOriginal xi p‖ ^ 2 =
      ‖nablaS xi p 2 + (gamma1 (nablaS xi p 0) + (gamma2 (nablaS xi p 1) +
        (rho1 (higgsAction xi p 0) + (rho2 (higgsAction xi p 1) +
          rho3 (higgsAction xi p 2)))))‖ ^ 2 := by
    congr 2
    unfold angularOriginal
    abel
  rw [he]
  linarith

theorem Omega_sq_bound (xi : Core) (p : Sphere) :
    ‖Omega xi p‖ ^ 2 ≤ 6 * ((∑ i : Fin 3, ‖nablaS (UinvCore xi) p i‖ ^ 2) +
      11 * ‖(tau p)⁻¹ • xi.val p‖ ^ 2) := by
  have h := angularOriginal_sq_bound (UinvCore xi) p
  have hn : ‖(tau p)⁻¹ • (UinvCore xi).val p‖ = ‖(tau p)⁻¹ • xi.val p‖ := by
    change ‖(tau p)⁻¹ • Uinv p (xi.val p)‖ = _
    rw [norm_smul, norm_smul, Uinv_preserves_norm]
  simpa only [Omega, hn] using h

theorem omegaL2_norm_sq (xi : Core) :
    ‖omegaL2 xi‖ ^ 2 = ∫ p : Sphere, ‖Omega xi p‖ ^ 2 ∂area := by
  rw [← real_inner_self_eq_norm_sq]
  exact (continuousL2_inner _ _ (Omega_continuous xi) (Omega_continuous xi)).trans
    (integral_congr_ae (Eventually.of_forall fun _ => real_inner_self_eq_norm_sq _))

theorem omega_sq_integrable (xi : Core) :
    Integrable (fun p : Sphere => ‖Omega xi p‖ ^ 2) area :=
  ((Omega_continuous xi).norm.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/- The attempted integrated pre-estimate is retained in attempts/bound-10.
It is not part of this proved prefix. No 276 bound or completed extension is
asserted here. -/

end KWKerRealISpecOmegaBound722
