import P8TruncationBounds
import WeakCliffordAlgebra

noncomputable section
namespace KWP8EnergyAlgebra
open KWP8Truncation KWWeakClifford
open scoped InnerProductSpace

/-- Literal weak derivative of the cutoff vector test. -/
def phiJet (L η : ℝ) (a : Fin 4 → ℝ) (u : E) (J : Fin 4 → E) (i : Fin 4) : E :=
  (2 * η * a i) • G L u + η^2 • dG L u (J i)

/-- Literal weak derivative of the scalar Sobolev test. -/
def psiJet (L η : ℝ) (a : Fin 4 → ℝ) (u : E) (J : Fin 4 → E) (i : Fin 4) : ℝ :=
  a i * H L u + η * dH L u (J i)

theorem three_term_young (x y z : ℝ) :
    2*x*y + 2*y*z + 7*x*z ≤ x^2/2 + 5*y^2 + 50*z^2 := by
  nlinarith [sq_nonneg (x-2*y-7*z), sq_nonneg (3*y-8*z), sq_nonneg z]

theorem phi_axis_norm (L : ℝ) (hL : 0 < L) (η a : ℝ) (u J : E) :
    ‖(2*η*a) • G L u + η^2 • dG L u J‖ ≤
      2*|η| *|a| *theta L u*‖u‖ + 7*η^2*theta L u*‖J‖ := by
  calc
    _ ≤ ‖(2*η*a) • G L u‖ + ‖η^2 • dG L u J‖ := norm_add_le _ _
    _ = 2*|η| *|a| *(theta L u*‖u‖) + η^2*‖dG L u J‖ := by
      norm_num only [norm_smul, Real.norm_eq_abs, abs_mul, abs_sq, G_norm, abs_of_nonneg
        (by norm_num : (0 : ℝ) ≤ 2)]
    _ ≤ 2*|η| *|a| *(theta L u*‖u‖) + η^2*(7*theta L u*‖J‖) := by
      exact add_le_add_left (mul_le_mul_of_nonneg_left (dG_weighted_bound L hL u J)
        (sq_nonneg η)) _
    _ = _ := by ring

theorem phi_axis_lower (L η a : ℝ) (u J : E) :
    η^2*theta L u*‖J‖^2 - 2*|η| *|a| *theta L u*‖u‖*‖J‖ ≤
      ⟪J, (2*η*a) • G L u + η^2 • dG L u J⟫_ℝ := by
  have hcross : |(2*η*a)*⟪J,G L u⟫_ℝ| ≤ 2*|η| *|a| *theta L u*‖u‖*‖J‖ := by
    calc
      _ = (2*|η| *|a|)*|⟪J,G L u⟫_ℝ| := by
        simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ (2*|η| *|a|)*(‖J‖*‖G L u‖) := by
        exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm J (G L u)) (by positivity)
      _ = _ := by rw [G_norm]; ring
  have hc := (abs_le.1 hcross).1
  have hp := mul_le_mul_of_nonneg_left (dG_coercive L u J) (sq_nonneg η)
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  nlinarith

theorem force_axis_upper (L : ℝ) (hL : 0 < L) (η a : ℝ) (u J : E)
    (F : EuclideanRows) (i : Fin 4) :
    ⟪F,symbolAction i (fieldPack ((2*η*a) • G L u + η^2 • dG L u J))⟫_ℝ ≤
      2*|η| *|a| *theta L u*‖u‖*‖F‖ + 7*η^2*theta L u*‖J‖*‖F‖ := by
  calc
    _ ≤ ‖F‖*‖symbolAction i (fieldPack ((2*η*a) • G L u + η^2 • dG L u J))‖ :=
      real_inner_le_norm _ _
    _ = ‖F‖*‖(2*η*a) • G L u + η^2 • dG L u J‖ := by
      rw [symbolAction_norm, fieldPack_norm]
    _ ≤ ‖F‖*(2*|η| *|a| *theta L u*‖u‖ + 7*η^2*theta L u*‖J‖) :=
      mul_le_mul_of_nonneg_left (phi_axis_norm L hL η a u J) (norm_nonneg F)
    _ = _ := by ring

theorem axis_energy_lower (L : ℝ) (hL : 0 < L) (η a : ℝ) (u J : E)
    (F : EuclideanRows) (i : Fin 4) :
    (1/2:ℝ)*η^2*theta L u*‖J‖^2 - 5*theta L u*‖u‖^2*a^2 -
      50*η^2*theta L u*‖F‖^2 ≤
    ⟪J,(2*η*a) • G L u + η^2 • dG L u J⟫_ℝ -
      ⟪F,symbolAction i (fieldPack ((2*η*a) • G L u + η^2 • dG L u J))⟫_ℝ := by
  have hleft := phi_axis_lower L η a u J
  have hright := force_axis_upper L hL η a u J F i
  have hy := mul_le_mul_of_nonneg_left
    (three_term_young (|η| *‖J‖) (|a| *‖u‖) (|η| *‖F‖)) (theta_nonneg L u)
  simp only [mul_pow, sq_abs] at hy
  ring_nf at hy
  simp only [sq_abs] at hy
  nlinarith

/-- Actual symbol output and field packing are retained in the energy estimate. -/
theorem energy_lower (L : ℝ) (hL : 0 < L) (η : ℝ) (a : Fin 4 → ℝ)
    (u : E) (J : Fin 4 → E) (F : EuclideanRows) :
    (1/2:ℝ)*η^2*theta L u*(∑ i : Fin 4, ‖J i‖^2) -
      5*theta L u*‖u‖^2*(∑ i : Fin 4, (a i)^2) - 200*η^2*theta L u*‖F‖^2 ≤
    (∑ i : Fin 4, ⟪J i,phiJet L η a u J i⟫_ℝ) -
      ⟪F,principalVec (phiJet L η a u J)⟫_ℝ := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => axis_energy_lower L hL η (a i) u (J i) F i)
  convert h using 1
  · simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  · simp only [Finset.sum_sub_distrib, principalVec, inner_sum, phiJet]

theorem psi_axis_bound (L : ℝ) (hL : 0 < L) (η a : ℝ) (u J : E) :
    (a*H L u + η*dH L u J)^2 ≤
      2*theta L u*‖u‖^2*a^2 + 32*η^2*theta L u*‖J‖^2 := by
  have hh := H_sq L hL u
  have hd := dH_weighted_sq_bound L hL u J
  rw [Real.norm_eq_abs, sq_abs] at hd
  have he := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 2 * η^2)
  have hhs := congrArg (fun q : ℝ => 2 * a^2 * q) hh
  nlinarith [sq_nonneg (a*H L u - η*dH L u J)]

theorem psi_gradient_bound (L : ℝ) (hL : 0 < L) (η : ℝ) (a : Fin 4 → ℝ)
    (u : E) (J : Fin 4 → E) :
    (∑ i : Fin 4, psiJet L η a u J i ^ 2) ≤
      2*theta L u*‖u‖^2*(∑ i : Fin 4, (a i)^2) +
      32*η^2*theta L u*(∑ i : Fin 4, ‖J i‖^2) := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => psi_axis_bound L hL η (a i) u (J i))
  simpa only [psiJet, Finset.sum_add_distrib, ← Finset.mul_sum] using h

end KWP8EnergyAlgebra
