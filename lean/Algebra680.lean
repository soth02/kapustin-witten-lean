import Statements680
set_option autoImplicit false
noncomputable section
namespace KWHBarL1b680
open KWCoordinateLaplacian KWTargetApproximation KWScalarEnd124

theorem q_eq (d : Data) (p : Point) :
    q d p = ((p.1 - d.a)^2 + p.2.1^2) * ((p.1 + d.a)^2 + p.2.1^2) := by
  simp [q, roots, KWPhysicalJetGeometry.planarPotential, Fin.prod_univ_two]

theorem q_potential (d : Data) (p : Point) :
    q d p = KWPolynomialKWReconstruction.potential (roots d) p := rfl

theorem q_nonneg (d : Data) (p : Point) : 0 ≤ q d p := by
  rw [q_eq]
  positivity

theorem q_bounds (d : Data) (p : Point) :
    (rho2 p - d.a^2)^2 ≤ q d p ∧ q d p ≤ (rho2 p + d.a^2)^2 := by
  rw [q_eq]
  dsimp [rho2]
  constructor
  · nlinarith [sq_nonneg (d.a * p.2.1)]
  · nlinarith [sq_nonneg (d.a * p.1)]

theorem horizontal_exp (s A G Q : ℝ) (hs : 0 < s) (hA : 0 ≤ A)
    (hsmall : 2 * A ≤ s) (hG : 0 ≤ G) (hbig : 2 * A ≤ G * s)
    (hQ : (s-A)^2 ≤ Q ∧ Q ≤ (s+A)^2) :
    Q * Real.exp (-2*G) ≤ s^2 ∧ s^2 ≤ Q * Real.exp (2*G) := by
  have he := Real.add_one_le_exp G
  have ep := Real.exp_pos G
  have hp : s + A ≤ Real.exp G * s := by
    nlinarith [mul_le_mul_of_nonneg_right he hs.le]
  have hm : s ≤ Real.exp G * (s-A) := by
    have ht : 0 ≤ G * (s - 2*A) := mul_nonneg hG (by linarith)
    have hh := mul_le_mul_of_nonneg_right he (show 0 ≤ s-A by linarith)
    nlinarith
  have hp2 := mul_self_le_mul_self (show 0 ≤ s+A by linarith) hp
  have hm2 := mul_self_le_mul_self hs.le hm
  have hexp : Real.exp (2*G) = Real.exp G ^ 2 := by
    rw [two_mul, Real.exp_add, pow_two]
  have hplus : Q ≤ s^2 * Real.exp (2*G) := by
    rw [hexp]
    nlinarith [hQ.2]
  have hminus : s^2 ≤ Q * Real.exp (2*G) := by
    rw [hexp]
    have hh := mul_le_mul_of_nonneg_right hQ.1 (sq_nonneg (Real.exp G))
    nlinarith
  refine ⟨?_, hminus⟩
  have hh := mul_le_mul_of_nonneg_right hplus (Real.exp_pos (-2*G)).le
  have hcancel : Real.exp (2*G) * Real.exp (-2*G) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  calc
    Q * Real.exp (-2*G) ≤ (s^2 * Real.exp (2*G)) * Real.exp (-2*G) := hh
    _ = s^2 := by rw [mul_assoc, hcancel, mul_one]

theorem radial_bounds (a C r : ℝ) (ha : 0 < a) (hC : 4*a ≤ C)
    (hr : 4*a ≤ r) :
    0 < r ∧ 16*a^2 ≤ r^2 ∧ 13*a^2 ≤ (C/r-3*a^2/r^2)*r^2 := by
  have hr0 : 0 < r := by linarith
  have hrr : 16*a^2 ≤ r^2 := by nlinarith
  have hCr : 16*a^2 ≤ C*r := by
    nlinarith [mul_le_mul hC hr (by positivity : 0 ≤ 4*a) (by linarith : 0 ≤ C)]
  have he : (C/r-3*a^2/r^2)*r^2 = C*r-3*a^2 := by
    field_simp
    <;> ring
  exact ⟨hr0,hrr,by rw [he]; linarith⟩

theorem vertical_algebra (A s y r F Q G : ℝ)
    (hA : 0 ≤ A) (hs : 0 ≤ s) (hy : 0 < y) (hr : 0 < r)
    (hrsq : r^2 = s+y^2) (ha : 16*A ≤ r^2) (hv : r^2 ≤ 2*y^2)
    (hF : F = y*(s+4*y^2/3)) (hQ0 : 0 ≤ Q)
    (hQ : (s-A)^2 ≤ Q ∧ Q ≤ (s+A)^2) (hG : 0 ≤ G) :
    -6*A/r^4 + (Q*Real.exp (-2*G)-s^2)/F^2 ≤ 0 ∧
    0 ≤ 6*A/r^4 + (Q*Real.exp (2*G)-s^2)/F^2 := by
  have hF0 : 0 < F := by rw [hF]; positivity
  have hf : y*r^2 ≤ F := by rw [hF]; nlinarith [sq_nonneg y]
  have hf2 := mul_self_le_mul_self (show 0 ≤ y*r^2 by positivity) hf
  have hup : Q*Real.exp (-2*G) ≤ Q := by
    have he : Real.exp (-2*G) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left he hQ0]
  have hdn : Q ≤ Q*Real.exp (2*G) := by
    have he : 1 ≤ Real.exp (2*G) := Real.one_le_exp_iff.mpr (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left he hQ0]
  have hcoeff : 2*s+A ≤ 6*y^2 := by nlinarith
  have hnum : (2*A*s+A^2)*r^4 ≤ 6*A*F^2 := by
    have h1 := mul_le_mul_of_nonneg_left hcoeff hA
    have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg hr.le 4)
    have h3 := mul_le_mul_of_nonneg_left hf2 (show 0 ≤ 6*A by positivity)
    nlinarith only [h2,h3]
  have hlo : (2*A*s)*r^4 ≤ 6*A*F^2 := by
    nlinarith [mul_nonneg (sq_nonneg A) (pow_nonneg hr.le 4)]
  constructor
  · have hnum2 : (Q*Real.exp (-2*G)-s^2)*r^4 ≤ 6*A*F^2 := by
      have h1 : Q*Real.exp (-2*G)-s^2 ≤ 2*A*s+A^2 := by nlinarith [hQ.2]
      exact (mul_le_mul_of_nonneg_right h1 (pow_nonneg hr.le 4)).trans hnum
    have hh := (div_le_div_iff₀ (sq_pos_of_pos hF0) (pow_pos hr 4)).2 hnum2
    simp only [neg_mul, neg_div] at *
    linarith
  · have hnum2 : (-2*A*s)*r^4 ≤ (Q*Real.exp (2*G)-s^2)*r^4 := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr.le 4)
      nlinarith [hQ.1, sq_nonneg A]
    have hh : -6*A/r^4 ≤ (Q*Real.exp (2*G)-s^2)/F^2 := by
      apply (div_le_div_iff₀ (pow_pos hr 4) (sq_pos_of_pos hF0)).2
      nlinarith
    simp only [neg_mul, neg_div] at *
    linarith
end KWHBarL1b680
