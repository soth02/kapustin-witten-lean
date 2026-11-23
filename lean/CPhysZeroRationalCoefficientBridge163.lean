import CPhysOutputHermitianSymmetries134
import CPhysHalfAngleChart144
set_option autoImplicit false
open scoped Matrix
namespace CPhysZeroRationalCoefficientBridge163
open KWCPhys363

theorem literal_R_K_half_angle (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
  let ρ : ℝ := 1 + t^2;
  let β : ℝ := 1 - t^2;
  let k : ℝ := 3*t^4 + 10*t^2 + 3;
  let h : ℝ := 2*t/ρ;
  let Vxy : Mat24 := kr Kmat0 adXf + kr Kmat1 adYf;
  let VT : Mat24 := kr Kmat2 adT;
  let Rt : Mat24 :=
    (2*t) • (((2*t) • Y - β • (X*Y)) * (k • G - (6*β^2) • L)) +
    (3*β) • (((2*t) • (1 : Mat24) - β • X) *
      (β^2 • Vxy + (ρ^2 + 12*t^2) • VT)) -
    (t*β*k) • (1 : Mat24);
  let R : Mat24 := CPhysOutputHermitianSymmetries134.R h;
  let K : Mat24 := s h • (X * R);
  (2*t*β*k) • R = Rt ∧ (2*t*ρ*k) • K = X * Rt := by
  have hc := CPhysHalfAngleChart144.half_angle_chart t ht0 ht1
  dsimp only at hc
  obtain ⟨hh0, hh1, hp, hs, hq, ha, -, -, -⟩ := hc
  intro ρ β k h Vxy VT Rt Rh Kh
  have ht : t ≠ 0 := ht0.ne'
  have hρ : ρ ≠ 0 := by show 1 + t^2 ≠ 0; positivity
  have hβ : β ≠ 0 := by
    show 1 - t^2 ≠ 0
    have : 0 < 1 - t^2 := by nlinarith
    exact this.ne'
  have hk : k ≠ 0 := by show 3*t^4 + 10*t^2 + 3 ≠ 0; positivity
  have hh' : h = 2*t/ρ := rfl
  have hs' : s h = β / ρ := hs
  have hp' : p h = β^2 / ρ^2 := hp
  have hq' : q h = k / (3 * ρ^2) := hq
  have ha' : a h = -6 * β^2 / k := ha
  have hsn : s h ≠ 0 := CPhysOutputHermitianSymmetries134.s_ne_zero h hh0 hh1
  have h1 : (2*t*β*k) • Rh = Rt := by
    simp only [Rh, Rt, Vxy, VT, CPhysOutputHermitianSymmetries134.R,
      CPhysOutputHermitianSymmetries134.B_formula h hsn,
      CPhysOutputHermitianSymmetries134.F, CPhysOutputHermitianSymmetries134.Pm,
      CPhysOutputHermitianSymmetries134.M_transpose, V0, hs', hp', hq', ha']
    simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one, smul_add, smul_sub, smul_smul]
    rw [hh']
    match_scalars <;> field_simp <;> ring
  refine ⟨h1, ?_⟩
  rw [← h1, mul_smul_comm]
  show (2*t*ρ*k) • (s h • (X * Rh)) = (2*t*β*k) • (X * Rh)
  rw [smul_smul, hs']
  congr 1
  field_simp
  ring

end CPhysZeroRationalCoefficientBridge163
