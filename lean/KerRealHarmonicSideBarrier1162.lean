import FiniteBoxMaximum1158
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set
open scoped ContDiff BigOperators
namespace KerRealHarmonicSideBarrier1162

def sideBarrier1162 (R Y M : ℝ) (z : Fin 3 → ℝ) : ℝ :=
  let k := Real.pi / (2*Y)
  Real.sqrt 2 * M * ((Real.cosh (k*z 0) + Real.cosh (k*z 1)) /
    Real.cosh (k*R)) * Real.cos (k*(z 2-Y/2))

theorem second_horizontal (k A B C t : ℝ) :
    deriv (deriv (fun s : ℝ => A * (Real.cosh (k*s) + B) * C)) t =
      A * (k^2 * Real.cosh (k*t)) * C := by
  have hd : deriv (fun s : ℝ => A * (Real.cosh (k*s) + B) * C) =
      fun s => A * (Real.sinh (k*s) * k) * C := by
    funext s
    simpa only [id_eq, mul_one] using ((((hasDerivAt_id s).const_mul k).cosh.add_const B).const_mul A |>.mul_const C).deriv
  rw [hd]
  have hh := ((((hasDerivAt_id t).const_mul k).sinh.mul_const k).const_mul A |>.mul_const C).deriv
  simp only [id_eq, mul_one] at hh
  convert hh using 1 <;> ring

theorem second_vertical (k A b t : ℝ) :
    deriv (deriv (fun s : ℝ => A * Real.cos (k*(s-b)))) t =
      -(k^2) * (A * Real.cos (k*(t-b))) := by
  have hd : deriv (fun s : ℝ => A * Real.cos (k*(s-b))) =
      fun s => A * (-Real.sin (k*(s-b)) * k) := by
    funext s
    simpa only [id_eq, mul_one] using ((((hasDerivAt_id s).sub_const b).const_mul k).cos.const_mul A).deriv
  rw [hd]
  have hh := (((((hasDerivAt_id t).sub_const b).const_mul k).sin.neg.mul_const k).const_mul A).deriv
  simp only [id_eq, mul_one] at hh
  convert hh using 1 <;> ring

theorem phase_bound (Y y : ℝ) (hY : 0 < Y) (hy : 0 ≤ y ∧ y ≤ Y) :
    1 ≤ Real.sqrt 2 * Real.cos ((Real.pi / (2*Y))*(y-Y/2)) := by
  let k := Real.pi / (2*Y)
  have hk : 0 ≤ k := le_of_lt (div_pos Real.pi_pos (by linarith))
  have hkY : k * Y = Real.pi / 2 := by dsimp [k]; field_simp; ring
  have ha : |k*(y-Y/2)| ≤ Real.pi/4 := by
    apply abs_le.mpr
    constructor <;> nlinarith [mul_nonneg hk hy.1, mul_le_mul_of_nonneg_left hy.2 hk]
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (k*(y-Y/2)))
    (show Real.pi / 4 ≤ Real.pi by linarith [Real.pi_pos]) ha
  rw [Real.cos_abs, Real.cos_pi_div_four] at hc
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hp := mul_le_mul_of_nonneg_left hc (Real.sqrt_nonneg 2)
  change 1 ≤ Real.sqrt 2 * Real.cos (k*(y-Y/2))
  calc
    1 = Real.sqrt 2 * (Real.sqrt 2 / 2) := by nlinarith [hs]
    _ ≤ _ := hp

theorem harmonic_side_barrier1162 (R Y M : ℝ)
    (hR : 0 < R) (hY : 0 < Y) (hM : 0 ≤ M) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (sideBarrier1162 R Y M) ∧
    (∀ z : Fin 3 → ℝ, (∑ j : Fin 3,
      deriv (deriv (fun t : ℝ => sideBarrier1162 R Y M
        (Function.update z j t))) (z j)) = 0) ∧
    (∀ z ∈ KerRealFiniteBoxMaximum1158.box R Y, 0 ≤ sideBarrier1162 R Y M z) ∧
    (∀ z ∈ KerRealFiniteBoxMaximum1158.box R Y,
      (z 0 = -R ∨ z 0 = R ∨ z 1 = -R ∨ z 1 = R) →
      M ≤ sideBarrier1162 R Y M z) := by
  let k := Real.pi / (2*Y)
  have hden : 0 < Real.cosh (k*R) := Real.cosh_pos _
  have hsmooth : ContDiff ℝ (∞ : WithTop ℕ∞) (sideBarrier1162 R Y M) := by
    have hx (j : Fin 3) : ContDiff ℝ (∞ : WithTop ℕ∞) (fun z : Fin 3 → ℝ => k*z j) :=
      contDiff_const.mul (contDiff_apply ℝ ℝ j)
    have hv : ContDiff ℝ (∞ : WithTop ℕ∞) (fun z : Fin 3 → ℝ => k*(z 2-Y/2)) :=
      contDiff_const.mul ((contDiff_apply ℝ ℝ (2 : Fin 3)).sub contDiff_const)
    exact contDiff_const.mul (((Real.contDiff_cosh.comp (hx 0)).add
      (Real.contDiff_cosh.comp (hx 1))).div_const _) |>.mul (Real.contDiff_cos.comp hv)
  refine ⟨hsmooth, ?_, ?_, ?_⟩
  · intro z
    have h0 : (fun t : ℝ => sideBarrier1162 R Y M (Function.update z 0 t)) =
        fun t => (Real.sqrt 2*M / Real.cosh (k*R)) *
          (Real.cosh (k*t) + Real.cosh (k*z 1)) * Real.cos (k*(z 2-Y/2)) := by
      funext t; simp only [sideBarrier1162, Function.update, Fin.reduceEq, dite_true, dite_false]; dsimp only [k]; ring
    have h1 : (fun t : ℝ => sideBarrier1162 R Y M (Function.update z 1 t)) =
        fun t => (Real.sqrt 2*M / Real.cosh (k*R)) *
          (Real.cosh (k*t) + Real.cosh (k*z 0)) * Real.cos (k*(z 2-Y/2)) := by
      funext t; simp only [sideBarrier1162, Function.update, Fin.reduceEq, dite_true, dite_false]; dsimp only [k]; ring
    have h2 : (fun t : ℝ => sideBarrier1162 R Y M (Function.update z 2 t)) =
        fun t => (Real.sqrt 2*M*((Real.cosh (k*z 0)+Real.cosh (k*z 1))/Real.cosh (k*R))) *
          Real.cos (k*(t-Y/2)) := by
      funext t; simp [sideBarrier1162, k, Function.update]
    rw [Fin.sum_univ_three, h0, h1, h2, second_horizontal, second_horizontal, second_vertical]
    ring
  · intro z hz
    have hb := phase_bound Y (z 2) hY hz.2.2
    change 1 ≤ Real.sqrt 2 * Real.cos (k*(z 2-Y/2)) at hb
    have hc : 0 ≤ Real.cos (k*(z 2-Y/2)) := by
      have hs := Real.sqrt_nonneg (2 : ℝ)
      nlinarith
    exact mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hM)
      (div_nonneg (add_nonneg (Real.cosh_pos _).le (Real.cosh_pos _).le) hden.le)) hc
  · intro z hz hface
    have hb := phase_bound Y (z 2) hY hz.2.2
    have hsum : Real.cosh (k*R) ≤ Real.cosh (k*z 0) + Real.cosh (k*z 1) := by
      rcases hface with hf | hf | hf | hf
      · rw [hf, mul_neg, Real.cosh_neg]; linarith [Real.cosh_pos (k*z 1)]
      · rw [hf]; linarith [Real.cosh_pos (k*z 1)]
      · rw [hf, mul_neg, Real.cosh_neg]; linarith [Real.cosh_pos (k*z 0)]
      · rw [hf]; linarith [Real.cosh_pos (k*z 0)]
    have hratio : 1 ≤ (Real.cosh (k*z 0)+Real.cosh (k*z 1))/Real.cosh (k*R) :=
      (le_div_iff₀ hden).mpr (by simpa using hsum)
    have hp : M ≤ M * (Real.sqrt 2 * Real.cos (k*(z 2-Y/2))) := by nlinarith
    have hq : M * (Real.sqrt 2 * Real.cos (k*(z 2-Y/2))) ≤
        M * (Real.sqrt 2 * Real.cos (k*(z 2-Y/2))) *
          ((Real.cosh (k*z 0)+Real.cosh (k*z 1))/Real.cosh (k*R)) := by
      exact le_mul_of_one_le_right (by nlinarith) hratio
    unfold sideBarrier1162
    dsimp only
    change M ≤ Real.sqrt 2 * M * ((Real.cosh (k*z 0)+Real.cosh (k*z 1))/Real.cosh (k*R)) * Real.cos (k*(z 2-Y/2))
    calc
      M ≤ _ := hp.trans hq
      _ = _ := by ring
end KerRealHarmonicSideBarrier1162
