import Imports467
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Basic
set_option autoImplicit false
noncomputable section
namespace KWMollify512
open KWCoordinateLaplacian KWRLap453 KWEJoin467
open scoped ContDiff

theorem exp_sub_le (a b : ℝ) : Real.exp a - Real.exp b ≤ Real.exp a * (a-b) := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (b-a)) (Real.exp_pos a).le
  rw [← Real.exp_add] at h
  have hab : a + (b-a) = b := by ring
  rw [hab] at h
  nlinarith

theorem exp_error (v w B eta : ℝ) (he : 0 ≤ eta) (he1 : eta ≤ 1)
    (hv : |v| ≤ B-1) (hw : |w-v| ≤ eta) :
    |Real.exp (-2*w)-Real.exp (-2*v)| ≤ 2 * Real.exp (2*B) * eta := by
  have hv' := abs_le.mp hv
  have hw' := abs_le.mp hw
  have ha : -2*w ≤ 2*B := by linarith
  have hb : -2*v ≤ 2*B := by linarith
  have hab : -2*w-(-2*v) ≤ 2*eta := by linarith
  have hba : -2*v-(-2*w) ≤ 2*eta := by linarith
  have h1 := (exp_sub_le (-2*w) (-2*v)).trans
    (mul_le_mul_of_nonneg_left hab (Real.exp_pos _).le)
  have h2 := (exp_sub_le (-2*v) (-2*w)).trans
    (mul_le_mul_of_nonneg_left hba (Real.exp_pos _).le)
  have h3 := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ha) (by positivity : 0 ≤ 2*eta)
  have h4 := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hb) (by positivity : 0 ≤ 2*eta)
  apply abs_le.mpr
  constructor <;> nlinarith

theorem residual_transfer_of_lap (v w : Point → ℝ) (x : Point) (eta B Qmax : ℝ)
    (he : 0 ≤ eta) (he1 : eta ≤ 1) (hq : |coefficient x| ≤ Qmax)
    (hv : |v x| ≤ B-1) (hw : |w x-v x| ≤ eta)
    (hlap : |classicalLap w x-classicalLap v x| ≤ 3*eta) :
    |residual w x-residual v x| ≤ (3+2*Qmax*Real.exp (2*B))*eta := by
  have hQ : 0 ≤ Qmax := (abs_nonneg _).trans hq
  have hex := exp_error (v x) (w x) B eta he he1 hv hw
  have hprod := mul_le_mul hq hex (abs_nonneg _) hQ
  have hid : residual w x-residual v x =
      (classicalLap w x-classicalLap v x) +
      coefficient x*(Real.exp (-2*w x)-Real.exp (-2*v x)) := by
    unfold KWEJoin467.residual
    ring
  rw [hid]
  calc
    _ ≤ |classicalLap w x-classicalLap v x| +
        |coefficient x*(Real.exp (-2*w x)-Real.exp (-2*v x))| := abs_add _ _
    _ ≤ 3*eta + Qmax*(2*Real.exp (2*B)*eta) := by
      rw [abs_mul]
      exact add_le_add hlap hprod
    _ = _ := by ring

noncomputable def C2Approximation : Prop :=
  ∀ (U K : Set Point) (v : Point → ℝ), IsOpen U → IsCompact K → K ⊆ U →
    ContDiffOn ℝ 2 v U → ∀ eta : ℝ, 0 < eta →
    ∃ w : Point → ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) w ∧
      ∀ x ∈ K, ∀ j : ℕ, j ≤ 2 →
        ‖iteratedFDeriv ℝ j w x - iteratedFDeriv ℝ j v x‖ ≤ eta

theorem approximation_iff_body : C2Approximation ↔
  (∀ (U K : Set Point) (v : Point → ℝ), IsOpen U → IsCompact K → K ⊆ U →
    ContDiffOn ℝ 2 v U → ∀ eta : ℝ, 0 < eta →
    ∃ w : Point → ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) w ∧
      ∀ x ∈ K, ∀ j : ℕ, j ≤ 2 →
        ‖iteratedFDeriv ℝ j w x - iteratedFDeriv ℝ j v x‖ ≤ eta) := Iff.rfl

theorem smooth_self_approximation (v : Point → ℝ)
    (hv : ContDiff ℝ (∞ : WithTop ℕ∞) v) (K : Set Point) (eta : ℝ) (he : 0 < eta) :
    ∃ w : Point → ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) w ∧
      ∀ x ∈ K, ∀ j : ℕ, j ≤ 2 →
        ‖iteratedFDeriv ℝ j w x - iteratedFDeriv ℝ j v x‖ ≤ eta := by
  exact ⟨v, hv, fun _ _ _ _ => by simpa using he.le⟩

end KWMollify512
