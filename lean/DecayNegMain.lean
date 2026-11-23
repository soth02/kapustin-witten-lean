import Rate
import Eliminate
import Witness

set_option autoImplicit false
set_option relaxedAutoImplicit false
open Set MeasureTheory
namespace KWDecayNeg
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Exact frozen negative-equatorial-branch estimate. No endpoint trace is assumed. -/
theorem square_root_decay (lam delta G M : ℝ) (v g : ℝ → E)
    (hlam : lam < -(1 / 2 : ℝ)) (hdelta : 0 < delta) (hG : 0 ≤ G)
    (hv : Equation lam delta v g) (hg : ContinuousOn g (Ioc 0 delta))
    (hgb : SquareBound delta (G ^ 2) g) (hvb : SquareBound delta M v) :
    ∀ b ∈ Ioc 0 delta, ‖v b‖ ≤ G / Real.sqrt (1 - 2 * lam) * Real.sqrt b := by
  intro b hb
  have hD : 0 < 1 - 2 * lam := by linarith
  have h := eliminate_homogeneous hlam hb (equation_continuous hv) hvb
    (H := Real.sqrt (b ^ (1 - 2 * lam) / (1 - 2 * lam)) * G)
    (fun a ha => cutoff_uniform hlam ha.1 ha.2 hb.2 hG hv hg hgb)
  have he : Real.sqrt (b ^ (1 - 2 * lam) / (1 - 2 * lam)) * G =
      b ^ (-lam) * (G / Real.sqrt (1 - 2 * lam) * Real.sqrt b) := by
    rw [rate_factor hb.1 hD]
    ring
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hb.1.le _), he] at h
  exact (mul_le_mul_left (Real.rpow_pos_of_pos hb.1 (-lam))).mp h

theorem witness_satisfies_all :
    (-1 : ℝ) < -(1 / 2 : ℝ) ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) ≤ 3 ∧
    Equation (-1) 1 witnessV witnessG ∧ ContinuousOn witnessG (Ioc 0 1) ∧
    SquareBound 1 ((3 : ℝ) ^ 2) witnessG ∧ SquareBound 1 1 witnessV := by
  exact ⟨by norm_num, by norm_num, by norm_num, witness_equation,
    witnessG_continuous.continuousOn, witnessG_squareBound, witnessV_squareBound⟩

theorem witness_consumes_decay :
    ∀ b ∈ Ioc (0 : ℝ) 1, ‖witnessV b‖ ≤ 3 / Real.sqrt 3 * Real.sqrt b := by
  have h := square_root_decay (-1) 1 3 1 witnessV witnessG
    (by norm_num) (by norm_num) (by norm_num) witness_equation
    witnessG_continuous.continuousOn witnessG_squareBound witnessV_squareBound
  norm_num at h ⊢
  exact h

end KWDecayNeg
