import P4ForceAlgebra
import ScalarEnergySobolev

noncomputable section
namespace KWP4ForceAbsorption
open KWP4Truncation KWWeakClifford KWScalarWeakSobolev
open MeasureTheory Filter
open scoped ENNReal

variable {α : Type*} [MeasurableSpace α]

/-- Hölder for the same field U and the actual scalar truncation test.
This holds for an arbitrary measure; no finite-measure assumption is used. -/
theorem same_field_holder (μ : Measure α) (U : α → E) (ψ : α → ℝ)
    (hU : MemLp U 4 μ) (hψ : MemLp ψ 4 μ) :
    Integrable (fun p => ‖U p‖^2 * ψ p^2) μ ∧
    (∫ p, ‖U p‖^2 * ψ p^2 ∂μ) ≤
      (eLpNorm U 4 μ).toReal^2 * (eLpNorm ψ 4 μ).toReal^2 := by
  letI : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [show (4:ℝ≥0∞)=2*2 by norm_num, ENNReal.mul_inv, ← add_mul,
      ENNReal.inv_two_add_inv_two, one_mul] <;> norm_num⟩
  have hp : MemLp (fun p => ‖U p‖ * ψ p) 2 μ := hψ.mul' hU.norm
  have hint : Integrable (fun p => ‖U p‖^2 * ψ p^2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs, mul_pow] using hp.integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)
  refine ⟨hint, ?_⟩
  have hb := eLpNorm_smul_le_mul_eLpNorm (p:=4) (q:=4) (r:=2)
    hψ.aestronglyMeasurable hU.norm.aestronglyMeasurable
  simp only [Pi.smul_apply, smul_eq_mul, eLpNorm_norm] at hb
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top hU.2.ne hψ.2.ne) hb
  rw [ENNReal.toReal_mul] at ht
  have hs := (sq_le_sq₀ ENNReal.toReal_nonneg
    (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)).2 ht
  change (eLpNorm (fun p => ‖U p‖ * ψ p) 2 μ).toReal^2 ≤
    ((eLpNorm U 4 μ).toReal * (eLpNorm ψ 4 μ).toReal)^2 at hs
  rw [l2_sq_integral μ (fun p => ‖U p‖ * ψ p) hp] at hs
  simpa only [mul_pow] using hs

/-- The force term is absorbed through the same U; its cubic and linear
remainders retain their explicit compact-domain integrals. -/
theorem truncated_force_integral (μ : Measure α) (L : ℝ) (hL : 0 < L)
    (κ M T : ℝ) (η : α → ℝ) (U : α → E) (F : α → EuclideanRows)
    (hU : MemLp U 4 μ) (hψ : MemLp (fun p => η p * H L (U p)) 4 μ)
    (hF : ∀ᵐ p ∂μ, ‖F p‖ ≤ κ*‖U p‖^2 + M*‖U p‖ + T)
    (hforce : Integrable (fun p => η p^2 * theta L (U p) * ‖F p‖^2) μ)
    (hfour : Integrable (fun p => η p^2 * ‖U p‖^4) μ)
    (htwo : Integrable (fun p => η p^2 * ‖U p‖^2) μ) :
    (∫ p, η p^2 * theta L (U p) * ‖F p‖^2 ∂μ) ≤
      3*κ^2*(eLpNorm U 4 μ).toReal^2*
        (eLpNorm (fun p => η p * H L (U p)) 4 μ).toReal^2 +
      3*M^2*(∫ p, η p^2 * ‖U p‖^4 ∂μ) +
      3*T^2*(∫ p, η p^2 * ‖U p‖^2 ∂μ) := by
  have hh := same_field_holder μ U (fun p => η p * H L (U p)) hU hψ
  dsimp only at hh
  have hi := integral_mono_ae hforce
    (((hh.1.const_mul (3*κ^2)).add (hfour.const_mul (3*M^2))).add (htwo.const_mul (3*T^2)))
    (hF.mono fun p hp => by
      simpa only [mul_assoc] using truncated_force_pointwise L hL κ M T (η p) (U p) (F p) hp)
  simp only [Pi.add_apply] at hi
  have he1 := integral_add ((hh.1.const_mul (3*κ^2)).add (hfour.const_mul (3*M^2)))
    (htwo.const_mul (3*T^2))
  have he2 := integral_add (hh.1.const_mul (3*κ^2)) (hfour.const_mul (3*M^2))
  simp only [Pi.add_apply] at he1 he2
  rw [he2, integral_const_mul, integral_const_mul, integral_const_mul] at he1
  rw [he1] at hi
  have hb := mul_le_mul_of_nonneg_left hh.2 (by positivity : 0 ≤ 3*κ^2)
  nlinarith only [hi, hb]

end KWP4ForceAbsorption
