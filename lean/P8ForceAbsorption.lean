import P8ForceAlgebra
import P4ForceAbsorption

noncomputable section
namespace KWP8ForceAbsorption
open KWP8Truncation KWWeakClifford KWScalarWeakSobolev
open MeasureTheory Filter
open scoped ENNReal
variable {α : Type*} [MeasurableSpace α]

/-- The force term is absorbed through the same U; its cubic and linear
remainders retain their explicit compact-domain integrals. -/
theorem truncated_force_integral (μ : Measure α) (L : ℝ) (hL : 0 < L)
    (κ M T : ℝ) (η : α → ℝ) (U : α → E) (F : α → EuclideanRows)
    (hU : MemLp U 4 μ) (hψ : MemLp (fun p => η p * H L (U p)) 4 μ)
    (hF : ∀ᵐ p ∂μ, ‖F p‖ ≤ κ*‖U p‖^2 + M*‖U p‖ + T)
    (hforce : Integrable (fun p => η p^2 * theta L (U p) * ‖F p‖^2) μ)
    (height : Integrable (fun p => η p^2 * ‖U p‖^8) μ)
    (hsix : Integrable (fun p => η p^2 * ‖U p‖^6) μ) :
    (∫ p, η p^2 * theta L (U p) * ‖F p‖^2 ∂μ) ≤
      3*κ^2*(eLpNorm U 4 μ).toReal^2*
        (eLpNorm (fun p => η p * H L (U p)) 4 μ).toReal^2 +
      3*M^2*(∫ p, η p^2 * ‖U p‖^8 ∂μ) +
      3*T^2*(∫ p, η p^2 * ‖U p‖^6 ∂μ) := by
  have hh := KWP4ForceAbsorption.same_field_holder μ U (fun p => η p * H L (U p)) hU hψ
  dsimp only at hh
  have hi := integral_mono_ae hforce
    (((hh.1.const_mul (3*κ^2)).add (height.const_mul (3*M^2))).add (hsix.const_mul (3*T^2)))
    (hF.mono fun p hp => by
      simpa only [mul_assoc] using truncated_force_pointwise L hL κ M T (η p) (U p) (F p) hp)
  simp only [Pi.add_apply] at hi
  have he1 := integral_add ((hh.1.const_mul (3*κ^2)).add (height.const_mul (3*M^2)))
    (hsix.const_mul (3*T^2))
  have he2 := integral_add (hh.1.const_mul (3*κ^2)) (height.const_mul (3*M^2))
  simp only [Pi.add_apply] at he1 he2
  rw [he2, integral_const_mul, integral_const_mul, integral_const_mul] at he1
  rw [he1] at hi
  have hb := mul_le_mul_of_nonneg_left hh.2 (by positivity : 0 ≤ 3*κ^2)
  nlinarith only [hi, hb]

end KWP8ForceAbsorption
