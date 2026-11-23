import KernelLocalPairing
import ActualC0Consumer
import HolderCutoffBound

/-! A single fixed constant absorbs the actual finite kernel, commutator,
quadratic and Euclidean-coordinate factors. It precedes every field-dependent
quantity and the localization radius. -/
set_option autoImplicit false
noncomputable section
namespace KWLocalC0Constants
open KWDiracKernel KWKernelLocal KWA2QuadraticAlgebra
open KWA3StaticCommutator KWA3CutoffPhysical KWA3HolderRows

def representationFactor : ℝ := Real.sqrt 24*8/kernelMass

def chosenConstant (B J : ℝ) : ℝ := representationFactor *
  (32768*B + 65536*B*‖bilinear‖ + localL65Constant*B +
    2048*(‖boundedCommutator‖*J))

theorem representationFactor_nonneg : 0 ≤ representationFactor := by
  unfold representationFactor
  exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by norm_num))
    kernel_mass_positive.le

theorem chosenConstant_nonneg (B J : ℝ) (hB : 0 ≤ B) (hJ : 0 ≤ J) :
    0 ≤ chosenConstant B J := by
  have hP := representationFactor_nonneg
  have hQ := norm_nonneg bilinear
  have hκ := norm_nonneg boundedCommutator
  have hL : 0 ≤ localL65Constant := by unfold localL65Constant; positivity
  unfold chosenConstant
  positivity

theorem collapse (B J : ℝ) (hB : 0 ≤ B) (hJ : 0 ≤ J)
    (r M K a F : ℝ) (hr : 0 < r) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (ha : 0 ≤ a) (hF : 0 ≤ F) :
    (Real.sqrt 24*8/kernelMass) *
      (16384*r*(B*(2*M*K+4*‖bilinear‖*K^2)) +
        localL65Constant*r^(1/3 : ℝ)*(B*F) +
        2048*((‖boundedCommutator‖*J/r)*a)) ≤
      chosenConstant B J*a/r +
      chosenConstant B J*r*(M*K+K^2) +
      chosenConstant B J*r^(1/3 : ℝ)*F := by
  have hP := representationFactor_nonneg
  have hQ := norm_nonneg bilinear
  have hκ := norm_nonneg boundedCommutator
  have hL : 0 ≤ localL65Constant := by unfold localL65Constant; positivity
  have h1 : representationFactor*(32768*B) ≤ chosenConstant B J := by
    unfold chosenConstant
    apply mul_le_mul_of_nonneg_left _ hP
    have hn1 : 0 ≤ 65536*B*‖bilinear‖ := by positivity
    have hn2 : 0 ≤ localL65Constant*B := by positivity
    have hn3 : 0 ≤ 2048*(‖boundedCommutator‖*J) := by positivity
    linarith
  have h2 : representationFactor*(65536*B*‖bilinear‖) ≤ chosenConstant B J := by
    unfold chosenConstant
    apply mul_le_mul_of_nonneg_left _ hP
    have hn1 : 0 ≤ 32768*B := by positivity
    have hn2 : 0 ≤ localL65Constant*B := by positivity
    have hn3 : 0 ≤ 2048*(‖boundedCommutator‖*J) := by positivity
    linarith
  have h3 : representationFactor*(localL65Constant*B) ≤ chosenConstant B J := by
    unfold chosenConstant
    apply mul_le_mul_of_nonneg_left _ hP
    have hn1 : 0 ≤ 32768*B := by positivity
    have hn2 : 0 ≤ 65536*B*‖bilinear‖ := by positivity
    have hn3 : 0 ≤ 2048*(‖boundedCommutator‖*J) := by positivity
    linarith
  have h4 : representationFactor*(2048*(‖boundedCommutator‖*J)) ≤ chosenConstant B J := by
    unfold chosenConstant
    apply mul_le_mul_of_nonneg_left _ hP
    have hn1 : 0 ≤ 32768*B := by positivity
    have hn2 : 0 ≤ 65536*B*‖bilinear‖ := by positivity
    have hn3 : 0 ≤ localL65Constant*B := by positivity
    linarith
  calc
    _ = representationFactor*(32768*B)*(r*(M*K)) +
        representationFactor*(65536*B*‖bilinear‖)*(r*K^2) +
        representationFactor*(localL65Constant*B)*(r^(1/3 : ℝ)*F) +
        representationFactor*(2048*(‖boundedCommutator‖*J))*(a/r) := by
      unfold representationFactor
      ring
    _ ≤ chosenConstant B J*(r*(M*K)) + chosenConstant B J*(r*K^2) +
        chosenConstant B J*(r^(1/3 : ℝ)*F) + chosenConstant B J*(a/r) :=
      add_le_add (add_le_add
        (add_le_add (mul_le_mul_of_nonneg_right h1 (by positivity))
          (mul_le_mul_of_nonneg_right h2 (by positivity)))
        (mul_le_mul_of_nonneg_right h3 (by positivity)))
        (mul_le_mul_of_nonneg_right h4 (by positivity))
    _ = _ := by ring

theorem exists_uniform_constant (B J : ℝ) (hB : 0 ≤ B) (hJ : 0 ≤ J) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r M K a F : ℝ, 0 < r → 0 ≤ M → 0 ≤ K →
      0 ≤ a → 0 ≤ F →
      (Real.sqrt 24*8/kernelMass) *
        (16384*r*(B*(2*M*K+4*‖bilinear‖*K^2)) +
          localL65Constant*r^(1/3 : ℝ)*(B*F) +
          2048*((‖boundedCommutator‖*J/r)*a)) ≤
        C*a/r + C*r*(M*K+K^2) + C*r^(1/3 : ℝ)*F :=
  ⟨chosenConstant B J,chosenConstant_nonneg B J hB hJ,collapse B J hB hJ⟩

end KWLocalC0Constants
