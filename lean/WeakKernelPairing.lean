import WeakKernelTests
import DiracKernelSmooth

/-! Actual reflected regularized Dirac-kernel pairings for compact weak
scalar data. Reflection cancels the weak integration-by-parts sign. -/
noncomputable section
set_option autoImplicit false
namespace KWWeakScalar
open KWTargetPerturbation KWA3CoreIBP KWDiracKernel MeasureTheory Set
open scoped ContDiff

theorem reflected_kernel_integrability (u : Point→ℝ) (du : Fin 4→Point→ℝ)
    (S : Set Point) (hw : CompactWeakScalar u du S)
    (epsilon : ℝ) (he : epsilon≠0) (x : Point) (r a : Fin 8) (i : Fin 4) :
    Integrable (fun y=>kernel epsilon (x-y) r a*du i y) ∧
    Integrable (fun y=>D (fun z=>kernel epsilon z r a) i (x-y)*u y) := by
  constructor
  · exact compact_multiplier_integrable (du i) _ S (hw.derivative_integrable i)
      hw.compact (hw.derivative_support i)
      (reflection_smooth _ (kernel_smooth epsilon he r a) x).continuous
  · exact compact_multiplier_integrable u _ S hw.value_integrable hw.compact hw.value_support
      (reflection_smooth _ (D_smooth _ (kernel_smooth epsilon he r a) i) x).continuous

theorem reflected_kernel_pairing (u : Point→ℝ) (du : Fin 4→Point→ℝ)
    (S : Set Point) (hw : CompactWeakScalar u du S)
    (epsilon : ℝ) (he : epsilon≠0) (x : Point) (r a : Fin 8) (i : Fin 4) :
    (∫y,kernel epsilon (x-y) r a*du i y)=
      ∫y,D (fun z=>kernel epsilon z r a) i (x-y)*u y := by
  have hp := smooth_test_pairing u du S hw (fun y=>kernel epsilon (x-y) r a)
    (reflection_smooth _ (kernel_smooth epsilon he r a) x) i
  have hd (y : Point) : D (fun z=>kernel epsilon (x-z) r a) i y=
      -D (fun z=>kernel epsilon z r a) i (x-y) :=
    reflection_derivative _ (kernel_smooth epsilon he r a) x y i
  simp_rw [hd,mul_neg] at hp
  rw [integral_neg,neg_neg] at hp
  simpa only [mul_comm] using hp

end KWWeakScalar
