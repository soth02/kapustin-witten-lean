import LocalC0KernelEstimate

/-! The original local C0 supplier, now a theorem with no analytic inputs.
The exact physical balls, all24 components, L3/L6 forcing, and coefficient
quantifiers are retained. This does not prove a static inverse or scalar existence. -/
set_option autoImplicit false
namespace KWActualLocalC0

theorem actual_classical_local_c0 : KWA3QuantitativeLocalC0.ClassicalLocalC0 :=
  KWActualC0Consumer.classical_local_c0_of_local_kernel
    KWLocalC0KernelEstimate.actual_normalized_local_kernel_c0

end KWActualLocalC0
