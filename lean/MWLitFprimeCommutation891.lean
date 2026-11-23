import MWLitSpModeContract784
set_option autoImplicit false
noncomputable section
namespace MWLitFprimeCommutation891

/-- 891 BR (Written815 §4, re-proved): Fprime-level commutation of `Lprime` with the projectors.
`lprime_val` is pushed through the outer `Subtype.val` (Fprime → Fper540 0 0); the two subtype layers
(Fprime ⊆ Fper540 0 0 ⊆ FmuQ 0 St (1/3) 0) are peeled by `Subtype.ext`; the remaining FmuQ equality is
decided on the Q0box 0 chart by `FmuQ_eq_of_chart` (772:423), where hI4 and hI3 rewrite both sides to
`modeProjFun n (TVq … (LphysPer u).val) p`. Uses only the 784 definitions `PiFChart`/`PiCommChart`;
the 784 theorem stubs are not referenced. -/
theorem pi_comm_fprime
    (Lprime : KWXprimeU1.Xprime →ₗ[ℝ] KWFprime255.Fprime)
    (lprime_val : ∀ x, (Lprime x).val = MWLitLprimePhysicalLinearMap772.LphysPer x)
    (PiX : (Fin 3 → ℤ) → KWXprimeU1.Xprime →ₗ[ℝ] KWXprimeU1.Xprime)
    (PiF : (Fin 3 → ℤ) → KWFprime255.Fprime →ₗ[ℝ] KWFprime255.Fprime)
    (hI3 : MWLitSpModeContract784.PiFChart PiF)
    (hI4 : MWLitSpModeContract784.PiCommChart PiX) :
    ∀ n u, Lprime (PiX n u) = PiF n (Lprime u) := by
  intro n u
  have hl : ∀ x, (Lprime x).val.val = (MWLitLprimePhysicalLinearMap772.LphysPer x).val :=
    fun x => congrArg Subtype.val (lprime_val x)
  apply Subtype.ext
  apply Subtype.ext
  refine MWLitLprimePhysicalLinearMap772.FmuQ_eq_of_chart fun p hp => ?_
  rw [hl, hI4 n u p hp, hI3 n (Lprime u) p hp, hl]

end MWLitFprimeCommutation891
