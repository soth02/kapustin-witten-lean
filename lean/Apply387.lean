import Banach387
import Controls387
/-! Job 387 concrete control: on the carded source carrier (`E = Value`, `gamma = 1/3`) the quotient `F_mu`
is a nontrivial Banach space; `CompleteSpace Value` is found by instance search (not assumed). -/
noncomputable section
set_option linter.unusedSectionVars false

namespace KWFmu387C
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWFmu370 KWFmu387

theorem Value_complete : CompleteSpace KWAlignedAugmentedSource.Value := inferInstance

/-- The carded `F_mu` (source-valued, `gamma = 1/3`) as a nontrivial real Banach space. -/
theorem FmuS_quot_banach (k : ℕ) (mu : ℝ) :
    CompleteSpace (FmuQ k KWAlignedAugmentedSource.Value (1/3) mu) ∧
      Nontrivial (FmuQ k KWAlignedAugmentedSource.Value (1/3) mu) :=
  ⟨fmuQ_complete, FmuQ_nontrivial k mu⟩

end KWFmu387C
