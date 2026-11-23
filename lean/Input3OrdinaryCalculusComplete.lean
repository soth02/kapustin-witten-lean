import Input3MaskedStationTransfer
import Input3SeparatedLocalRows

set_option autoImplicit false
noncomputable section
namespace Input3OrdinaryCalculusComplete

/-- Input 3 at the original ordinary-calculus station. All periods, admissible data,
weights and forcing terms are those of the original formulation. -/
theorem ordinary_calculus : ∀ ν : ℝ, KWA3OrdinaryCalculusImport.OrdinaryCalculus ν := by
  apply Input3MaskedJets.ordinary_of_rows
  intro V G Γ d hd _ _ _ hc hi _ ht hm
  exact Input3SeparatedSource.local_rows hc hi hm hd ht

end Input3OrdinaryCalculusComplete
