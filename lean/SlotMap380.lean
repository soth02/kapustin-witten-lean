import AEAbsorb365

/-! SlotMap380: the finite-dimensional row map of `slotOp` (H2Model315.lean:36) is continuous.
Route: a `fun_prop` rule for `Matrix.vecCons`, then unfold the polynomial row definitions. -/

set_option autoImplicit false

noncomputable section

namespace KWEnergyStepC3H2Model315.SlotMap380

open KWStaticKWAlgebra

@[fun_prop]
theorem continuous_vecCons {X α : Type} [TopologicalSpace X] [TopologicalSpace α] {n : ℕ}
    {f : X → α} {g : X → Fin n → α} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => Matrix.vecCons (f x) (g x)) := by
  apply continuous_pi; intro i
  cases i using Fin.cases with
  | zero => simpa using hf
  | succ j => simpa using (continuous_apply j).comp hg

/-- The row map `normalize ∘ orderedRows` is continuous (it is polynomial in the coordinates). -/
theorem rows_continuous : Continuous (fun p : Fields × Fields × Fields × Fields × Jets × Jets =>
    KWA3StaticTimeSplit.normalize
      (KWPrincipalSymbol.orderedRows p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)) := by
  unfold KWA3StaticTimeSplit.normalize KWPrincipalSymbol.orderedRows KWOperatorConjugation.linearQ
    KWOperatorConjugation.linearG KWOperatorConjugation.gaugeS KWOperatorConjugation.linearC
    KWOperatorConjugation.linearB KWOperatorConjugation.cov KWStaticKWAlgebra.hodge KWStaticKWAlgebra.bracket
  fun_prop

/-- The full row map `pack ∘ normalize ∘ orderedRows` is continuous. -/
theorem slotMap_continuous : Continuous (fun p : Fields × Fields × Fields × Fields × Jets × Jets =>
    KWA3OutputL2.pack (KWA3StaticTimeSplit.normalize
      (KWPrincipalSymbol.orderedRows p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2))) := by
  unfold KWA3OutputL2.pack
  apply (PiLp.continuous_equiv_symm 2 _).comp
  apply continuous_pi; rintro ⟨a, b⟩
  exact (continuous_apply b).comp ((continuous_apply a).comp rows_continuous)

end KWEnergyStepC3H2Model315.SlotMap380
