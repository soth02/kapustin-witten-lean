import Apply387
import Mathlib.Analysis.Normed.Operator.Banach
/-! Job 396 (a): register the accepted 387 completeness theorem as a `CompleteSpace` instance on `FmuQ`,
so consumers (open mapping, Fredholm joins) find it by instance search, without `haveI`. -/
noncomputable section
set_option linter.unusedSectionVars false

namespace KWHmu396
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWFmu370 KWFmu387

/-- (a) `F_mu` (quotient carrier) is complete whenever `E` is: accepted `fmuQ_complete` as an instance. -/
instance instCompleteSpaceFmuQ {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {gamma mu : ℝ} : CompleteSpace (FmuQ k E gamma mu) :=
  fmuQ_complete

/-- (a) first test: instance search finds completeness on the carded `F_mu`. -/
theorem fmuQ_complete_inferInstance (k : ℕ) (mu : ℝ) :
    CompleteSpace (FmuQ k KWAlignedAugmentedSource.Value (1/3) mu) := inferInstance

/-- (C1) the 387 R1 consumer (open mapping on `F_mu`) compiles without `haveI`. -/
theorem C1_open_mapping (k : ℕ) (mu : ℝ)
    (L : FmuQ k KWAlignedAugmentedSource.Value (1/3) mu →L[ℝ] FmuQ k KWAlignedAugmentedSource.Value (1/3) mu)
    (hL : Function.Surjective L) : IsOpenMap L :=
  L.isOpenMap hL

end KWHmu396
