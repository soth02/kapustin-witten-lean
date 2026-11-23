import Quot387
import Wit370
/-! Job 387 controls: (C1) a `g` outside `ker TV` changes the norm; quotient repair of 370's `not_definite`
(`zB` becomes `0` in `FmuQ`, `vF` stays nonzero); no quotient-topology diamond on `FmuQ`. -/
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false

namespace KWFmu387C
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWFmu370 KWFmu387

/-- C1 (hypothesis live): `vF ∉ ker TV`. -/
theorem TV_vF_ne (k : ℕ) (mu : ℝ) : TV k KWAlignedAugmentedSource.Value (vF k mu) ≠ 0 := by
  intro h
  have := (fmuNorm_eq_zero (vF_in_FmuS k mu)).2 h
  exact (fmuNorm_vF_pos k mu).ne' this

/-- C1: adding `g = vF` (outside `ker TV`) to `f = 0` changes the norm, so the descent lemma's
`ker TV` hypothesis is not inert. -/
theorem C1_norm_changes (k : ℕ) (mu : ℝ) :
    TV k KWAlignedAugmentedSource.Value (vF k mu) ≠ 0 ∧
      fmuNorm k (1/3) mu ((0 : MSource k) + vF k mu) ≠ fmuNorm k (1/3) mu (0 : MSource k) := by
  refine ⟨TV_vF_ne k mu, ?_⟩
  rw [zero_add, fmuNorm_zero]; exact (fmuNorm_vF_pos k mu).ne'

/-- Quotient repair: 370's non-definiteness refuter `zB` is the zero class. -/
theorem zB_class_zero (k : ℕ) (mu : ℝ) :
    mkQ' k KWAlignedAugmentedSource.Value (1/3) mu ⟨zB k, zB_in_FmuS k mu⟩ = 0 :=
  (mkQ'_eq_zero _).2 (TV_zB k)

/-- Non-vacuity: the witness `vF` has a nonzero class of positive norm. -/
theorem vF_class_pos (k : ℕ) (mu : ℝ) :
    0 < ‖mkQ' k KWAlignedAugmentedSource.Value (1/3) mu ⟨vF k mu, vF_in_FmuS k mu⟩‖ ∧
      mkQ' k KWAlignedAugmentedSource.Value (1/3) mu ⟨vF k mu, vF_in_FmuS k mu⟩ ≠ 0 := by
  refine ⟨by rw [norm_mk]; exact fmuNorm_vF_pos k mu, fun h => TV_vF_ne k mu ((mkQ'_eq_zero _).1 h)⟩

/-- `FmuQ` is nontrivial (so the Banach target is not about the zero space). -/
theorem FmuQ_nontrivial (k : ℕ) (mu : ℝ) : Nontrivial (FmuQ k KWAlignedAugmentedSource.Value (1/3) mu) :=
  ⟨⟨_, 0, (vF_class_pos k mu).2⟩⟩

/-- Instance-path control: the uniform structure in the named target is the norm's. -/
theorem FmuQBanach_uniform (k : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (gamma mu : ℝ) :
    FmuQBanach k E gamma mu =
      (CompleteSpace E → @CompleteSpace (FmuQ k E gamma mu)
        (@PseudoMetricSpace.toUniformSpace _ (qNormG k E gamma mu).toNormedAddCommGroup.toPseudoMetricSpace)) :=
  rfl

end KWFmu387C
