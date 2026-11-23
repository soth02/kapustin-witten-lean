import Mathlib.Analysis.InnerProductSpace.LinearPMap

set_option autoImplicit false
noncomputable section
open scoped LinearPMap

namespace KWWZAdjEq354

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The exact input2/004/L1 consumer. No KW-specific import or analytic premise. -/
theorem adjoint_eq_of_binders {T H : E →ₗ.[ℂ] E}
    (hT : Dense (T.domain : Set E)) (hTH : T ≤ H) (hSA : IsSelfAdjoint H)
    (hdom : H.domain = T†.domain) :
    H = T† ∧ ∀ x y : T†.domain,
      @Inner.inner ℂ E _ (T† x) (y : E) = @Inner.inner ℂ E _ (x : E) (T† y) := by
  have hHH : H.IsFormalAdjoint H := by
    simpa only [LinearPMap.isSelfAdjoint_def.mp hSA] using
      (LinearPMap.adjoint_isFormalAdjoint hSA.dense_domain)
  have hformal : T.IsFormalAdjoint H := by
    intro x y
    let xH : H.domain := ⟨(x : E), hTH.1 x.property⟩
    calc
      @Inner.inner ℂ E _ (T x) (y : E) =
          @Inner.inner ℂ E _ (H xH) (y : E) :=
        congrArg (fun z : E => @Inner.inner ℂ E _ z (y : E)) (hTH.2 rfl)
      _ = @Inner.inner ℂ E _ (x : E) (H y) := hHH xH y
  have heq : H = T† :=
    LinearPMap.eq_of_le_of_domain_eq (hformal.le_adjoint hT) hdom
  refine ⟨heq, ?_⟩
  rw [← heq]
  exact hHH

end KWWZAdjEq354
