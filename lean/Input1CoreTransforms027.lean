import CoreDifferential717
set_option autoImplicit false
noncomputable section
open KWKerRealSourceBindCore717
open Set
open scoped ContDiff
namespace Input1CoreTransforms027

/-- The actual transformed section, with its original open-upper support condition. -/
noncomputable def transform (A : V →L[ℝ] V) (eta : Core) : Core :=
  ⟨fun p => A (eta.val p), by
    refine ⟨⟨fun q => A (ambientExtension eta q),
      A.contDiff.comp (ambientExtension_smooth eta), ?_⟩,
      HasCompactSupport.of_compactSpace _, ?_⟩
    · intro p
      exact congrArg A (ambientExtension_restrict eta p)
    · apply Set.Subset.trans (closure_minimal ?_ (isClosed_tsupport eta.val)) eta.property.2.2
      intro p hp
      apply subset_closure
      intro hz
      exact hp (by simp only [hz, map_zero])⟩

theorem core_linear_transform (A : V →L[ℝ] V)
    (hcomm : ∀ (a : Space) (v : V),
      A (diagonalAd a v) = diagonalAd a (A v))
    (eta : Core) :
    ∃ z : Core, (∀ p : Sphere, z.val p = A (eta.val p)) ∧
      (∀ (p : Sphere) (j : Fin 3),
        nablaS z p j = A (nablaS eta p j)) := by
  refine ⟨transform A eta, fun _ => rfl, ?_⟩
  intro p j
  rw [nablaS_with_any_extension (transform A eta)
    (A.contDiff.comp (ambientExtension_smooth eta))
    (fun p => congrArg A (ambientExtension_restrict eta p))]
  have hd := (A.hasFDerivAt).comp p.val
    ((ambientExtension_smooth eta).differentiable (by simp) p.val).hasFDerivAt
  rw [hd.fderiv]
  change A (fderiv ℝ (ambientExtension eta) p.val (tangentProjection p (sigma j))) +
    diagonalAd (connection p (tangentProjection p (sigma j))) (A (eta.val p)) = _
  rw [← hcomm, ← map_add]
  rfl
end Input1CoreTransforms027
