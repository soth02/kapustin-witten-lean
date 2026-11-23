import Imports467
set_option autoImplicit false
noncomputable section
namespace KWLimit513
open KWCoordinateLaplacian KWMinimumTarget KWRLap453 KWEJoin467 Filter
open scoped Topology ContDiff
noncomputable def LocalC2Bounds (v : ℕ → Point → ℝ) : Prop :=
  ∀ K : Set Point, IsCompact K → K ⊆ scalarHalfSpace →
    ∃ N : ℕ, (∀ n ≥ N, ∃ U : Set Point, IsOpen U ∧ K ⊆ U ∧
      U ⊆ scalarHalfSpace ∧ ContDiffOn ℝ 2 (v n) U) ∧
    (∀ j : ℕ, j ≤ 2 → ∃ C : ℝ, ∀ n ≥ N, ∀ p ∈ K,
      ‖iteratedFDeriv ℝ j (v n) p‖ ≤ C) ∧
    (∀ j : ℕ, j ≤ 2 → ∀ eps : ℝ, 0 < eps → ∃ delta : ℝ, 0 < delta ∧
      ∀ n ≥ N, ∀ p ∈ K, ∀ q ∈ K, dist p q < delta →
        dist (iteratedFDeriv ℝ j (v n) p) (iteratedFDeriv ℝ j (v n) q) < eps)
noncomputable def C2Limit (v : ℕ → Point → ℝ) (phi : ℕ → ℕ) (u : Point → ℝ) : Prop :=
  StrictMono phi ∧ ContDiffOn ℝ 2 u scalarHalfSpace ∧
    ∀ j : ℕ, j ≤ 2 → TendstoLocallyUniformlyOn
      (fun k => iteratedFDeriv ℝ j (v (phi k))) (iteratedFDeriv ℝ j u) atTop scalarHalfSpace
noncomputable def C2Extraction : Prop :=
  ∀ v : ℕ → Point → ℝ, LocalC2Bounds v → ∃ phi u, C2Limit v phi u
end KWLimit513
