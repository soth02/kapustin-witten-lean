import Bootstrap505
import Witness505
set_option autoImplicit false
noncomputable section
namespace KWE2RhsTwo
open KWCoordinateLaplacian KWMinimumTarget KWEJoin467 KWE2499 KWE2505
open scoped ContDiff Topology

theorem holder_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set Point} {f : Point → ℝ} {g : Point → E} {F G C D : ℝ}
    (hF : 0 ≤ F) (hG : 0 ≤ G) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hf : ∀ p ∈ s, ‖f p‖ ≤ F) (hg : ∀ p ∈ s, ‖g p‖ ≤ G)
    (hfc : ∀ p ∈ s, ∀ q ∈ s, ‖f p-f q‖ ≤ C * (Real.sqrt (sqDist p q))^(1/4:ℝ))
    (hgc : ∀ p ∈ s, ∀ q ∈ s, ‖g p-g q‖ ≤ D * (Real.sqrt (sqDist p q))^(1/4:ℝ)) :
    ∀ p ∈ s, ∀ q ∈ s,
      ‖f p • g p-f q • g q‖ ≤ (F*D+C*G) * (Real.sqrt (sqDist p q))^(1/4:ℝ) := by
  intro p hp q hq
  have he : f p • g p-f q • g q = f p • (g p-g q)+(f p-f q) • g q := by
    simp only [smul_sub, sub_smul]; abel
  rw [he]
  calc
    _ ≤ ‖f p • (g p-g q)‖ + ‖(f p-f q) • g q‖ := norm_add_le _ _
    _ = ‖f p‖ * ‖g p-g q‖ + ‖f p-f q‖ * ‖g q‖ := by rw [norm_smul, norm_smul]
    _ ≤ F * (D * (Real.sqrt (sqDist p q))^(1/4:ℝ)) +
        (C * (Real.sqrt (sqDist p q))^(1/4:ℝ)) * G :=
      add_le_add (mul_le_mul (hf p hp) (hgc p hp q hq) (norm_nonneg _) hF)
        (mul_le_mul (hfc p hp q hq) (hg q hq) (norm_nonneg _) (mul_nonneg hC (by positivity)))
    _ = _ := by ring
end KWE2RhsTwo
