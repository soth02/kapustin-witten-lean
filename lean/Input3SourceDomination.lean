import Input3CenteredSubtraction
import Input3LocalPhysicalMoment

set_option autoImplicit false
open MeasureTheory Set KWTargetPerturbation Input3PhysicalKernel Input3HolderRadial
open Input3LocalFourierL2
open scoped BigOperators
namespace Input3SourceBand

theorem flat_bound (M : Matrix (Fin 24) (Fin 24) ℝ) (v : Fin 24 → ℝ) (A : Fin 24 → Fin 24 → ℝ)
    (hA : ∀ k l, ‖M k l‖ ≤ A k l) {B : ℝ} (hB : ‖v‖ ≤ B) :
    ‖M.mulVec v‖ ≤ ∑ k, ∑ l, A k l * B := by
  have hA0 (k l) := (norm_nonneg (M k l)).trans (hA k l)
  have hB0 := (norm_nonneg v).trans hB
  have hz (k : Fin 24) : 0 ≤ ∑ l, A k l * B := Finset.sum_nonneg fun l _ => mul_nonneg (hA0 k l) hB0
  apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg (fun k _ => hz k))).mpr
  intro k
  change ‖∑ l, M k l * v l‖ ≤ _
  apply le_trans (norm_sum_le _ _)
  apply le_trans _ (Finset.single_le_sum (fun k _ => hz k) (Finset.mem_univ k))
  exact Finset.sum_le_sum (fun l _ => by
    rw [norm_mul]; exact mul_le_mul (hA k l) ((norm_le_pi_norm v l).trans hB) (norm_nonneg _) (hA0 k l))

theorem centered_action (i : Fin 5) {h : Point → KWFmu370.St} {p : Point}
    (hp : p ∈ KWMW272.Slab) {s : ℝ} (hs : 0 < s) (hs4 : s < 4) (hne : p 3 ≠ s)
    (r : Space) {B : ℝ} (hB : ‖h (centered p s r) - h p‖ ≤ B) :
    ‖psi i h p (centered p s r)‖ ≤ ∑ k, ∑ l, entryNorm i (p 3) s k l r * B := by
  let q := centered p s r
  have hqh : q 3 = s := pt_height _ _
  have hdisp : disp p q = r := by ext j; simp [q,centered,horizontal,disp,pt,Fin.snoc_castSucc]
  have hg : Guard p q := ⟨hp,(pt_slab _ _).mpr ⟨hs,hs4⟩,
    (guard_iff _ _).mpr (Or.inr (hqh ▸ hne))⟩
  change ‖physical i p q (h q - h p)‖ ≤ _
  rw [← KWXprimeU0.norm_flat,flat_action i p q hg,hdisp,hqh]
  apply flat_bound
  · intro k l
    rw [entryNorm,readout_eq i hp.1 hp.2 hs hs4 hne]
    exact Complex.abs_re_le_norm _
  · simpa only [KWXprimeU0.norm_flat] using hB

end Input3SourceBand
