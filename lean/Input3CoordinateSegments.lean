import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Topology.Algebra.Module.LinearMapPiProd
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open Set
namespace Input3CoordinateSegments

abbrev Point := Fin 4 → ℝ

noncomputable def node (x h : Point) (k : ℕ) : Point :=
  fun i => x i + if i.val < k then h i else 0

noncomputable def edge (x h : Point) (j : Fin 4) (t : ℝ) : Point :=
  node x h j.val + Pi.single j (t * h j)

theorem node_zero (x h : Point) : node x h 0 = x := by ext i; simp [node]
theorem node_four (x h : Point) : node x h 4 = x + h := by ext i; simp [node, i.isLt]
theorem edge_zero (x h : Point) (j : Fin 4) : edge x h j 0 = node x h j := by simp [edge]

theorem edge_one (x h : Point) (j : Fin 4) : edge x h j 1 = node x h (j.val + 1) := by
  ext i
  by_cases hij : i = j
  · subst i; simp [edge,node]
  · have hn : i.val ≠ j.val := fun hh => hij (Fin.ext hh)
    have he : i.val < j.val + 1 ↔ i.val < j.val := by omega
    simp [edge,node,Pi.single_apply,hij,he]

theorem edge_shift (x h : Point) (j : Fin 4) (t u : ℝ) :
    edge x h j t + Pi.single j ((u-t)*h j) = edge x h j u := by
  ext i
  by_cases hij : i = j
  · subst i; simp [edge]; ring
  · simp [edge, Pi.single_apply, hij]

theorem edge_dist (x h : Point) (j : Fin 4) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    dist (edge x h j t) x ≤ ‖h‖ := by
  rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  by_cases hij : i = j
  · subst i
    simpa [edge,node,abs_of_nonneg ht.1] using
      (mul_le_of_le_one_left (norm_nonneg (h j)) ht.2).trans (norm_le_pi_norm h j)
  · by_cases hil : i.val < j.val
    · simpa [edge,node,Pi.single_apply,hij,hil] using norm_le_pi_norm h i
    · simp [edge,node,Pi.single_apply,hij,hil]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem along_edge {F : Point → E} (x h : Point) (j : Fin 4) (t : ℝ) (v : E)
    (hd : HasDerivAt (fun a : ℝ => F (edge x h j t + Pi.single j a)) v 0) :
    HasDerivAt (fun u => F (edge x h j u)) (h j • v) t := by
  have hg : HasDerivAt (fun u : ℝ => (u-t)*h j) (h j) t := by
    simpa using ((hasDerivAt_id t).sub_const t).mul_const (h j)
  simpa only [Function.comp_def, edge_shift] using hd.scomp_of_eq t hg (by simp)

theorem edge_bound {F : Point → E} {D : Fin 4 → Point → E}
    (x h : Point) (j : Fin 4) {C : ℝ}
    (hd : ∀ t ∈ Icc (0:ℝ) 1,
      HasDerivAt (fun a : ℝ => F (edge x h j t + Pi.single j a)) (D j (edge x h j t)) 0)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, ‖D j (edge x h j t)‖ ≤ C) :
    ‖F (node x h (j.val+1)) - F (node x h j)‖ ≤ C * ‖h‖ := by
  have hd' (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :=
    (along_edge x h j t _ (hd t ht)).hasDerivWithinAt (s := Icc (0:ℝ) 1)
  have hb' (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) :
      ‖h j • D j (edge x h j t)‖ ≤ C * ‖h‖ := by
    rw [norm_smul,mul_comm C]
    exact mul_le_mul (norm_le_pi_norm h j) (hb t ⟨ht.1, ht.2.le⟩) (norm_nonneg _) (norm_nonneg _)
  simpa only [edge_zero,edge_one] using norm_image_sub_le_of_norm_deriv_le_segment_01' hd' hb'

end Input3CoordinateSegments
