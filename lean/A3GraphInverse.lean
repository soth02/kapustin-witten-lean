import A3OutputL2
import Mathlib.Analysis.Normed.Operator.Banach

/-! A bounded inverse obtained from a closed linear relation, coercivity,
and dense output projection. No total forward operator is asserted. -/
noncomputable section
namespace KWA3GraphInverse
open Set

variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private def outputProjection (G:Submodule ℝ (E×F)) : G→L[ℝ]F :=
  (ContinuousLinearMap.snd ℝ E F).comp G.subtypeL

private theorem projection_antilipschitz (G:Submodule ℝ (E×F)) (C:ℝ)
    (hc:∀z∈G,‖z.1‖≤C*‖z.2‖) :
    AntilipschitzWith ⟨max C 1,le_max_of_le_right (by norm_num)⟩ (outputProjection G) := by
  apply AntilipschitzWith.of_le_mul_dist
  intro x y
  rw [dist_eq_norm,dist_eq_norm,←map_sub]
  change ‖(x-y).val‖≤max C 1*‖(x-y).val.2‖
  rw [Prod.norm_def]
  apply max_le
  · exact (hc (x-y).val (x-y).property).trans
      (mul_le_mul_of_nonneg_right (le_max_left C 1) (norm_nonneg _))
  · calc
      _=1*‖(x-y).val.2‖:=by ring
      _≤max C 1*‖(x-y).val.2‖:=
        mul_le_mul_of_nonneg_right (le_max_right C 1) (norm_nonneg _)

/-- A closed coercive relation with dense output projection has a bounded
right inverse into its graph. Coercivity supplies uniqueness of the input
for each output; no single-valuedness over the input is needed here. -/
theorem inverse_exists [CompleteSpace E] [CompleteSpace F]
    (G:Submodule ℝ (E×F)) (hG:IsClosed (G:Set (E×F)))
    (C:ℝ) (hC:0≤C) (hc:∀z∈G,‖z.1‖≤C*‖z.2‖)
    (hd:DenseRange (fun z:G=>z.val.2)) :
    ∃R:F→L[ℝ]E, ‖R‖≤C ∧ (∀y,(R y,y)∈G) ∧
      (∀x y,(x,y)∈G→x=R y) := by
  letI : CompleteSpace G:=hG.completeSpace_coe
  have ha:=projection_antilipschitz G C hc
  have hr:IsClosed (Set.range (outputProjection G)):=
    ha.isClosed_range (outputProjection G).uniformContinuous
  have hd':DenseRange (outputProjection G):=hd
  have hsur:Function.Surjective (outputProjection G):=by
    intro y
    have hy:y∈closure (Set.range (outputProjection G)):=hd' y
    rwa [hr.closure_eq] at hy
  let e:G≃ₗ[ℝ]F:=LinearEquiv.ofBijective (outputProjection G).toLinearMap ⟨ha.injective,hsur⟩
  let L:F→ₗ[ℝ]E:=(LinearMap.fst ℝ E F).comp (G.subtype.comp e.symm.toLinearMap)
  have hy (y:F): (e.symm y).val.2=y:=e.apply_symm_apply y
  have hL (y:F):‖L y‖≤C*‖y‖:=by
    change ‖(e.symm y).val.1‖≤C*‖y‖
    simpa only [hy] using hc (e.symm y).val (e.symm y).property
  let R:F→L[ℝ]E:=L.mkContinuous C hL
  have hmem (y:F):(R y,y)∈G:=by
    change (L y,y)∈G
    change ((e.symm y).val.1,y)∈G
    have heq:((e.symm y).val.1,y)=(e.symm y).val:=Prod.ext rfl (hy y).symm
    rw [heq]
    exact (e.symm y).property
  refine ⟨R,ContinuousLinearMap.opNorm_le_bound _ hC hL,hmem,?_⟩
  intro x y hxy
  have hh:=hc ((x,y)-(R y,y)) (G.sub_mem hxy (hmem y))
  have hz:‖x-R y‖≤0:=by simpa using hh
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hz (norm_nonneg _)))

/-- If the graph is also single-valued over inputs, its graph inverse is
injective. This does not assert that the graph domain is all of E. -/
theorem inverse_injective (G:Submodule ℝ (E×F))
    (hs:∀x y z,(x,y)∈G→(x,z)∈G→y=z)
    (R:F→L[ℝ]E) (hR:∀y,(R y,y)∈G) : Function.Injective R := by
  intro y z hyz
  exact hs (R y) y z (hR y) (hyz.symm ▸ hR z)

end KWA3GraphInverse
