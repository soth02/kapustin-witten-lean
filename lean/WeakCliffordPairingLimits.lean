import WeakCliffordActual
import BoundedCompositionAlgebra
import Mathlib.MeasureTheory.Function.L2Space

/-! Continuity of actual integrated pairings under one shared L2 test limit. -/
noncomputable section
set_option autoImplicit false
namespace KWWeakClifford
open KWTargetPerturbation KWA3EuclideanCoordinates KWBoundedComposition
open MeasureTheory Filter
open scoped Topology ENNReal InnerProductSpace

theorem raw_inner_integrable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {mu : Measure Point} (f g : Point→E) (hf : MemLp f 2 mu) (hg : MemLp g 2 mu) :
    Integrable (fun p=>⟪f p,g p⟫_ℝ) mu := by
  apply (L2.integrable_inner (𝕜:=ℝ) (hf.toLp f) (hg.toLp g)).congr
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with p hpf hpg
  rw [hpf,hpg]

theorem raw_inner_integral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {mu : Measure Point} (f g : Point→E) (hf : MemLp f 2 mu) (hg : MemLp g 2 mu) :
    ⟪hf.toLp f,hg.toLp g⟫_ℝ=∫p,⟪f p,g p⟫_ℝ ∂mu := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with p hpf hpg
  rw [hpf,hpg]

theorem strongL2_inner_tendsto {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {mu : Measure Point} (f : Point→E) (hf : MemLp f 2 mu)
    (u : ℕ→Point→E) (v : Point→E) (h : StrongL2 mu u v) :
    Tendsto (fun n=>∫p,⟪f p,u n p⟫_ℝ ∂mu) atTop
      (𝓝 (∫p,⟪f p,v p⟫_ℝ ∂mu)) := by
  have ht : Tendsto (fun n=>(h.sequence_memLp n).toLp (u n)) atTop
      (𝓝 (h.limit_memLp.toLp v)) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm _ v h.limit_memLp).mpr
    convert h.error_tendsto using 1
    ext n
    exact eLpNorm_congr_ae ((h.sequence_memLp n).coeFn_toLp.mono fun p hp=>by simp [hp])
  have hh := (innerSL ℝ (hf.toLp f)).continuous.continuousAt.tendsto.comp ht
  simpa only [Function.comp_def,innerSL_apply,raw_inner_integral] using hh

def axisLinear (i : Fin 4) : EuclideanState→ₗ[ℝ] EuclideanRows where
  toFun v := symbolAction i (fieldPack v)
  map_add' u v := by
    ext ⟨r,k⟩
    simp [symbolAction,rowsPack,fieldPack,mul_add,Finset.sum_add_distrib]
  map_smul' c v := by
    ext ⟨r,k⟩
    simp [symbolAction,rowsPack,fieldPack,mul_assoc,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring

def axisMap (i : Fin 4) : EuclideanState→L[ℝ] EuclideanRows :=
  (axisLinear i).toContinuousLinearMap

theorem strongL2_principal {mu : Measure Point}
    (u : ℕ→Point→Fin 4→EuclideanState) (v : Point→Fin 4→EuclideanState)
    (h : ∀i,StrongL2 mu (fun n p=>u n p i) (fun p=>v p i)) :
    StrongL2 mu (fun n p=>principalVec (u n p)) (fun p=>principalVec (v p)) := by
  exact StrongL2.sum Finset.univ fun i _=>
    (h i).lipschitz_comp (axisMap i).lipschitz (map_zero _)

theorem gradient_pair_tendsto {mu : Measure Point}
    (J : Point→Fin 4→EuclideanState) (hJ : ∀i,MemLp (fun p=>J p i) 2 mu)
    (u : ℕ→Point→Fin 4→EuclideanState) (v : Point→Fin 4→EuclideanState)
    (h : ∀i,StrongL2 mu (fun n p=>u n p i) (fun p=>v p i)) :
    Tendsto (fun n=>∫p,∑i : Fin 4,⟪J p i,u n p i⟫_ℝ ∂mu) atTop
      (𝓝 (∫p,∑i : Fin 4,⟪J p i,v p i⟫_ℝ ∂mu)) := by
  have ht := tendsto_finset_sum Finset.univ (fun i _=>
    strongL2_inner_tendsto _ (hJ i) _ _ (h i))
  have he n : (∫p,∑i : Fin 4,⟪J p i,u n p i⟫_ℝ ∂mu)=
      ∑i : Fin 4,∫p,⟪J p i,u n p i⟫_ℝ ∂mu :=
    integral_finset_sum _ (fun i _=>raw_inner_integrable _ _ (hJ i) ((h i).sequence_memLp n))
  have hv : (∫p,∑i : Fin 4,⟪J p i,v p i⟫_ℝ ∂mu)=
      ∑i : Fin 4,∫p,⟪J p i,v p i⟫_ℝ ∂mu :=
    integral_finset_sum _ (fun i _=>raw_inner_integrable _ _ (hJ i) (h i).limit_memLp)
  simpa only [he,hv] using ht

end KWWeakClifford
