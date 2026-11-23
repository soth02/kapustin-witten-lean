import A1IntegralBound

/-! The genuine24-coordinate Euclidean output L2 space, with the existing
half-space measure and the exact existing eight-row density. -/
noncomputable section
namespace KWA3OutputL2
open KWTargetPerturbation KWTargetEnergy KWAlignedAugmentedSource KWQuadraticEnergy
open MeasureTheory Filter
open scoped ENNReal NNReal

abbrev OutputValue := EuclideanSpace ℝ (Fin 8×Fin 3)
abbrev OutputL2 := Lp OutputValue 2 halfSpaceMeasure

def pack (v:Value) : OutputValue :=
  (WithLp.equiv 2 _).symm (fun i:Fin 8×Fin 3=>v i.1 i.2)

def unpack (v:OutputValue) : Value := fun r k=>v (r,k)

private def packLinear : Value→ₗ[ℝ]OutputValue where
  toFun:=pack
  map_add' x y:=by ext i; rfl
  map_smul' c x:=by ext i; rfl

def packMap : Value→L[ℝ]OutputValue := packLinear.toContinuousLinearMap

theorem packMap_apply (v:Value) : packMap v=pack v := rfl

theorem pack_component (v:Value) (r:Fin 8) (k:Fin 3) : pack v (r,k)=v r k := rfl

theorem pack_norm_sq (v:Value) : ‖pack v‖^2=density v := by
  rw [EuclideanSpace.norm_eq,Real.sq_sqrt (Finset.sum_nonneg (fun _ _=>sq_nonneg _))]
  simp [pack,KWAlignedAugmentedSource.density,Fintype.sum_prod_type]

theorem packMap_bound : ‖packMap‖≤5 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [packMap_apply,pack_norm_sq]
  have hb: density v≤24*‖v‖^2:=by
    calc
      _≤∑r:Fin 8,∑k:Fin 3,‖v‖^2:=by
        apply Finset.sum_le_sum; intro r _
        apply Finset.sum_le_sum; intro k _
        have h:|v r k|≤‖v‖:=(norm_le_pi_norm (v r) k).trans (norm_le_pi_norm v r)
        simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr h
      _=24*‖v‖^2:=by simp; ring
  nlinarith [sq_nonneg ‖v‖]

/-- Packing preserves the existing square-integral norm exactly; the
factor5 is only a Pi-to-Euclidean comparison for fiber operator bounds. -/
theorem packed_eLpNorm (E:Output) :
    eLpNorm (fun p=>pack (E p)) 2 halfSpaceMeasure=sourceNorm E := by
  rw [KWA1IntegralBound.sourceNorm_eq_L2]
  apply eLpNorm_congr_norm_ae
  exact Filter.Eventually.of_forall (fun p=>by
    simp only [Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [←pack_norm_sq,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)])

def RepresentsOutput (E:Output) (X:OutputL2) : Prop :=
  (fun p=>X p)=ᵐ[halfSpaceMeasure] (fun p=>pack (E p))

def toOutputL2 (E:Output) (h:MemLp (fun p=>pack (E p)) 2 halfSpaceMeasure) : OutputL2 :=
  h.toLp (fun p=>pack (E p))

theorem toOutputL2_represents (E:Output)
    (h:MemLp (fun p=>pack (E p)) 2 halfSpaceMeasure) :
    RepresentsOutput E (toOutputL2 E h) := h.coeFn_toLp

theorem representative_enorm (E:Output) (X:OutputL2) (h:RepresentsOutput E X) :
    ‖X‖ₑ=sourceNorm E := by
  rw [Lp.enorm_def,eLpNorm_congr_ae h,packed_eLpNorm]

end KWA3OutputL2
