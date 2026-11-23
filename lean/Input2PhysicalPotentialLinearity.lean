import Input2UnrestrictedKnotPolar
import KerRealOriginalSmoothValue870
open KWStaticKWAlgebra KWOperatorConjugation KWPrincipalSymbol KWA3StaticTimeSplit KWA3StaticSlices
open KWPairPrincipal314 KWSzaHtail258 KWE3WeakRows157 KWE3HExt146
open KWTargetApproximation KWMinimumTarget
set_option autoImplicit false
noncomputable section
namespace Input2KnotRecovery

abbrev Background := Fields×Fields
abbrev Rows := Fin 8→Vec
noncomputable def row (b : Background) (v : Rows) : Rows :=
  normalize (orderedRows b.1 b.2 (KWPairConsumer330.valA v) (KWPairConsumer330.valB v) 0 0)

theorem br_add_l (a b c : Vec) : bracket (a+b) c=bracket a c+bracket b c := by
  funext k;fin_cases k <;> simp [bracket] <;> ring
theorem br_add_r (a b c : Vec) : bracket a (b+c)=bracket a b+bracket a c := by
  funext k;fin_cases k <;> simp [bracket] <;> ring
theorem br_scale_l (s : ℝ) (a c : Vec) : bracket (s • a) c=s • bracket a c := by
  funext k;fin_cases k <;> simp [bracket] <;> ring
theorem br_scale_r (s : ℝ) (a c : Vec) : bracket a (s • c)=s • bracket a c := by
  funext k;fin_cases k <;> simp [bracket] <;> ring

theorem row_background_add (a b : Background) (v : Rows) : row (a+b) v=row a v+row b v := by
  let p := KWPairConsumer330.valA v
  let q := KWPairConsumer330.valB v
  have C (i j : Fin 4) : linearC (a.1+b.1) (a.2+b.2) p q 0 i j =
      linearC a.1 a.2 p q 0 i j+linearC b.1 b.2 p q 0 i j := by
    simp [linearC,cov,br_add_l,br_add_r];abel
  have B (i j : Fin 4) : linearB (a.1+b.1) (a.2+b.2) p q 0 i j =
      linearB a.1 a.2 p q 0 i j+linearB b.1 b.2 p q 0 i j := by
    simp [linearB,cov,br_add_l,br_add_r];abel
  have S : gaugeS (a.1+b.1) (a.2+b.2) p q 0=gaugeS a.1 a.2 p q 0+gaugeS b.1 b.2 p q 0 := by
    simp [gaugeS,cov,br_add_l,br_add_r];abel
  have G : linearG (a.1+b.1) (a.2+b.2) p q 0=linearG a.1 a.2 p q 0+linearG b.1 b.2 p q 0 := by
    simp [linearG,cov,br_add_l,br_add_r];abel
  change KWA3StaticTimeSplit.normalize (orderedRows (a.1+b.1) (a.2+b.2) p q 0 0)=_
  refine (congrArg KWA3StaticTimeSplit.normalize ?_).trans (KWE3HExt146.normalize_add _ _)
  funext j;fin_cases j <;> simp [orderedRows,linearQ,hodge,C,B,S,G] <;> abel

theorem row_background_smul (s : ℝ) (b : Background) (v : Rows) : row (s • b) v=s • row b v := by
  funext j;fin_cases j <;>
    simp [row,KWA3StaticTimeSplit.normalize,orderedRows,linearQ,linearC,linearB,linearG,gaugeS,cov,hodge,
      br_scale_l,br_scale_r,smul_add,smul_sub,smul_neg]

theorem row_field_add (b : Background) (v w : Rows) : row b (v+w)=row b v+row b w := by
  have h := orderedRows_add b.1 b.2 (KWPairConsumer330.valA v) (KWPairConsumer330.valB v)
    (KWPairConsumer330.valA w) (KWPairConsumer330.valB w) 0 0 0 0
  simp only [add_zero] at h
  exact (congrArg KWA3StaticTimeSplit.normalize h).trans (normalize_add _ _)

theorem row_field_smul (b : Background) (s : ℝ) (v : Rows) : row b (s • v)=s • row b v := by
  have h := orderedRows_smul b.1 b.2 (KWPairConsumer330.valA v) (KWPairConsumer330.valB v) 0 0 s
  simp only [smul_zero] at h
  exact (congrArg KWA3StaticTimeSplit.normalize h).trans (normalize_smul _ _)

noncomputable def physicalValue (b : Background) (z : CValue) : CValue :=
  complexify (row b (reSlots z)) (row b (imSlots z))

theorem complexify_add (x y u v : Rows) : complexify (x+y) (u+v)=complexify x u+complexify y v := by
  ext rk; simp [complexify];ring
theorem complexify_scale (s : ℝ) (x y : Rows) : complexify (s • x) (s • y)=s • complexify x y := by
  ext rk; simp [complexify,Complex.real_smul];ring

noncomputable def physicalOperator (b : Background) : CValue →L[ℝ] CValue := LinearMap.toContinuousLinearMap
  {toFun:=physicalValue b
   map_add':=by
     intro v w
     have hR : reSlots (v+w)=reSlots v+reSlots w := by funext r k;simp [reSlots]
     have hI : imSlots (v+w)=imSlots v+imSlots w := by funext r k;simp [imSlots]
     simp only [physicalValue,hR,hI,row_field_add,complexify_add]
   map_smul':=by
     intro s v
     have hR : reSlots (s • v)=s • reSlots v := by funext r k;simp [reSlots]
     have hI : imSlots (s • v)=s • imSlots v := by funext r k;simp [imSlots]
     simp only [physicalValue,hR,hI,row_field_smul,complexify_scale,RingHom.id_apply]}

noncomputable def coefficientMap : Background →L[ℝ] (CValue→L[ℝ]CValue) := LinearMap.toContinuousLinearMap
  {toFun:=physicalOperator
   map_add':=by
     intro a b; apply ContinuousLinearMap.ext;intro z
     change physicalValue (a+b) z = physicalValue a z + physicalValue b z
     simp only [physicalValue,row_background_add,complexify_add]
   map_smul':=by
     intro s a;apply ContinuousLinearMap.ext;intro z
     change physicalValue (s • a) z = s • physicalValue a z
     simp only [physicalValue,row_background_smul,complexify_scale]}

theorem coefficientMap_apply (b : Background) (v : CValue) : coefficientMap b v=physicalValue b v := rfl
theorem actual_potential (d : Data) (x : SpatialPoint) (z : CValue) :
    coefficientMap ((staticSliceBackground d).1 x,(staticSliceBackground d).2 x) z =
      KWPairConsumer330.potential d x z := rfl

end Input2KnotRecovery
