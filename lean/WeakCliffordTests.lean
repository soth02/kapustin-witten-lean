import WeakCliffordAlgebra

/-! Actual weak IBP exchanges the two derivative indices of an integrated
pairing. The test, rather than the weak field, has second derivatives. -/
noncomputable section
set_option autoImplicit false
namespace KWWeakClifford
open KWTargetPerturbation KWTargetEnergy KWRegularityImports KWA3CoreIBP
open KWA3WeakProduct KWA3LocalSmoothTests KWA3EuclideanCoordinates KWWeakPrincipal
open MeasureTheory Set
open scoped ContDiff

theorem scalarTest_const_mul (f : Point→ℝ) (hf : scalarTest f) (c : ℝ) :
    scalarTest (fun p=>c*f p) := scalarTest_mul _ contDiffOn_const f hf

theorem scalarTest_sum {I : Type*} [Fintype I] (f : I→Point→ℝ)
    (hf : ∀a,scalarTest (f a)) : scalarTest (fun p=>∑a,f a p) := by
  let K : Set Point := ⋃a,tsupport (f a)
  have hK : IsCompact K := isCompact_iUnion fun a=>(hf a).2.1
  have ht : tsupport (fun p=>∑a,f a p)⊆K := by
    apply closure_minimal ?_ hK.isClosed
    intro p hp
    by_contra hn
    have hz (a : I) : f a p=0 := by
      by_contra ha
      exact hn (mem_iUnion.mpr ⟨a,subset_tsupport (f a) ha⟩)
    exact hp (by simp [hz])
  refine ⟨ContDiff.sum (fun a _=>(hf a).1),
    hK.of_isClosed_subset (isClosed_tsupport _) ht,?_⟩
  exact ht.trans (iUnion_subset fun a=>(hf a).2.2)

@[simp] theorem fieldPack_vectorDerivative (phi : Point→EuclideanState)
    (i : Fin 4) (p : Point) (c : Fin 8) (k : Fin 3) :
    fieldPack (vectorDerivative phi i p) (c,k)=D (fun q=>phi q (fieldIndex c k)) i p := rfl

theorem dirac_component (phi : Point→EuclideanState) (p : Point)
    (r : Fin 8) (k : Fin 3) :
    dirac phi p (r,k)=∑i : Fin 4,∑c : Fin 8,
      KWPrincipalSymbol.symbol i r c*D (fun q=>phi q (fieldIndex c k)) i p := by
  simp only [dirac,principalVec,Finset.sum_apply,symbolAction,rowsPack]
  rfl

theorem dirac_component_test (phi : Point→EuclideanState) (hphi : VectorTest phi)
    (r : Fin 8) (k : Fin 3) : scalarTest (fun p=>dirac phi p (r,k)) := by
  simp_rw [dirac_component]
  apply scalarTest_sum
  intro i
  apply scalarTest_sum
  intro c
  exact scalarTest_const_mul _ (scalarTest_derivative _ (hphi (fieldIndex c k)) i) _

def pairIntegral (dv : Point→Fin 4→Slot→ℝ) (phi : Point→EuclideanState)
    (i j : Fin 4) (a c : Fin 8) (k : Fin 3) : ℝ :=
  ∫p,dv p i (fieldSlot a k)*D (fun q=>phi q (fieldIndex c k)) j p ∂halfSpaceMeasure

theorem derivative_pair_integrable (v : Correction) (dv : Point→Fin 4→Slot→ℝ)
    (hw : HasWeakDerivatives v dv) (phi : Point→EuclideanState) (hphi : VectorTest phi)
    (i j : Fin 4) (a c : Fin 8) (k : Fin 3) :
    Integrable (fun p=>dv p i (fieldSlot a k)*D (fun q=>phi q (fieldIndex c k)) j p)
      halfSpaceMeasure :=
  (hw _ (scalarTest_derivative _ (hphi (fieldIndex c k)) j) i (fieldSlot a k)).2.1

theorem pairIntegral_symmetry (v : Correction) (dv : Point→Fin 4→Slot→ℝ)
    (hw : HasWeakDerivatives v dv) (phi : Point→EuclideanState) (hphi : VectorTest phi)
    (i j : Fin 4) (a c : Fin 8) (k : Fin 3) :
    pairIntegral dv phi i j a c k=pairIntegral dv phi j i a c k := by
  have h1 := (hw _ (scalarTest_derivative _ (hphi (fieldIndex c k)) j) i (fieldSlot a k)).2.2
  have h2 := (hw _ (scalarTest_derivative _ (hphi (fieldIndex c k)) i) j (fieldSlot a k)).2.2
  rw [D_commute _ (hphi (fieldIndex c k)).1 j i] at h1
  change _= -pairIntegral dv phi i j a c k at h1
  change _= -pairIntegral dv phi j i a c k at h2
  linarith

end KWWeakClifford
