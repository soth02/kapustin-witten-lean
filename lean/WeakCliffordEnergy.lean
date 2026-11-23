import WeakCliffordTests

/-! Integrated Clifford cancellation for the actual weak derivative slots.
No pointwise energy identity or second weak derivative is assumed. -/
noncomputable section
set_option autoImplicit false
namespace KWWeakClifford
open KWTargetPerturbation KWTargetEnergy KWRegularityImports KWA3CoreIBP
open KWA3WeakProduct KWA3EuclideanCoordinates KWWeakPrincipal KWDiracKernel
open MeasureTheory
open scoped InnerProductSpace

theorem sum_rotate {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (f : A→B→C→ℝ) :
    (∑a,∑b,∑c,f a b c)=∑c,∑a,∑b,f a b c := by
  calc
    _=∑a,∑c,∑b,f a b c := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _= _ := Finset.sum_comm

def crossDensity (dv : Point→Fin 4→Slot→ℝ) (phi : Point→EuclideanState)
    (i j : Fin 4) (k : Fin 3) (a c : Fin 8) (p : Point) : ℝ :=
  leftProduct i j a c*(dv p i (fieldSlot a k)*D (fun q=>phi q (fieldIndex c k)) j p)

theorem crossDensity_integrable (v : Correction) (dv : Point→Fin 4→Slot→ℝ)
    (hw : HasWeakDerivatives v dv) (phi : Point→EuclideanState) (hphi : VectorTest phi)
    (i j : Fin 4) (k : Fin 3) (a c : Fin 8) :
    Integrable (crossDensity dv phi i j k a c) halfSpaceMeasure :=
  (derivative_pair_integrable v dv hw phi hphi i j a c k).const_mul _

theorem principal_pair_expansion (dv : Point→Fin 4→Slot→ℝ)
    (phi : Point→EuclideanState) (p : Point) :
    ⟪principalVec (weakGradient dv p),dirac phi p⟫_ℝ=
      ∑i : Fin 4,∑j : Fin 4,∑k : Fin 3,∑a : Fin 8,∑c : Fin 8,
        crossDensity dv phi i j k a c p := by
  simp only [dirac,principalVec_pairing,fieldPack_weakGradient,
    fieldPack_vectorDerivative,crossDensity,mul_assoc]

theorem principal_pair_integrable (v : Correction) (dv : Point→Fin 4→Slot→ℝ)
    (hw : HasWeakDerivatives v dv) (phi : Point→EuclideanState) (hphi : VectorTest phi) :
    Integrable (fun p=>⟪principalVec (weakGradient dv p),dirac phi p⟫_ℝ) halfSpaceMeasure := by
  simp_rw [principal_pair_expansion]
  exact integrable_finset_sum _ fun i _=>integrable_finset_sum _ fun j _=>
    integrable_finset_sum _ fun k _=>integrable_finset_sum _ fun a _=>
      integrable_finset_sum _ fun c _=>crossDensity_integrable v dv hw phi hphi i j k a c

theorem principal_pair_integral (v : Correction) (dv : Point→Fin 4→Slot→ℝ)
    (hw : HasWeakDerivatives v dv) (phi : Point→EuclideanState) (hphi : VectorTest phi) :
    (∫p,⟪principalVec (weakGradient dv p),dirac phi p⟫_ℝ ∂halfSpaceMeasure)=
      ∑i : Fin 4,∑j : Fin 4,∑k : Fin 3,∑a : Fin 8,∑c : Fin 8,
        leftProduct i j a c*pairIntegral dv phi i j a c k := by
  simp_rw [principal_pair_expansion]
  have hc := crossDensity_integrable v dv hw phi hphi
  rw [integral_finset_sum _ (fun i _=>integrable_finset_sum _ fun j _=>
    integrable_finset_sum _ fun k _=>integrable_finset_sum _ fun a _=>
      integrable_finset_sum _ fun c _=>hc i j k a c)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finset_sum _ (fun j _=>integrable_finset_sum _ fun k _=>
    integrable_finset_sum _ fun a _=>integrable_finset_sum _ fun c _=>hc i j k a c)]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_finset_sum _ (fun k _=>integrable_finset_sum _ fun a _=>
    integrable_finset_sum _ fun c _=>hc i j k a c)]
  apply Finset.sum_congr rfl
  intro k _
  rw [integral_finset_sum _ (fun a _=>integrable_finset_sum _ fun c _=>hc i j k a c)]
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_finset_sum _ (fun c _=>hc i j k a c)]
  apply Finset.sum_congr rfl
  intro c _
  exact integral_const_mul _ _

theorem integrated_contraction (v : Correction) (dv : Point→Fin 4→Slot→ℝ)
    (hw : HasWeakDerivatives v dv) (phi : Point→EuclideanState) (hphi : VectorTest phi) :
    (∑i : Fin 4,∑j : Fin 4,∑k : Fin 3,∑a : Fin 8,∑c : Fin 8,
      leftProduct i j a c*pairIntegral dv phi i j a c k)=
      ∑i : Fin 4,∑k : Fin 3,∑a : Fin 8,pairIntegral dv phi i i a a k := by
  rw [sum_rotate]
  calc
    _=∑k : Fin 3,∑a : Fin 8,∑c : Fin 8,
        (if a=c then 1 else 0)*(∑i : Fin 4,pairIntegral dv phi i i a c k) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [sum_rotate]
      apply Finset.sum_congr rfl
      intro a _
      rw [sum_rotate]
      apply Finset.sum_congr rfl
      intro c _
      exact symmetric_clifford_contraction _
        (fun i j=>pairIntegral_symmetry v dv hw phi hphi i j a c k) a c
    _=∑k : Fin 3,∑a : Fin 8,∑i : Fin 4,pairIntegral dv phi i i a a k := by simp
    _= _ := sum_rotate _

theorem gradient_pair_expansion (dv : Point→Fin 4→Slot→ℝ)
    (phi : Point→EuclideanState) (p : Point) :
    (∑i : Fin 4,⟪weakGradient dv p i,vectorDerivative phi i p⟫_ℝ)=
      ∑i : Fin 4,∑k : Fin 3,∑a : Fin 8,
        dv p i (fieldSlot a k)*D (fun q=>phi q (fieldIndex a k)) i p := by
  apply Finset.sum_congr rfl
  intro i _
  rw [←fieldPack_inner,PiLp.inner_apply,Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro a _
  simp only [fieldPack_weakGradient,fieldPack_vectorDerivative]
  change D (fun q=>phi q (fieldIndex a k)) i p*dv p i (fieldSlot a k)=_
  ring

theorem gradient_pair_integrable (v : Correction) (dv : Point→Fin 4→Slot→ℝ)
    (hw : HasWeakDerivatives v dv) (phi : Point→EuclideanState) (hphi : VectorTest phi) :
    Integrable (fun p=>∑i : Fin 4,⟪weakGradient dv p i,vectorDerivative phi i p⟫_ℝ)
      halfSpaceMeasure := by
  simp_rw [gradient_pair_expansion]
  exact integrable_finset_sum _ fun i _=>integrable_finset_sum _ fun k _=>
    integrable_finset_sum _ fun a _=>derivative_pair_integrable v dv hw phi hphi i i a a k

theorem gradient_pair_integral (v : Correction) (dv : Point→Fin 4→Slot→ℝ)
    (hw : HasWeakDerivatives v dv) (phi : Point→EuclideanState) (hphi : VectorTest phi) :
    (∫p,∑i : Fin 4,⟪weakGradient dv p i,vectorDerivative phi i p⟫_ℝ ∂halfSpaceMeasure)=
      ∑i : Fin 4,∑k : Fin 3,∑a : Fin 8,pairIntegral dv phi i i a a k := by
  simp_rw [gradient_pair_expansion]
  have hd := derivative_pair_integrable v dv hw phi hphi
  rw [integral_finset_sum _ (fun i _=>integrable_finset_sum _ fun k _=>
    integrable_finset_sum _ fun a _=>hd i i a a k)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finset_sum _ (fun k _=>integrable_finset_sum _ fun a _=>hd i i a a k)]
  apply Finset.sum_congr rfl
  intro k _
  exact integral_finset_sum _ (fun a _=>hd i i a a k)

theorem weak_clifford_energy (v : Correction) (dv : Point→Fin 4→Slot→ℝ)
    (hw : HasWeakDerivatives v dv) (phi : Point→EuclideanState) (hphi : VectorTest phi) :
    (∫p,∑i : Fin 4,⟪weakGradient dv p i,vectorDerivative phi i p⟫_ℝ ∂halfSpaceMeasure)=
      ∫p,⟪principalVec (weakGradient dv p),dirac phi p⟫_ℝ ∂halfSpaceMeasure := by
  rw [gradient_pair_integral v dv hw phi hphi,principal_pair_integral v dv hw phi hphi,
    integrated_contraction v dv hw phi hphi]

end KWWeakClifford
