import A3TransverseSymmetry
import A3CoreIBP

noncomputable section
namespace KWA3PrincipalCross
open KWTargetPerturbation KWTargetEnergy KWRegularityImports KWA2CoreSobolev
open KWStaticKWAlgebra KWOperatorConjugation
open KWStaticKWDerivatives (coordDeriv)
open KWAlignedAugmentedSource KWPrincipalSymbol KWA3OutputL2
open KWA3StaticTimeSplit KWA3TransverseSymmetry KWA3CoreIBP
open MeasureTheory Set
open scoped ContDiff InnerProductSpace

def valueSlot (r : Fin 8) (k : Fin 3) : Slot :=
  ![(0,0,k),(0,1,k),(0,2,k),(0,3,k),(1,0,k),(1,1,k),(1,2,k),(1,3,k)] r

theorem coefficient_valueSlot (u : Correction) (p : Point) (r : Fin 8) (k : Fin 3) :
    coefficient u p (valueSlot r k)=fieldValue (u.1 p) (u.2 p) r k := by
  fin_cases r <;> rfl

def valueDerivative (u : Correction) (i : Fin 4) (p : Point) : Value :=
  fun r k => coordDeriv (fun q => coefficient u q (valueSlot r k)) p i

theorem valueDerivative_zero (u : Correction) (p : Point) :
    valueDerivative u 0 p=timeDerivative u p := by
  ext r k
  fin_cases r <;> rfl

def principalPart (u : Correction) (p : Point) : Value :=
  KWA3StaticTimeSplit.normalize (orderedRows 0 0 0 0 (spatialDerivatives u.1 p) (spatialDerivatives u.2 p))

set_option maxHeartbeats 0 in
private theorem principal_finite (da db : Jets) :
    KWA3StaticTimeSplit.normalize (orderedRows 0 0 0 0 (fun i a k => if i=0 then 0 else da i a k)
      (fun i a k => if i=0 then 0 else db i a k))=
    ∑ j : Fin 3, matrixAction (spatialSymbol j) (fieldValue (da j.succ) (db j.succ)) := by
  have bz (v : Vec) : bracket 0 v=0 := by ext k; fin_cases k <;> simp [bracket]
  have b0 (v : Vec) : bracket v 0=0 := by ext k; fin_cases k <;> simp [bracket]
  simp only [normalized_spatial_symbol]
  ext r k
  fin_cases r <;>
    simp [KWA3StaticTimeSplit.normalize,orderedRows,connectionJets,higgsJets,fieldValue,
      linearQ,linearC,linearB,linearG,gaugeS,cov,hodge,bz,b0,
      Fin.sum_univ_succ,Matrix.vecHead,Matrix.vecTail] <;> ring

theorem principalPart_symbols (u : Correction) (p : Point) :
    principalPart u p=∑ j : Fin 3, matrixAction (spatialSymbol j) (valueDerivative u j.succ p) := by
  unfold principalPart spatialDerivatives
  rw [principal_finite]
  apply Finset.sum_congr rfl
  intro j _
  congr 1

theorem derivative_product_integrable (u : Correction) (hu : Core u)
    (r c : Fin 8) (k : Fin 3) (i j : Fin 4) :
    Integrable (fun p => valueDerivative u i p r k*valueDerivative u j p c k)
      halfSpaceMeasure := by
  obtain ⟨hf,hfc,_⟩ := coefficient_core u hu (valueSlot r k)
  obtain ⟨hg,hgc,_⟩ := coefficient_core u hu (valueSlot c k)
  have hcomp : HasCompactSupport (fun p => D (fun q => coefficient u q (valueSlot r k)) i p *
      D (fun q => coefficient u q (valueSlot c k)) j p) :=
    (D_compact _ hf hfc i).mono (by intro p hp hz; exact hp (by simp [hz]))
  exact ((D_smooth _ hf i).continuous.mul (D_smooth _ hg j).continuous).integrable_of_hasCompactSupport
    hcomp |>.mono_measure Measure.restrict_le_self

def exchangeIntegral (u : Correction) (j : Fin 3) (r c : Fin 8) (k : Fin 3) : ℝ :=
  ∫ p, valueDerivative u 0 p r k*valueDerivative u j.succ p c k ∂halfSpaceMeasure

theorem exchangeIntegral_symm (u : Correction) (hu : Core u) (j : Fin 3)
    (r c : Fin 8) (k : Fin 3) : exchangeIntegral u j r c k=exchangeIntegral u j c r k := by
  exact sub_eq_zero.mp (core_antisymmetric_pair_halfSpace u hu (valueSlot r k) (valueSlot c k) j.succ)


theorem finite_contraction_zero (u : Correction) (hu : Core u) (j : Fin 3) (k : Fin 3) :
    (∑ r : Fin 8, ∑ c : Fin 8, spatialSymbol j r c*exchangeIntegral u j r c k)=0 := by
  have hs (r c : Fin 8) : spatialSymbol j c r= -spatialSymbol j r c :=
    congrFun (congrFun (spatialSymbol_skew j) r) c
  have he : (∑ r : Fin 8, ∑ c : Fin 8, spatialSymbol j r c*exchangeIntegral u j r c k)=
      -(∑ r : Fin 8, ∑ c : Fin 8, spatialSymbol j r c*exchangeIntegral u j r c k) := by
    calc
      _=∑ c : Fin 8, ∑ r : Fin 8, spatialSymbol j r c*exchangeIntegral u j r c k := Finset.sum_comm
      _=∑ c : Fin 8, ∑ r : Fin 8, -(spatialSymbol j c r*exchangeIntegral u j c r k) := by
        apply Finset.sum_congr rfl
        intro c _
        apply Finset.sum_congr rfl
        intro r _
        rw [hs c r,exchangeIntegral_symm u hu j r c k,neg_mul]
      _= _ := by simp only [Finset.sum_neg_distrib]
  linarith

def crossEntry (u : Correction) (j : Fin 3) (k : Fin 3) (r c : Fin 8) (p : Point) : ℝ :=
  spatialSymbol j r c*(valueDerivative u 0 p r k*valueDerivative u j.succ p c k)

theorem crossEntry_integrable (u : Correction) (hu : Core u) (j : Fin 3) (k : Fin 3)
    (r c : Fin 8) : Integrable (crossEntry u j k r c) halfSpaceMeasure :=
  (derivative_product_integrable u hu r c k 0 j.succ).const_mul _

theorem pair_symbol_expansion (u : Correction) (j : Fin 3) (p : Point) :
    pairing (valueDerivative u 0 p) (matrixAction (spatialSymbol j) (valueDerivative u j.succ p))=
    ∑ k : Fin 3, ∑ r : Fin 8, ∑ c : Fin 8, crossEntry u j k r c p := by
  rw [pairing,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro r _
  simp only [matrixAction,Finset.mul_sum,crossEntry]
  apply Finset.sum_congr rfl
  intro c _
  ring

theorem symbol_cross_integrable (u : Correction) (hu : Core u) (j : Fin 3) :
    Integrable (fun p => pairing (valueDerivative u 0 p)
      (matrixAction (spatialSymbol j) (valueDerivative u j.succ p))) halfSpaceMeasure := by
  simp_rw [pair_symbol_expansion]
  exact integrable_finset_sum _ (fun k _ => integrable_finset_sum _ (fun r _ =>
    integrable_finset_sum _ (fun c _ => crossEntry_integrable u hu j k r c)))

theorem symbol_cross_integral (u : Correction) (hu : Core u) (j : Fin 3) :
    (∫ p, pairing (valueDerivative u 0 p)
      (matrixAction (spatialSymbol j) (valueDerivative u j.succ p)) ∂halfSpaceMeasure)=0 := by
  simp_rw [pair_symbol_expansion]
  rw [integral_finset_sum _ (fun k _ => integrable_finset_sum _ (fun r _ =>
    integrable_finset_sum _ (fun c _ => crossEntry_integrable u hu j k r c)))]
  apply Finset.sum_eq_zero
  intro k _
  rw [integral_finset_sum _ (fun r _ => integrable_finset_sum _ (fun c _ =>
    crossEntry_integrable u hu j k r c))]
  simp_rw [integral_finset_sum _ (fun c _ => crossEntry_integrable u hu j k _ c)]
  simp only [crossEntry,integral_const_mul]
  exact finite_contraction_zero u hu j k

theorem pairing_sum_right (v : Value) (w : Fin 3 → Value) :
    pairing v (∑ j, w j)=∑ j, pairing v (w j) := by
  simp only [pairing,Finset.sum_apply,Finset.mul_sum]
  calc
    _=∑ r : Fin 8, ∑ j : Fin 3, ∑ k : Fin 3, v r k*w j r k := by
      apply Finset.sum_congr rfl
      intro r _
      exact Finset.sum_comm
    _= _ := Finset.sum_comm

theorem principal_cross_expansion (u : Correction) (p : Point) :
    pairing (timeDerivative u p) (principalPart u p)=
      ∑ j : Fin 3, pairing (valueDerivative u 0 p)
        (matrixAction (spatialSymbol j) (valueDerivative u j.succ p)) := by
  rw [principalPart_symbols,←valueDerivative_zero,pairing_sum_right]

theorem principal_cross_integrable (u : Correction) (hu : Core u) :
    Integrable (fun p => pairing (timeDerivative u p) (principalPart u p)) halfSpaceMeasure := by
  simp_rw [principal_cross_expansion]
  exact integrable_finset_sum _ (fun j _ => symbol_cross_integrable u hu j)

theorem principal_cross_integral (u : Correction) (hu : Core u) :
    (∫ p, pairing (timeDerivative u p) (principalPart u p) ∂halfSpaceMeasure)=0 := by
  simp_rw [principal_cross_expansion]
  rw [integral_finset_sum _ (fun j _ => symbol_cross_integrable u hu j)]
  exact Finset.sum_eq_zero (fun j _ => symbol_cross_integral u hu j)

theorem principal_cross_inner_integral (u : Correction) (hu : Core u) :
    (∫ p, ⟪pack (timeDerivative u p),pack (principalPart u p)⟫_ℝ ∂halfSpaceMeasure)=0 := by
  simp_rw [packed_inner]
  exact principal_cross_integral u hu

theorem packed_valueDerivative_continuous (u : Correction) (hu : Core u) (i : Fin 4) :
    Continuous (fun p => pack (valueDerivative u i p)) := by
  apply (PiLp.continuous_equiv_symm 2 _).comp
  apply continuous_pi
  intro rk
  exact (D_smooth _ (coefficient_core u hu (valueSlot rk.1 rk.2)).1 i).continuous

theorem packed_valueDerivative_compact (u : Correction) (hu : Core u) (i : Fin 4) :
    HasCompactSupport (fun p => pack (valueDerivative u i p)) := by
  let s : Set Point := ⋃ rk : Fin 8×Fin 3, tsupport (fun p => valueDerivative u i p rk.1 rk.2)
  have hc : IsCompact s := by
    apply isCompact_iUnion
    intro rk
    obtain ⟨hf,hfc,_⟩ := coefficient_core u hu (valueSlot rk.1 rk.2)
    exact D_compact _ hf hfc i
  apply HasCompactSupport.intro' hc hc.isClosed
  intro p hp
  ext rk
  change valueDerivative u i p rk.1 rk.2=0
  by_contra hs
  apply hp
  exact mem_iUnion.mpr ⟨rk, subset_closure hs⟩

theorem packed_valueDerivative_memLp (u : Correction) (hu : Core u) (i : Fin 4) :
    MemLp (fun p => pack (valueDerivative u i p)) 2 halfSpaceMeasure :=
  ((packed_valueDerivative_continuous u hu i).memLp_of_hasCompactSupport
    (packed_valueDerivative_compact u hu i)).mono_measure Measure.restrict_le_self

theorem packed_timeDerivative_memLp (u : Correction) (hu : Core u) :
    MemLp (fun p => pack (timeDerivative u p)) 2 halfSpaceMeasure := by
  simpa only [valueDerivative_zero] using packed_valueDerivative_memLp u hu 0


/-- A time-only affine field probes the spatial deletion. It is not a core field. -/
def timeAffine : Correction :=
  (fun p i k => if i=0 ∧ k=0 then p 0 else 0,0)

theorem principal_timeAffine_origin : principalPart timeAffine 0 0 0=0 := by
  have hc (i : Fin 4) : KWStaticKWDerivatives.slice (fun _ => 0) 0 i=(fun _ : ℝ => 0) := rfl
  have ht : KWStaticKWDerivatives.slice (fun q => q 0) 0 0=(fun s : ℝ => s) := rfl
  simp [principalPart,KWA3StaticTimeSplit.normalize,orderedRows,
    KWOperatorConjugation.gaugeS,KWOperatorConjugation.cov,bracket,
    spatialDerivatives,KWStaticKWReconstruction.derivatives,
    coordDeriv,KWStaticKWDerivatives.slice,timeAffine,Matrix.vecHead,Matrix.vecTail]
  simp [hc,ht]

end KWA3PrincipalCross

#print axioms KWA3PrincipalCross.principalPart_symbols
#print axioms KWA3PrincipalCross.principal_cross_integrable
#print axioms KWA3PrincipalCross.principal_cross_inner_integral
#print axioms KWA3PrincipalCross.packed_timeDerivative_memLp

#print axioms KWA3PrincipalCross.principal_timeAffine_origin
