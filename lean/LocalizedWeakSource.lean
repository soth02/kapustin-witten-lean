import ActualPrincipalAE
import WeakActualField

noncomputable section
set_option autoImplicit false
namespace KWLocalizedWeakSource
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWRegularityImports
open KWA3EuclideanCoordinates KWA3EuclideanInteriorEntry KWA3EnergyCarrier
open KWA3PhysicalWeakField KWA3ConstantPrincipalRows KWA3CoreIBP KWA3SmoothCoreTools
open KWWeakClifford KWActualPrincipalAE KWWeakActualField KWWeakScalar
open MeasureTheory Set Filter

/-- The positive cutoff commutator retains the actual 8×3 symbol. -/
def cutoffSymbol (chi : Point→ℝ) (v : Correction) (p : Point) : EuclideanRows :=
  principalVec (fun i=>D chi i p • fieldVector v p)

def localizedSource (chi : Point→ℝ) (B v : Correction) (p : Point) : EuclideanRows :=
  chi p • actualForce B v p + cutoffSymbol chi v p

theorem coefficient_slotOfField (v : Correction) (p : Point) (a : FieldIndex) :
    coefficient v p (slotOfField a)=fieldVector v p a := by
  rcases a with ⟨b,i,k⟩
  cases b <;> simp [slotOfField,coefficient,fieldVector,euclideanState_apply,correctionValue]

theorem principalVec_add (J K : Fin 4→EuclideanState) :
    principalVec (fun i=>J i+K i)=principalVec J+principalVec K := by
  change (∑i : Fin 4,axisMap i (J i+K i))=_
  simp only [map_add,Finset.sum_add_distrib]
  rfl

theorem principalVec_smul (a : ℝ) (J : Fin 4→EuclideanState) :
    principalVec (fun i=>a•J i)=a•principalVec J := by
  change (∑i : Fin 4,axisMap i (a•J i))=_
  simp only [map_smul,←Finset.smul_sum]
  rfl

theorem localized_gradient_product (chi : Point→ℝ) (v : Correction)
    (dv : Point→Fin 4→Slot→ℝ) (p : Point) (i : Fin 4) :
    weakGradient (localizedWeakDerivative chi v dv) p i=
      chi p • weakGradient dv p i + D chi i p • fieldVector v p := by
  ext a
  change chi p*dv p i (slotOfField a)+D chi i p*coefficient v p (slotOfField a)=_
  rw [coefficient_slotOfField]
  rfl

/-- A finite product identity, before using any equation. -/
theorem localized_principal_product (chi : Point→ℝ) (v : Correction)
    (dv : Point→Fin 4→Slot→ℝ) (p : Point) :
    rowsPack (constantPrincipal (localizedWeakDerivative chi v dv) p)=
      chi p • principalVec (weakGradient dv p)+cutoffSymbol chi v p := by
  rw [←principalVec_actual]
  change principalVec (fun i=>weakGradient (localizedWeakDerivative chi v dv) p i)=_
  simp_rw [localized_gradient_product]
  rw [principalVec_add,principalVec_smul]
  rfl

theorem localizedSource_zero_off (chi : Point→ℝ) (hchi : scalarTest chi)
    (B v : Correction) (p : Point) (hp : p∉tsupport chi) : localizedSource chi B v p=0 := by
  ext a
  simp [localizedSource,cutoffSymbol,scalar_cutoff_zero chi p hp,
    scalar_cutoff_derivative_zero chi hchi.1 _ p hp,principalVec,symbolAction,fieldPack,rowsPack]

theorem localizedSource_support (chi : Point→ℝ) (hchi : scalarTest chi)
    (B v : Correction) : Function.support (localizedSource chi B v)⊆tsupport chi := by
  intro p hp
  by_contra hn
  exact hp (localizedSource_zero_off chi hchi B v p hn)

/-- The cutoff product equation is a whole-space almost-everywhere identity.
Outside H both cutoff terms vanish, so no field equation there is supplied. -/
theorem actual_localized_source_eq_ae (d : Data) (s : Amplitude) (nu : ℝ)
    (hnu : 0≤nu) (X : EnergyCarrier nu) (he : EuclideanEntry d s nu hnu X)
    (chi : Point→ℝ) (hchi : scalarTest chi) :
    (fun p=>rowsPack (constantPrincipal (localizedWeakDerivative chi (physicalField d s nu X)
      (physicalWeakDerivative d s nu hnu X)) p))=ᵐ[volume]
      localizedSource chi (approximation d s) (physicalField d s nu X) := by
  have ha := actual_principal_eq_force_ae d s nu hnu X he
  have ha' : ∀ᵐp ∂volume,p∈halfSpace→
      principalVec (weakGradient (physicalWeakDerivative d s nu hnu X) p)=
        actualForce (approximation d s) (physicalField d s nu X) p :=
    (ae_restrict_iff' halfSpace_open.measurableSet).mp ha
  filter_upwards [ha'] with p hp
  rw [localized_principal_product]
  by_cases hH : p∈halfSpace
  · rw [hp hH]
    rfl
  · have hn : p∉tsupport chi := fun ht=>hH (hchi.2.2 ht)
    simp [localizedSource,scalar_cutoff_zero chi p hn]

end KWLocalizedWeakSource
