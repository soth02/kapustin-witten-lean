import WeakEntryComponents
import WeakPrincipalPackaging
import WeakScalarLocalization
import WeakDiracAssembly

/-! Actual EuclideanEntry consumer: regularized reconstruction of a cutoff
of the same physical weak field, with all eight augmented rows and three
Lie components. No field smoothness, inverse or elliptic gain is supplied. -/
noncomputable section
set_option autoImplicit false
namespace KWWeakActualField
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWRegularityImports
open KWA3EnergyCarrier KWA3PhysicalWeakField KWA3EuclideanInteriorEntry KWA3WeakProduct
open KWA3ConstantPrincipalRows KWWeakScalar KWWeakEntry KWWeakPrincipal KWWeakDirac
open KWDiracKernel MeasureTheory Set
open scoped ContDiff

def localizedWeakDerivative (chi : Point→ℝ) (v : Correction)
    (dv : Point→Fin 4→Slot→ℝ) (p : Point) (i : Fin 4) (a : Slot) : ℝ :=
  cutoffDerivative chi v dv a i p

theorem entry_cutoff_compact_weak (d : Data) (s : Amplitude) (nu : ℝ)
    (hnu : 0≤nu) (X : EnergyCarrier nu) (hentry : EuclideanEntry d s nu hnu X)
    (chi : Point→ℝ) (hchi : scalarTest chi) (a : Slot) :
    CompactWeakScalar (cutoffValue chi (physicalField d s nu X) a)
      (cutoffDerivative chi (physicalField d s nu X)
        (physicalWeakDerivative d s nu hnu X) a) (tsupport chi) :=
  compact_weak_scalar_localization chi hchi _ _ hentry.1 a
    (fun K hK _=>entry_component_local_l2 d s nu hnu X hentry K hK a)
    (fun K hK _ i=>entry_derivative_local_l2 d s nu hnu X hentry K hK i a)

theorem cutoff_preserves_field_on_plateau (chi : Point→ℝ) (v : Correction)
    (U : Set Point) (hchi : ∀p∈U,chi p=1) :
    EqOn (correctionValue (scalarMultiply chi v)) (correctionValue v) U := by
  intro p hp
  simp only [correctionValue,scalarMultiply,hchi p hp,one_smul]

theorem actual_weak_source_integrable (d : Data) (s : Amplitude) (nu : ℝ)
    (hnu : 0≤nu) (X : EnergyCarrier nu) (hentry : EuclideanEntry d s nu hnu X)
    (chi : Point→ℝ) (hchi : scalarTest chi) (epsilon : ℝ) (he : epsilon≠0)
    (x : Point) (r a : Fin 8) (k : Fin 3) :
    Integrable (fun y=>kernel epsilon (x-y) r a*
      constantPrincipal (localizedWeakDerivative chi (physicalField d s nu X)
        (physicalWeakDerivative d s nu hnu X)) y a k) := by
  simp_rw [←weak_principal_actual]
  exact weak_source_integrable
    (fun c=>cutoffValue chi (physicalField d s nu X) (fieldSlot c k))
    (fun c=>cutoffDerivative chi (physicalField d s nu X)
      (physicalWeakDerivative d s nu hnu X) (fieldSlot c k)) (tsupport chi)
    (fun c=>entry_cutoff_compact_weak d s nu hnu X hentry chi hchi (fieldSlot c k))
    epsilon he x r a

theorem actual_weak_mass_integrable (d : Data) (s : Amplitude) (nu : ℝ)
    (hnu : 0≤nu) (X : EnergyCarrier nu) (hentry : EuclideanEntry d s nu hnu X)
    (chi : Point→ℝ) (hchi : scalarTest chi) (epsilon : ℝ) (he : epsilon≠0)
    (x : Point) (r : Fin 8) (k : Fin 3) :
    Integrable (fun y=>(4*epsilon^2/(denominator epsilon (x-y))^3)*
      cutoffValue chi (physicalField d s nu X) (fieldSlot r k) y) := by
  have hw := entry_cutoff_compact_weak d s nu hnu X hentry chi hchi (fieldSlot r k)
  apply compact_multiplier_integrable _ _ (tsupport chi) hw.value_integrable hw.compact hw.value_support
  exact continuous_const.div
    (((denominator_smooth epsilon).continuous.comp (continuous_const.sub continuous_id)).pow 3)
    (fun y=>pow_ne_zero 3 (denominator_pos epsilon he (x-y)).ne')

/-- The exact regularized identity for the actual weak field. The same
localized physical representative occurs on the right; actual localized
weak slots occur on the left. Epsilon-to-zero and Lp gains are not claimed. -/
theorem actual_weak_regularized_identity (d : Data) (s : Amplitude) (nu : ℝ)
    (hnu : 0≤nu) (X : EnergyCarrier nu) (hentry : EuclideanEntry d s nu hnu X)
    (chi : Point→ℝ) (hchi : scalarTest chi) (epsilon : ℝ) (he : epsilon≠0)
    (x : Point) (r : Fin 8) (k : Fin 3) :
    (∑a : Fin 8,∫y,kernel epsilon (x-y) r a*
      constantPrincipal (localizedWeakDerivative chi (physicalField d s nu X)
        (physicalWeakDerivative d s nu hnu X)) y a k)=
      ∫y,(4*epsilon^2/(denominator epsilon (x-y))^3)*
        cutoffValue chi (physicalField d s nu X) (fieldSlot r k) y := by
  simp_rw [←weak_principal_actual]
  exact weak_principal_reconstruction
    (fun c=>cutoffValue chi (physicalField d s nu X) (fieldSlot c k))
    (fun c=>cutoffDerivative chi (physicalField d s nu X)
      (physicalWeakDerivative d s nu hnu X) (fieldSlot c k)) (tsupport chi)
    (fun c=>entry_cutoff_compact_weak d s nu hnu X hentry chi hchi (fieldSlot c k))
    epsilon he x r

end KWWeakActualField
