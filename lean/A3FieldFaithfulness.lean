import A3WeightNormalization
import Mathlib.MeasureTheory.Measure.OpenPos

/-! The actual Hardy slots identify the smooth physical field on H.
There is no claim that a finite-energy field lies in the core closure. -/
noncomputable section
namespace KWA3FieldFaithfulness
open KWTargetPerturbation KWTargetEnergy KWRegularityImports
open MeasureTheory Set Filter

private theorem weight_ne_zero (nu:ℝ) (p:Point) (hp:p∈halfSpace) :
    weight nu (p 3)≠0 := by
  have hy:0<p 3:=hp
  exact ne_of_gt (Real.rpow_pos_of_pos (div_pos hy (by linarith)) nu)

/-- Equality of normalized Hardy/derivative representatives entails a.e.
equality of the actual field values. No derivative regularity is assumed. -/
theorem represented_fields_ae_eq (nu:ℝ) (v w:Correction) (X:JetL2)
    (hv:Represents nu v X) (hw:Represents nu w X) :
    correctionValue v=ᵐ[halfSpaceMeasure]correctionValue w := by
  have hH:MeasurableSet (halfSpace:Set Point):=
    (isOpen_lt continuous_const (continuous_apply 3)).measurableSet
  filter_upwards [hv,hw,ae_restrict_mem hH] with p hvr hwr hp
  have hj:energyJet nu v p=energyJet nu w p:=hvr.symm.trans hwr
  have hy:p 3≠0:=ne_of_gt hp
  have hn:(weight nu (p 3))⁻¹≠0:=inv_ne_zero (weight_ne_zero nu p hp)
  apply Prod.ext
  · funext i k
    have hh:=congrArg (fun z:JetValue=>z (0,0,i,k)) hj
    have he:((weight nu (p 3))⁻¹*v.1 p i k)/p 3=
        ((weight nu (p 3))⁻¹*w.1 p i k)/p 3 := by
      simpa only [energyJet_hardy,coefficient,weightedCorrection,if_pos rfl] using hh
    exact (mul_left_cancel₀ hn) ((div_left_inj' hy).mp he)
  · funext i k
    have hh:=congrArg (fun z:JetValue=>z (0,1,i,k)) hj
    have he:((weight nu (p 3))⁻¹*v.2 p i k)/p 3=
        ((weight nu (p 3))⁻¹*w.2 p i k)/p 3 := by
      simpa [energyJet_hardy,coefficient,weightedCorrection] using hh
    exact (mul_left_cancel₀ hn) ((div_left_inj' hy).mp he)

/-- Exactly the target's pointwise EqOn notion; values outside the open
half-space are deliberately not identified. -/
theorem represented_fields_eqOn (nu:ℝ) (v w:Correction) (X:JetL2)
    (hv:Represents nu v X) (hw:Represents nu w X)
    (hvs:SmoothCorrection v) (hws:SmoothCorrection w) : AgreeOnHalfSpace v w := by
  have hopen:IsOpen (halfSpace:Set Point):=isOpen_lt continuous_const (continuous_apply 3)
  exact MeasureTheory.Measure.eqOn_of_ae_eq (represented_fields_ae_eq nu v w X hv hw)
    hvs.continuousOn hws.continuousOn (by rw [hopen.interior_eq]; exact subset_closure)

theorem represented_fields_of_equal_carriers (nu:ℝ) (v w:Correction)
    (X Y:EnergyCarrier nu) (hv:Represents nu v X.val) (hw:Represents nu w Y.val)
    (he:X=Y) (hvs:SmoothCorrection v) (hws:SmoothCorrection w) :
    AgreeOnHalfSpace v w := by
  subst Y
  exact represented_fields_eqOn nu v w X.val hv hw hvs hws

end KWA3FieldFaithfulness
