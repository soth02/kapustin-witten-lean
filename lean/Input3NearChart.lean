import Input3SourceCutoffs
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Pi
open MeasureTheory Set KWTargetPerturbation Input3PhysicalKernel
open scoped ENNReal
set_option autoImplicit false
namespace Input3NearVolume

abbrev E := EuclideanSpace ℝ (Fin 4)

private theorem wrap_preserving (a : ℝ) :
    MeasurePreserving (fun z : ℝ => toIocMod (by norm_num : 0 < (6:ℝ)) (-3) (a-z))
      (volume.restrict (Ico (-3) 3)) (volume.restrict (Ioc (-3) 3)) := by
  haveI : Fact (0 < (6:ℝ)) := ⟨by norm_num⟩
  let c := fun z : ℝ => (z : AddCircle (6:ℝ))
  let b := fun z : AddCircle (6:ℝ) => ((AddCircle.measurableEquivIoc 6 (-3) z).val : ℝ)
  have hc : MeasurePreserving c (volume.restrict (Ioc (-3) 3)) volume := by
    convert AddCircle.measurePreserving_mk 6 (-3) using 1; norm_num
  have hb : Measurable b := measurable_subtype_coe.comp (AddCircle.measurableEquivIoc 6 (-3)).measurable
  have he (z : ℝ) : b (c z) = toIocMod (by norm_num : (0:ℝ)<6) (-3) z := rfl
  have hbc : MeasurePreserving b volume (volume.restrict (Ioc (-3:ℝ) 3)) := by
    refine ⟨hb, ?_⟩
    rw [← hc.map_eq,Measure.map_map hb hc.measurable]
    calc
      _ = Measure.map id (volume.restrict (Ioc (-3:ℝ) 3)) := by
        apply Measure.map_congr
        filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with z hz
        exact (he z).trans ((toIocMod_eq_self _).mpr (by convert hz using 1; norm_num))
      _ = _ := Measure.map_id
  have hv : volume.restrict (Ico (-3:ℝ) 3) = volume.restrict (Ioc (-3:ℝ) 3) :=
    Measure.restrict_congr_set Ico_ae_eq_Ioc
  rw [hv]
  exact hbc.comp ((Measure.measurePreserving_sub_left volume (c a)).comp hc)

noncomputable def sourceSide (i : Fin 4) : Set ℝ := if i = 3 then univ else Ico (-3) 3
noncomputable def targetSide (i : Fin 4) : Set ℝ := if i = 3 then univ else Ioc (-3) 3
noncomputable def wrapped (p q : Point) : Point := fun i => if i = 3 then p i - q i
  else toIocMod (by norm_num : 0 < (6:ℝ)) (-3) (p i - q i)

theorem source_subset : sourceCell ⊆ univ.pi sourceSide := by
  intro q h i _
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [sourceSide]
  · simpa [sourceSide,show j.castSucc ≠ (3:Fin 4) from Fin.ne_of_lt (Fin.castSucc_lt_last j)] using h.1 j

theorem wrapped_preserving (p : Point) : MeasurePreserving (wrapped p)
    (volume.restrict (univ.pi sourceSide)) (volume.restrict (univ.pi targetSide)) := by
  rw [volume_pi,Measure.restrict_pi_pi,Measure.restrict_pi_pi]
  apply measurePreserving_pi (f := fun i (z : ℝ) => if i = (3:Fin 4) then p i-z else toIocMod (by norm_num : (0:ℝ)<6) (-3) (p i-z)) (fun i => (volume : Measure ℝ).restrict (sourceSide i)) (fun i => (volume : Measure ℝ).restrict (targetSide i))
  intro i
  by_cases h : i = 3
  · simpa only [wrapped,sourceSide,targetSide,if_pos h,Measure.restrict_univ] using
      Measure.measurePreserving_sub_left (volume : Measure ℝ) (p i)
  · simpa only [wrapped,sourceSide,targetSide,if_neg h] using wrap_preserving (p i)

noncomputable def asEuclidean : Point ≃ᵐ E := (EuclideanSpace.measurableEquiv (Fin 4)).symm

theorem asEuclidean_preserving : MeasurePreserving asEuclidean := (EuclideanSpace.volume_preserving_measurableEquiv _).symm

theorem radius_norm (p q : Point) : rT p q = ‖asEuclidean (wrapped p q)‖ := by
  unfold rT
  rw [EuclideanSpace.norm_eq]
  apply congrArg Real.sqrt
  rw [Fin.sum_univ_castSucc (fun i : Fin 4 => ‖asEuclidean (wrapped p q) i‖ ^ 2)]
  change _ = (∑ j : Fin 3, ‖wrapped p q j.castSucc‖ ^ 2) + ‖wrapped p q 3‖ ^ 2
  have hn (j : Fin 3) : j.castSucc ≠ (3:Fin 4) := Fin.ne_of_lt (Fin.castSucc_lt_last j)
  simp [wrapped,hn,Real.norm_eq_abs,sq_abs]

theorem height_le_radius (p q : Point) : |p 3-q 3| ≤ rT p q := by
  unfold rT
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact le_add_of_nonneg_left (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

end Input3NearVolume
