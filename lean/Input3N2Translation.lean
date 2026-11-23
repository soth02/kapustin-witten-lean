import Input3NearActionSuppliers
import Input3NearShells
import Mathlib.Analysis.Fourier.AddCircle
open MeasureTheory Set KWTargetPerturbation Input3PhysicalKernel Input3Shell
set_option autoImplicit false
namespace Input3N2

private theorem hor (j : Fin 3) : j.castSucc ≠ (3:Fin 4) := Fin.ne_of_lt (Fin.castSucc_lt_last j)

private theorem wrap_add_preserving (t : ℝ) :
    MeasurePreserving (fun z : ℝ => wrap (z+t))
      (volume.restrict (Ioc (-3) 3)) (volume.restrict (Ioc (-3) 3)) := by
  haveI : Fact (0 < (6:ℝ)) := ⟨by norm_num⟩
  let c := fun z : ℝ => (z : AddCircle (6:ℝ))
  let b := fun z : AddCircle (6:ℝ) => ((AddCircle.measurableEquivIoc 6 (-3) z).val : ℝ)
  have hc : MeasurePreserving c (volume.restrict (Ioc (-3) 3)) volume := by
    convert AddCircle.measurePreserving_mk 6 (-3) using 1; norm_num
  have hb : Measurable b := measurable_subtype_coe.comp (AddCircle.measurableEquivIoc 6 (-3)).measurable
  have he (z : ℝ) : b (c z) = wrap z := rfl
  have hbc : MeasurePreserving b volume (volume.restrict (Ioc (-3:ℝ) 3)) := by
    refine ⟨hb, ?_⟩
    rw [← hc.map_eq,Measure.map_map hb hc.measurable]
    calc
      _ = Measure.map id (volume.restrict (Ioc (-3:ℝ) 3)) := by
        apply Measure.map_congr
        filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with z hz
        exact (he z).trans ((toIocMod_eq_self _).mpr (by convert hz using 1; norm_num))
      _ = _ := Measure.map_id
  exact hbc.comp ((measurePreserving_add_right volume (c t)).comp hc)

noncomputable def shift (j : Fin 3) (t : ℝ) (q : Point) : Point :=
  fun i => if i = j.castSucc then wrap (q i + t) else q i

theorem shift_height (j : Fin 3) (t : ℝ) (q : Point) : shift j t q 3 = q 3 := by
  simp [shift,Ne.symm (hor j)]

private noncomputable def sides (i : Fin 4) : Set ℝ := if i=3 then Ioo 0 4 else Ioc (-3) 3

private theorem product_cell : volume.restrict sourceCell = Measure.pi (fun i => volume.restrict (sides i)) := by
  let old (i : Fin 4) : Set ℝ := if i=3 then Ioo 0 4 else Ico (-3) 3
  have he : sourceCell = univ.pi old := by
    ext q
    constructor
    · intro h i _
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [old,show Fin.last 3 = (3:Fin 4) from rfl,if_pos rfl] using h.2
      · simpa only [old,if_neg (hor j)] using h.1 j
    · intro h
      exact ⟨fun j => (by simpa only [old,if_neg (hor j)] using h j.castSucc trivial),by simpa only [old,if_pos rfl] using h (3:Fin 4) trivial⟩
  rw [he,volume_pi,Measure.restrict_pi_pi]
  congr 1
  funext i
  by_cases h : i=3
  · simp [old,sides,h]
  · simp only [old,sides,if_neg h]
    exact Measure.restrict_congr_set Ico_ae_eq_Ioc

theorem shift_source (j : Fin 3) (t : ℝ) : MeasurePreserving (shift j t) sourceMeasure sourceMeasure := by
  let μ := volume.restrict sourceCell
  let w (q : Point) := ENNReal.ofReal (q 3)⁻¹
  have hw : Measurable w := ENNReal.measurable_ofReal.comp (measurable_pi_apply (3:Fin 4)).inv
  have h : MeasurePreserving (shift j t) μ μ := by
    dsimp only [μ]
    rw [product_cell]
    apply measurePreserving_pi (f := fun (i : Fin 4) (z : ℝ) => if i=j.castSucc then wrap (z+t) else z)
      (fun i => (volume : Measure ℝ).restrict (sides i)) (fun i => (volume : Measure ℝ).restrict (sides i))
    intro i
    by_cases hi : i=j.castSucc
    · subst i
      simpa only [if_pos rfl,sides,if_neg (hor j)] using wrap_add_preserving t
    · simpa only [if_neg hi] using MeasurePreserving.id (volume.restrict (sides i))
  refine ⟨h.measurable,?_⟩
  ext S hS
  change (μ.withDensity w).map _ S = μ.withDensity w S
  rw [Measure.map_apply h.measurable hS,withDensity_apply w (h.measurable hS),withDensity_apply w hS]
  convert (h.restrict_preimage hS).lintegral_comp hw using 1
  simp only [w,shift_height]

end Input3N2
