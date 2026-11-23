import Input3SourceAction
import Input3HolderJoint
import Mathlib.MeasureTheory.Integral.Pi

set_option autoImplicit false
open MeasureTheory Set KWTargetPerturbation Input3PhysicalKernel
open Input3HolderRadial Input3HolderSlice Input3HolderJoint
namespace Input3SourceBand

def heightBand (a b : ℝ) : Set Point := (fun p : Point => p 3) ⁻¹' Icc a b

theorem heightBand_meas (a b : ℝ) : MeasurableSet (heightBand a b) :=
  measurableSet_Icc.preimage (measurable_pi_apply _)

private noncomputable abbrev E := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) (Fin.last 3)).symm

private theorem eval (p : ℝ × Space) : E p = pt p.2 p.1 := by
  change (Fin.last 3).insertNth (α := fun _ : Fin 4 => ℝ) p.1 p.2 = Fin.snoc (α := fun _ : Fin 4 => ℝ) p.2 p.1
  exact Fin.insertNth_last' _ _

theorem cell_meas : MeasurableSet sourceCell := by
  have h1 : MeasurableSet {q : Point | ∀ j : Fin 3, q j.castSucc ∈ Ico (-3:ℝ) 3} := by
    rw [Set.setOf_forall]
    exact MeasurableSet.iInter (fun j : Fin 3 => measurableSet_Ico.preimage (measurable_pi_apply j.castSucc))
  exact h1.inter (measurableSet_Ioo.preimage (measurable_pi_apply (3:Fin 4)))

variable {V : Type*} [NormedAddCommGroup V]

/-- Pulling the genuine half-open source cell back through the Cartesian
coordinate split gives exactly the cube/band product, modulo null faces. -/
theorem unweighted {g : Point → V} {a b : ℝ} (ha : 0 < a) (hb : b < 4)
    (h : Integrable (fun z : ℝ × Space => g (pt z.2 z.1)) ((band a b).prod cube)) :
    IntegrableOn g (heightBand a b ∩ sourceCell) volume := by
  let S : Set Space := univ.pi (fun _ : Fin 3 => Ico (-3:ℝ) 3)
  have hvol : volume.restrict (CubeOrthogonality1160.Q 3) = volume.restrict S := by
    rw [CubeOrthogonality1160.Q_eq,volume_pi]
    exact Measure.restrict_congr_set (Measure.ae_eq_set_pi (fun _ _ => Ioo_ae_eq_Ico))
  have hpre : E ⁻¹' (heightBand a b ∩ sourceCell) = Icc a b ×ˢ S := by
    ext z
    change (E z ∈ heightBand a b ∧ E z ∈ sourceCell) ↔ z.1 ∈ Icc a b ∧ z.2 ∈ S
    rw [eval]
    simp only [heightBand,mem_preimage,pt_height,sourceCell,mem_setOf_eq,pt,Fin.snoc_castSucc,
      S,Set.mem_pi,mem_univ,true_implies,mem_Ico]
    constructor
    · rintro ⟨hh,hr,_⟩; exact ⟨hh,hr⟩
    · rintro ⟨hh,hr⟩; exact ⟨hh,hr,ha.trans_le hh.1,hh.2.trans_lt hb⟩
  have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) (Fin.last 3)).symm
  apply (hmp.integrableOn_comp_preimage E.measurableEmbedding).mp
  rw [hpre]
  change Integrable (g ∘ E) (((volume : Measure ℝ).prod volume).restrict (Icc a b ×ˢ S))
  rw [← Measure.prod_restrict,← hvol]
  simpa only [Function.comp_def,eval] using h

/-- On an interior height band the literal source density is bounded by 1/a. -/
theorem source [NormedSpace ℝ V] [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]
    {g : Point → V} {a b : ℝ} (ha : 0 < a) (hb : b < 4)
    (hg : Measurable g)
    (h : Integrable (fun z : ℝ × Space => g (pt z.2 z.1)) ((band a b).prod cube))
    :
    IntegrableOn g (heightBand a b) sourceMeasure := by
  have hv := unweighted ha hb h
  unfold IntegrableOn sourceMeasure
  rw [restrict_withDensity (heightBand_meas a b),Measure.restrict_restrict (heightBand_meas a b)]
  apply (integrable_withDensity_iff_integrable_smul'
    (ENNReal.measurable_ofReal.comp (measurable_pi_apply (3:Fin 4)).inv)
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))).mpr
  have hdom := hv.norm.const_mul a⁻¹
  refine hdom.mono' ((ENNReal.measurable_toReal.comp
    (ENNReal.measurable_ofReal.comp (measurable_pi_apply (3:Fin 4)).inv)).aestronglyMeasurable.smul
      hg.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem ((heightBand_meas a b).inter cell_meas)] with q hq
  have hy : a ≤ q 3 := hq.1.1
  have hy0 := ha.trans_le hy
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg,Function.comp_apply,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hy0.le),abs_of_nonneg (inv_nonneg.mpr hy0.le)]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ ha hy) (norm_nonneg _)

end Input3SourceBand
