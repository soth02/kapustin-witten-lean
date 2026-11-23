import Input3LocalHolderPhysical
import Input3HolderJoint
import Input3GuardNeighborhood

open MeasureTheory Set KWTargetPerturbation GmOffDiagSym159 Input3SeparatedKernel
open Input3PhysicalKernel Input3HolderSlice Input3HolderJoint
noncomputable section
namespace Input3LocalFourierL2

private theorem pt_cont : Continuous (fun z : Tangent × ℝ => pt z.1 z.2) := by
  apply continuous_pi
  intro j
  refine Fin.lastCases ?_ (fun h => ?_) j
  · simpa only [pt, Fin.snoc_last] using (continuous_snd : Continuous fun z : Tangent × ℝ => z.2)
  · simpa only [pt, Fin.snoc_castSucc] using (continuous_apply h).comp (continuous_fst : Continuous fun z : Tangent × ℝ => z.1)

private def readPair (i : Fin 5) (k l : Fin 24) (z : Point × Point) : ℝ :=
  ‖((KWXprimeU0.flat (physical i z.1 z.2 (KWXprimeU0.flat.symm (Pi.single l 1))) k : ℝ) : ℂ)‖

private theorem pair_cont (i : Fin 5) (k l : Fin 24) :
    ContinuousOn (readPair i k l) {z : Point × Point | Guard z.1 z.2} := by
  let v := KWXprimeU0.flat.symm (Pi.single l (1:ℝ))
  let G := {z : Point × Point | Guard z.1 z.2}
  have hid : ContinuousOn (fun z : Point × Point => v) G := continuousOn_const
  have happ : ContinuousOn (fun z : Point × Point => physical i z.1 z.2 v) G :=
    (Input3PhysicalKernel.continuousOn i).clm_apply hid
  have hval : ContinuousOn (fun z : Point × Point => KWXprimeU0.flat (physical i z.1 z.2 v) k) G :=
    (MWLitLprimePhysicalLinearMap772.continuous_flat_apply k).comp_continuousOn happ
  exact Complex.continuous_ofReal.norm.comp_continuousOn hval

private theorem pair_meas (i : Fin 5) (k l : Fin 24) : Measurable (readPair i k l) := by
  classical
  let G := {z : Point × Point | Guard z.1 z.2}
  have hm := (pair_cont i k l).measurable_piecewise (continuousOn_const (c := (0:ℝ))) guard_open.measurableSet
  have eq : G.piecewise (readPair i k l) (fun _ => 0) = readPair i k l := by
    funext z
    by_cases hg : Guard z.1 z.2
    · simp [G,Set.piecewise,hg]
    · simp [G,Set.piecewise,hg,readPair,offGuard _ _ _ hg]
  rw [eq] at hm
  exact hm

theorem entryNorm_measurable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (i : Fin 5) (k l : Fin 24) (Y S : X → ℝ) (R : X → Tangent)
    (hY : Continuous Y) (hS : Continuous S) (hR : Continuous R) :
    Measurable (fun x => entryNorm i (Y x) (S x) k l (R x)) := by
  have hp : Continuous (fun x => pt (R x) (Y x)) := pt_cont.comp (hR.prodMk hY)
  have hq : Continuous (fun x => pt 0 (S x)) := pt_cont.comp (continuous_const.prodMk hS)
  have hm : Measurable (readPair i k l ∘ fun x => (pt (R x) (Y x), pt 0 (S x))) :=
    (pair_meas i k l).comp (hp.prodMk hq).measurable
  simpa only [Function.comp_def, readPair, entryNorm, readout] using hm

/-- Weighted absolute integrability through the diagonal for both choices of fixed height:
    fixed source with varying output, and fixed output with varying source as required in 920. -/
theorem joint_both (c : ℝ) (hc : 0 < c) (hc2 : c < 2) {s : ℝ} (hs : c ≤ s) (hs4 : s ≤ 4-c)
    (i : Fin 5) (k l : Fin 24) :
    Integrable (Input3HolderJoint.weighted s (fun y => entryNorm i y s k l)) ((band c (4-c)).prod cube) ∧
    Integrable (Input3HolderJoint.weighted s (fun y => entryNorm i s y k l)) ((band c (4-c)).prod cube) := by
  obtain ⟨C,D,hC,hD,H⟩ := physical_slice_sq c hc hc2
  constructor
  · apply joint hs hs4 hC.le hD.le (fun y => entryNorm i y s k l) (fun _ _ => norm_nonneg _)
      (entryNorm_measurable i k l _ _ _ continuous_fst continuous_const continuous_snd).aestronglyMeasurable
    exact fun y hy hne => H i y s hy.1 hy.2 hs hs4 hne k l
  · apply joint hs hs4 hC.le hD.le (fun y => entryNorm i s y k l) (fun _ _ => norm_nonneg _)
      (entryNorm_measurable i k l _ _ _ continuous_const continuous_fst continuous_snd).aestronglyMeasurable
    intro y hy hne
    simpa only [abs_sub_comm s y] using H i s y hs hs4 hy.1 hy.2 hne.symm k l

end Input3LocalFourierL2
