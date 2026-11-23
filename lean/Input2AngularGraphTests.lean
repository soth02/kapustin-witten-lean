import Input2Knot1Controls1630Consumer
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Complete

open KWSeamm280 KWSzaHtail258 Input2PolarTensorCore946 Set MeasureTheory Filter
open scoped ENNReal Topology
set_option autoImplicit false
noncomputable section
namespace Input2AngularGraph

abbrev σ := ((volume : Measure Euc3).toSphere).restrict {n : Sphere3 | 0 < (n:Euc3) 2}
abbrev K := Lp CValue 2 σ
abbrev Op := K →ₗ.[ℂ] K
def weighted (v : K) : Sphere3→CValue := fun n => ((n:Euc3) 2)⁻¹ • v n

theorem weighted_meas (v : K) : AEStronglyMeasurable (weighted v) σ := by
  have hc : Continuous (fun n : Sphere3 => (n:Euc3) 2) := (EuclideanSpace.proj (𝕜:=ℝ) (2:Fin 3)).continuous.comp continuous_subtype_val
  exact hc.measurable.inv.aestronglyMeasurable.smul (Lp.memLp v).aestronglyMeasurable

theorem graph_approx (T : Op) (hT : T.IsClosable) (v : T.closure.domain) :
    ∃ w : ℕ→T.domain, Tendsto (fun n => (w n:K)) atTop (𝓝 (v:K)) ∧
      Tendsto (fun n => T (w n)) atTop (𝓝 (T.closure v)) := by
  have hm : ((v:K),T.closure v)∈T.graph.topologicalClosure := hT.graph_closure_eq_closure_graph.symm ▸ T.closure.mem_graph v
  rw [←SetLike.mem_coe,Submodule.topologicalClosure_coe,mem_closure_iff_seq_limit] at hm
  obtain ⟨a,ha,hl⟩ := hm
  choose w h1 h2 using fun n => (LinearPMap.mem_graph_iff T).mp (ha n)
  refine ⟨w,?_,?_⟩
  · simpa only [h1] using (continuous_fst.tendsto ((v:K),T.closure v)).comp hl
  · simpa only [h2] using (continuous_snd.tendsto ((v:K),T.closure v)).comp hl

/-- A uniform inverse-height estimate on the physical core, at the same constant, gives
actual membership and a norm bound for the whole minimal closed graph. -/
theorem weighted_closure (T : Op) (hT : T.IsClosable) (C : ℝ) (hC : 0≤C)
    (hcore : ∀ v : T.domain, eLpNorm (weighted (v:K)) 2 σ ≤ ENNReal.ofReal (C*(‖T v‖+‖(v:K)‖))) :
    ∀ v : T.closure.domain, ∃ hm : MemLp (weighted (v:K)) 2 σ,
      ‖hm.toLp (weighted (v:K))‖ ≤ C*(‖T.closure v‖+‖(v:K)‖) := by
  intro v
  obtain ⟨w,hw,hB⟩ := graph_approx T hT v
  obtain ⟨ns,hm,ha⟩ := (tendstoInMeasure_of_tendsto_Lp hw).exists_seq_tendsto_ae
  have lim := (hB.norm.add hw.norm).const_mul C
  have hh := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (lim.comp hm.tendsto_atTop)
  have hp : ∀ᵐ n ∂σ, Tendsto (fun j => weighted (w (ns j):K) n) atTop (𝓝 (weighted (v:K) n)) := by
    filter_upwards [ha] with n hn
    exact hn.const_smul _
  have h := (Lp.eLpNorm_lim_le_liminf_eLpNorm (p:=2)
    (fun j => weighted_meas (w (ns j):K)) (weighted (v:K)) hp).trans
    (liminf_le_liminf (Eventually.of_forall (fun j => hcore (w (ns j)))))
  have hl : eLpNorm (weighted (v:K)) 2 σ ≤ ENNReal.ofReal (C*(‖T.closure v‖+‖(v:K)‖)) := by
    exact h.trans_eq hh.liminf_eq
  have hmem : MemLp (weighted (v:K)) 2 σ := ⟨weighted_meas _,hl.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hmem,?_⟩
  rw [Lp.norm_toLp]
  simpa only [ENNReal.toReal_ofReal (mul_nonneg hC (add_nonneg (norm_nonneg _) (norm_nonneg _)))] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hl

end Input2AngularGraph
