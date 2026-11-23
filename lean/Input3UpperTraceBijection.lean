import Input3BoundedODERegularity
import Input3PhysicalInjective
import MWLitGermPositiveFinrank888
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open KWTargetPerturbation KWXprimeU1 Set Filter
open MWLitSpModeContract784 (ModeState ModeProfileRhoBound ModeAdmissible embedModeProfile
  GermSpace EPlusSpace Amode Hmode M3Tmode PiPlusMode boundaryEval phase)
open Input3OriginalProjectors (Label band Q)
open Input3PhysicalKernel (pt pt_height)
open Input3FiniteChart (Space angle)
open Input3ImageData (chart)
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Input3ModeSurjectivity

theorem profile_zero {n : Label} {w : ℝ → ModeState} (ha : ModeAdmissible n w)
    (he : EqOn (embedModeProfile n w) 0 Q) (y : ℝ) (hy : y∈band) : w y=0 := by
  have sample (x : Space) (hx : x ∈ Input3OriginalProjectors.cell) :
      Real.cos (angle n x) • w y 0 + Real.sin (angle n x) • w y 1 = 0 := by
    have h := congrArg KWXprimeU0.flat (he (Input3FiniteChart.chart_pt hy hx))
    simpa only [embedModeProfile,LinearEquiv.apply_symm_apply,Pi.zero_apply,map_zero,phase,angle,
      pt,Fin.snoc_castSucc,Fin.snoc_last] using h
  have h0 := sample 0 (fun _ => by norm_num)
  have hz : w y 0=0 := by simpa [angle] using h0
  have hs : w y 1=0 := by
    by_cases hn : n=0
    · exact ha hn y
    obtain ⟨t,hq,ht⟩ := Input3FiniteChart.interior_quarter n hn
    simpa only [ht,Real.cos_pi_div_two,Real.sin_pi_div_two,zero_smul,one_smul,zero_add] using sample t hq
  funext i
  fin_cases i
  · exact hz
  · exact hs

theorem boundary_ker (n : Label) (v : GermSpace n) (hface : PiPlusMode n (v.val 4) = 0) : v=0 := by
  obtain ⟨ha,hsupp,h4,hd,⟨B,hB⟩⟩ := (MWLitModeSolutionSubmodule856.mem_germSpace_iff n v.val).mp v.property
  have hg : ModeProfileRhoBound 0 (fun s : ℝ => s • (0:ModeState)) := by
    constructor <;> intros <;> simp
  have he (s : ℝ) (hs : s∈band) : HasDerivAt v.val ((s⁻¹ • Amode + Hmode n) (v.val s) + M3Tmode (0:ModeState)) s := by
    simpa only [map_zero,add_zero] using hd s hs
  have hB0 := (norm_nonneg _).trans (hB 1 (by constructor <;> norm_num))
  have hb := regular_ode n (fun _ => 0) v.val (by norm_num : (0:ℝ)≤0) hB0 hg hB he
  obtain ⟨u,hu⟩ := xprime_of_mode_profile n v.val ha (fun s hs => (hd s hs).differentiableAt) h4 hface hb
  have hadm : ModeAdmissible n (fun _ => (0:ModeState)) := fun _ _ => rfl
  have hout := (MWLitSpModeOdeIffLphysSlabLean805.mode_ode_iff_lphys_slab n v.val (fun _ => 0) ha hadm
    (fun s hs => (hd s hs).differentiableAt)).mp (fun s hs => (he s hs).deriv)
  have hL : MWLitLprimeCLM775.LprimeLin u = 0 := by
    apply Input3ModeCommutation.output_ext
    intro p hp
    have ee := (MWLitLprimePhysicalLinearMap772.lphysSlab_eqOn_Q0box hu.symm hp).symm.trans (hout p hp)
    simpa [Input3ModeCommutation.Fchart,KWFprime255.Fprime_zero_val,embedModeProfile,
      MWLitLprimePhysicalLinearMap772.Jop_apply] using ee
  have h0 : u=0 := Input3PhysicalInjective.injective (show MWLitLprimeCLM775.Lprime u = MWLitLprimeCLM775.Lprime 0
    from hL.trans (map_zero _).symm)
  have hZ : EqOn (embedModeProfile n v.val) 0 Q := by
    intro p hp
    have h := (hu hp).symm
    rw [h0] at h
    simpa only [chart,Xprime_zero_val,map_zero,Pi.zero_apply] using h
  have hi (y : ℝ) (hy : y ∈ band) : v.val y = 0 := profile_zero ha hZ y hy
  have ht : Tendsto v.val (𝓝[<] 4) (𝓝 (v.val 4)) :=
    h4.mono_left (nhdsWithin_mono _ (Ioo_subset_Ioc_self : Ioo (0:ℝ) 4 ⊆ Ioc 0 4) |>
      (fun h => (nhdsWithin_Ioo_eq_nhdsLT (by norm_num : (0:ℝ)<4)) ▸ h))
  have hz4 : v.val 4 = 0 := tendsto_nhds_unique ht (tendsto_const_nhds.congr' (by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0:ℝ)<4)] with y hy using (hi y hy).symm))
  apply Subtype.ext
  funext y
  by_cases hy : y ∈ Ioc (0:ℝ) 4
  · rcases hy.2.lt_or_eq with h|h
    · exact hi y ⟨hy.1,h⟩
    · exact h ▸ hz4
  · exact hsupp hy

theorem boundary_bijective (n : Label) : Function.Bijective (boundaryEval n) := by
  haveI : FiniteDimensional ℝ (GermSpace n) := MWLitGermInteriorUniqueness867.germSpace_finiteDimensional n
  have hi : Function.Injective (boundaryEval n) :=
    (LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (fun v hv => boundary_ker n v (congrArg Subtype.val hv))))
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (MWLitGermPositiveFinrank888.finrank_germSpace n)).mp hi⟩

end Input3ModeSurjectivity
