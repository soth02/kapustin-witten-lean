import Input3CutCompression
import Input3SmoothOriginalCell
open Set Filter Metric KWTargetPerturbation KWMW268 KWMW272 KWOneSided419 KWFmu370 KWGraph545
open Input3PhysicalKernel (pt)
open Input3AllPeriodSeparation (Space)
open Input3OneSidedRaw (normalized)
open MWLitLprimePhysicalLinearMap772 (lphysSlab Mop Jop B1op)
open scoped Topology ContDiff
set_option autoImplicit false
noncomputable section
namespace Input3CutEnergy

theorem base_growth {k : ℕ} {U : Point→St} (hU : ContDiffOn ℝ ∞ U Slab)
    {C : ℝ} (hC : 0≤C) (hfloor : ∀ x : Space, ∀ {y : ℝ}, 0<y → y≤1 → ‖U (pt x y)‖ ≤ y*C) :
    Input3WeightedUniqueness.Growth 0 0 (base k U) := by
  let t := Input3WeightedDilation.scale k
  have ht : 0<t := Input3WeightedDilation.scale_pos k
  let K := closedBall (0:Point) 4 ∩ {p : Point | t≤p 3}
  have hK : IsCompact K := (isCompact_closedBall ..).inter_right (isClosed_le continuous_const (continuous_apply 3))
  have hcont : ContinuousOn (base k U) K := fun p hp =>
    (base_smooth hU (ht.trans_le hp.2)).continuousAt.continuousWithinAt
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hcont
  refine ⟨max B C,?_⟩
  intro p hp
  simp only [Input3OneSidedAction.weight,Real.rpow_zero,inv_one,one_smul]
  by_cases h : t≤p 3
  · exact (hB p ⟨Input3SineImage.in_ball hp,h⟩).trans (le_max_left ..)
  · let q := dil k • p
    have hq : 0<q 3 := mul_pos (dil_pos k) hp.2.1
    have hq1 : q 3≤1 := by
      change t⁻¹*p 3 ≤ 1
      rw [←div_eq_inv_mul, div_le_one ht]
      exact (not_le.mp h).le
    let x : Space := fun j => q j.castSucc
    have eq : pt x (q 3)=q := by
      funext j
      exact Fin.lastCases (Input3PhysicalKernel.pt_height ..) (fun i => Fin.snoc_castSucc ..) j
    change ‖cut U q‖≤_
    rw [cut_one _ (by linarith)]
    exact ((eq ▸ hfloor x hq hq1).trans (mul_le_of_le_one_left hC hq1)).trans (le_max_right ..)

private theorem smooth_phys {U : Point→St} (hU : ∀ p : Point, 0<p 3 → ContDiffAt ℝ ∞ U p)
    {p : Point} (hp : 0<p 3) : ContDiffAt ℝ ∞ (lphysSlab U) p := by
  let T := {q : Point | 0<q 3}
  have hT : IsOpen T := isOpen_lt continuous_const (continuous_apply 3)
  have hsm : ContDiffOn ℝ ∞ U T := fun q hq => (hU q hq).contDiffWithinAt
  have hD := ((contDiffOn_infty_iff_fderiv_of_isOpen hT).mp hsm).2.contDiffAt (hT.mem_nhds hp)
  have hsum : ContDiffAt ℝ ∞ (fun q : Point => ∑ i : Fin 4, Mop i (fderiv ℝ U q (Pi.single i 1))) p := by
    apply ContDiffAt.sum
    intro i _
    exact (Mop i).toContinuousLinearMap.contDiff.contDiffAt.comp p (hD.clm_apply contDiffAt_const)
  have hinv : ContDiffAt ℝ ∞ (fun q : Point => (q 3)⁻¹) p := (contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffAt.inv hp.ne'
  exact Jop.toContinuousLinearMap.contDiff.contDiffAt.comp p
    (hsum.add (hinv.smul (B1op.toContinuousLinearMap.contDiff.contDiffAt.comp p (hU p hp))))

theorem compressed_forcing {k : ℕ} {U : Point→St} (hU : ContDiffOn ℝ ∞ U Slab)
    (he : EqOn (lphysSlab U) 0 Slab) (μ : ℝ) :
    Input3Shell.ChartBdd (normalized μ (lphysSlab (base k U))) := by
  let F := lphysSlab (base k U)
  let g (p : Point) := if 0<p 3 then normalized μ F p else 0
  have hc : ContDiff ℝ 1 g := by
    apply contDiff_iff_contDiffAt.mpr
    intro p
    by_cases hp : 0<p 3
    · have hs : ContDiffAt ℝ ∞ F p := smooth_phys (fun _ hq => base_smooth hU hq) hp
      have hr := ((rS1_contDiff (n:=(⊤:ℕ∞))).comp (contDiff_apply ℝ ℝ (3:Fin 4))).contDiffAt (x:=p)
      have hw := (Real.contDiffAt_rpow_const_of_ne (p:=μ) (rS1_pos hp).ne').comp p hr
      have hn := (hw.inv (Real.rpow_pos_of_pos (rS1_pos hp) μ).ne').smul
        ((contDiff_apply ℝ ℝ (3:Fin 4)).contDiffAt.smul hs)
      apply (hn.of_le (by simp)).congr_of_eventuallyEq
      filter_upwards [(isOpen_lt continuous_const (continuous_apply (3:Fin 4))).mem_nhds hp] with q hq
      exact if_pos hq
    · apply (contDiffAt_const (c:=(0:St))).congr_of_eventuallyEq
      have h : dil k*p 3<1 := lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (dil_pos k).le (not_lt.mp hp)) zero_lt_one
      filter_upwards [(isOpen_lt (continuous_const.mul (continuous_apply (3:Fin 4))) continuous_const).mem_nhds h] with q hq
      dsimp only [g]
      split_ifs with hy
      · simp only [normalized,F,base_low_operator hU he hy hq,smul_zero]
      · rfl
  obtain ⟨B,hB,hR⟩ := Input3SineImage.smooth_rho hc
  exact MWLitLprimeCLM775.bdd_of_rho hB (KWXprimeU1.RhoBound_congr
    (show EqOn g (normalized μ F) (Q0box 0) from fun _ hp => if_pos hp.2.1) hR)

end Input3CutEnergy
