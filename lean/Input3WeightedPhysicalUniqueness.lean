import Input3WeightedAdjointPairing
import Input3WeightedFourierTraces

open Set Filter KWTargetPerturbation KWFmu370 KWMW268 KWGraph545
open Input3OriginalProjectors (band)
open KWXprimeU1 (TraceBC)
open MWLitLprimePhysicalLinearMap772 (lphysSlab)
open GmOffDiagSym159 (cR)
open Input3AllPeriodSeparation (profile Label chart_coefficient_congr original_ode representative_eq)
open scoped Matrix Topology
set_option autoImplicit false
noncomputable section
namespace Input3WeightedUniqueness

/-- The two fields can belong to different weighted height classes.
The only forcing comparison is on the original open chart. -/
theorem physical_unique (k : ℕ) {μ ν : ℝ} (hm : -1<μ) (hn : -1<ν) (U V : Point → St)
    (hU : ContDiffOn ℝ 1 U KWMW272.Slab) (hV : ContDiffOn ℝ 1 V KWMW272.Slab)
    (pU : PeriodicInterior k U) (pV : PeriodicInterior k V)
    (bU : Growth k μ U) (bV : Growth k ν V)
    (tU : TraceBC U) (tV : TraceBC V) (hF : EqOn (lphysSlab U) (lphysSlab V) (Q0box k)) :
    EqOn U V KWMW272.Slab := by
  have hz (n : Label) (y : ℝ) (hy : y∈band) : profile k U y n-profile k V y n=0 := by
    let w := fun s => profile k U s n-profile k V s n
    let G := Input3AllPeriod.generator k n
    let P := cR KWXprimeU0.PiCoord
    have hw (s : ℝ) (hs : s∈band) : HasDerivAt w ((G s).mulVec (w s)) s := by
      have e : profile k (lphysSlab U) s n=profile k (lphysSlab V) s n :=
        funext fun l => chart_coefficient_congr hF hs l (-n)
      have d := (original_ode k U hU pU hs n).sub (original_ode k V hV pV hs n)
      simpa only [w,G,e,add_sub_add_right_eq_sub,Matrix.mulVec_sub] using d
    obtain ⟨fU,uU,jU⟩ := weighted_traces k hm U hU.continuousOn bU tU n
    obtain ⟨fV,uV,jV⟩ := weighted_traces k hn V hV.continuousOn bV tV n
    have hb (l : Fin 24) : ∃ B : ℝ, ∀ᶠ s : ℝ in 𝓝[<] 4, ‖w s l‖≤B := by
      obtain ⟨B,hB⟩ := uU l
      obtain ⟨C,hC⟩ := uV l
      refine ⟨B+C,?_⟩
      filter_upwards [hB,hC] with s hs ht using (norm_sub_le ..).trans (add_le_add hs ht)
    have hbot : Tendsto (fun s : ℝ => (s:ℂ) • w s) (𝓝[>] 0) (𝓝 0) := by
      simpa only [w,smul_sub,sub_zero] using fU.sub fV
    have hup : Tendsto (fun s => P.mulVec (w s)) (𝓝[<] 4) (𝓝 0) := by
      simpa only [w,P,Matrix.mulVec_sub,sub_zero] using jU.sub jV
    exact weighted_pairing (Input3AllPeriod.branch true k n y) (Input3AllPeriod.branch false k n y) G P w hw hb hbot hup
      (fun s hs => Input3AllPeriod.source_deriv true k n y hs.1)
      (fun s hs => Input3AllPeriod.source_deriv false k n y hs.1)
      (branch_floor k n hy) (Input3AllPeriod.right_top k n y)
      (fun i j => (Input3AllPeriod.source_deriv false k n y (by norm_num : (0:ℝ)<4) i j).continuousAt)
      hy (Input3AllPeriod.jump k n y hy.1)
  apply representative_eq hU.continuousOn hV.continuousOn pU pV
  intro s hs l n
  have h := congrFun (sub_eq_zero.mp (hz (-n) s hs)) l
  simpa only [profile,neg_neg] using h

theorem original_class_unique {k : ℕ} {α μ ν : ℝ} {q r : KWHmu396.HmuQ k α}
    (hm : -1<μ) (hn : -1<ν) (U V : Point → St)
    (hU : ContDiffOn ℝ 1 U KWMW272.Slab) (hV : ContDiffOn ℝ 1 V KWMW272.Slab)
    (pU : PeriodicInterior k U) (pV : PeriodicInterior k V)
    (eU : EqOn U (KWHmu396.Tq k α q) (Q0box k)) (eV : EqOn V (KWHmu396.Tq k α r) (Q0box k))
    (bu : Growth k μ U) (bv : Growth k ν V)
    (tU : TraceBC U) (tV : TraceBC V) (hF : EqOn (lphysSlab U) (lphysSlab V) (Q0box k)) : q=r := by
  have he := physical_unique k hm hn U V hU hV pU pV bu bv tU tV hF
  exact Input3AllPeriodSeparation.hmu_eq_of_chart (fun _ hp => (eU hp).symm.trans ((he hp.2).trans (eV hp)))

end Input3WeightedUniqueness
