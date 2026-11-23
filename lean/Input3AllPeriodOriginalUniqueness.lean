import Input3AllPeriodAdjointUniqueness
import Input3AllPeriodAdjoint
import Input3AllPeriodJump
import Input3AllPeriodSourceTrace

open Set Filter KWTargetPerturbation KWFmu370 KWMW268 KWGraph545
open Input3OriginalProjectors (band)
open KWXprimeU1 (TraceBC)
open MWLitLprimePhysicalLinearMap772 (lphysSlab)
open GmOffDiagSym159 (cR)
open scoped Matrix Topology
set_option autoImplicit false
noncomputable section
namespace Input3AllPeriodSeparation

/-- Two genuine bounded C¹ states with equal physical forcing on the literal chart
and the prescribed projected interior trace agree throughout the open slab. -/
theorem physical_unique (k : ℕ) (U V : Point → St)
    (hU : ContDiffOn ℝ 1 U KWMW272.Slab) (hV : ContDiffOn ℝ 1 V KWMW272.Slab)
    (pU : PeriodicInterior k U) (pV : PeriodicInterior k V)
    {B D : ℝ} (bU : ∀ p ∈ Q0box k, ‖U p‖≤B) (bV : ∀ p ∈ Q0box k, ‖V p‖≤D)
    (tU : TraceBC U) (tV : TraceBC V) (hF : EqOn (lphysSlab U) (lphysSlab V) (Q0box k)) :
    EqOn U V KWMW272.Slab := by
  have hz (n : Label) (y : ℝ) (hy : y ∈ band) : profile k U y n-profile k V y n = 0 := by
    let w := fun t => profile k U t n-profile k V t n
    let G := Input3AllPeriod.generator k n
    let P := cR KWXprimeU0.PiCoord
    have hw (s : ℝ) (hs : s ∈ band) : HasDerivAt w ((G s).mulVec (w s)) s := by
      have e : profile k (lphysSlab U) s n = profile k (lphysSlab V) s n :=
        funext fun l => chart_coefficient_congr hF hs l (-n)
      have d := (original_ode k U hU pU hs n).sub (original_ode k V hV pV hs n)
      simpa only [w,G,e,add_sub_add_right_eq_sub,Matrix.mulVec_sub] using d
    have hb (l : Fin 24) : ∃ C : ℝ, ∀ s ∈ band, ‖w s l‖≤C := by
      obtain ⟨A,hA⟩ := profile_bounded k U bU l
      obtain ⟨A',hA'⟩ := profile_bounded k V bV l
      exact ⟨A+A',fun s hs => (norm_sub_le ..).trans (add_le_add (hA s hs n) (hA' s hs n))⟩
    have htop : Tendsto (fun s => P.mulVec (w s)) (𝓝[<] 4) (𝓝 0) := by
      simpa only [w,P,Matrix.mulVec_sub,sub_zero] using (profile_top k U hU.continuousOn bU tU n).sub
        (profile_top k V hV.continuousOn bV tV n)
    exact adjoint_uniqueness (Input3AllPeriod.branch true k n y) (Input3AllPeriod.branch false k n y) G P w hw hb htop
      (fun s hs => Input3AllPeriod.source_deriv true k n y hs.1)
      (fun s hs => Input3AllPeriod.source_deriv false k n y hs.1)
      (Input3AllPeriod.source_lower k n y) (Input3AllPeriod.right_top k n y)
      (fun i j => (Input3AllPeriod.source_deriv false k n y (by norm_num : (0:ℝ)<4) i j).continuousAt)
      hy (Input3AllPeriod.jump k n y hy.1)
  apply representative_eq hU.continuousOn hV.continuousOn pU pV
  intro s hs l n
  have h := congrFun (sub_eq_zero.mp (hz (-n) s hs)) l
  simpa only [profile,neg_neg] using h

/-- All-period uniqueness on the original state quotient. Each state may have a different
bound; neither a uniformity-in-period assumption nor a Fredholm/regularity premise occurs. -/
theorem original_classes_unique {k : ℕ} {μ : ℝ} {q r : KWHmu396.HmuQ k μ}
    (U V : Point → St) (hU : ContDiffOn ℝ 1 U KWMW272.Slab) (hV : ContDiffOn ℝ 1 V KWMW272.Slab)
    (pU : PeriodicInterior k U) (pV : PeriodicInterior k V)
    (eU : EqOn U (KWHmu396.Tq k μ q) (Q0box k)) (eV : EqOn V (KWHmu396.Tq k μ r) (Q0box k))
    {B D : ℝ} (bU : ∀ p ∈ Q0box k, ‖U p‖≤B) (bV : ∀ p ∈ Q0box k, ‖V p‖≤D)
    (tU : TraceBC U) (tV : TraceBC V) (hF : EqOn (lphysSlab U) (lphysSlab V) (Q0box k)) : q=r := by
  have he := physical_unique k U V hU hV pU pV bU bV tU tV hF
  apply hmu_eq_of_chart
  intro p hp
  exact (eU hp).symm.trans ((he hp.2).trans (eV hp))

end Input3AllPeriodSeparation
