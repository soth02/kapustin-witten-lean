import A2ResidualDecomposition
import PositiveHeightSource

/-! Actual aligned forcing regularity on the positive-height half-space.
This is not an aligned integral bound: volume transport remains separate. -/
noncomputable section
set_option maxHeartbeats 1600000
namespace KWA2ForcingRegularity
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWTargetEnergy
open KWTargetSource KWAlignedAugmentedSource KWWeightedAugmentedSource
open KWA1PullbackJets KWRegularityImports MeasureTheory
open scoped ContDiff
local instance : NormedAddCommGroup (Matrix (Fin 4) (Fin 4) ℝ) := Matrix.normedAddCommGroup
local instance : NormedSpace ℝ (Matrix (Fin 4) (Fin 4) ℝ) := Matrix.normedSpace

private theorem pullback_smooth_at (J:Point→Matrix (Fin 4) (Fin 4) ℝ) (E:Output) (p:Point)
    (hJ:ContDiffAt ℝ (∞:WithTop ℕ∞) J p) (hE:ContDiffAt ℝ (∞:WithTop ℕ∞) E p) :
    ContDiffAt ℝ (∞:WithTop ℕ∞) (fun q=>pullbackValue (J q) (E q)) p := by
  have hj (i j:Fin 4):ContDiffAt ℝ (∞:WithTop ℕ∞) (fun q=>J q i j) p:=
    (contDiffAt_pi.mp (contDiffAt_pi.mp hJ i)) j
  have ht (r:Fin 6):ContDiffAt ℝ (∞:WithTop ℕ∞)
      (fun q=>∑a:Fin 6,minor (J q) (pairFirst r) (pairSecond r)
        (pairFirst a) (pairSecond a) • E q a.castSucc.castSucc) p:=by
    apply ContDiffAt.sum; intro a _
    apply ContDiffAt.smul
    · exact ((hj _ _).mul (hj _ _)).sub ((hj _ _).mul (hj _ _))
    · exact contDiffAt_pi.mp hE _
  apply contDiffAt_pi.mpr
  intro r
  fin_cases r
  · exact ht 0
  · exact ht 1
  · exact ht 2
  · exact ht 3
  · exact ht 4
  · exact ht 5
  · exact contDiffAt_pi.mp hE 6
  · exact contDiffAt_pi.mp hE 7

/-- Uniform small-amplitude radius, with actual derivatives and inverse-map
geometry supplying smoothness. All real weight exponents are allowed. -/
theorem small_forcing_smooth (d:Data) (hd:ValidData d) (hs:ScalarSmooth d) :
    ∃rho:ℝ,0<rho ∧ ∀s:Amplitude,amplitudeSize s<rho → ∀nu:ℝ, ∀p:Point,
      p∈halfSpace → ContDiffAt ℝ (∞:WithTop ℕ∞) (residual d nu s 0) p := by
  obtain ⟨rs,hrs,hsource⟩:=KWPositiveHeightSource.source_joint_smooth d hd hs
  obtain ⟨rg,hrg,hgeom⟩:=KWTargetSmallBendGeometry.small_bend_geometry d hd
  refine ⟨min rs rg,lt_min hrs hrg,?_⟩
  intro s hsmall nu p hp
  have hss:amplitudeSize s<rs:=hsmall.trans_le (min_le_left _ _)
  have hsg:amplitudeSize s<rg:=hsmall.trans_le (min_le_right _ _)
  have hg:ValidGeometry d s:=(hgeom s hsg).1
  have hF:ContDiff ℝ (∞:WithTop ℕ∞) (alignment d s):=hg.2.2.2.2.1
  have hfp:alignment d s p∈halfSpace:=by
    simpa only [halfSpace,Set.mem_setOf_eq,alignment_height] using hp
  have hmap:ContDiffAt ℝ (∞:WithTop ℕ∞) (fun q=>(s,alignment d s q)) p:=
    contDiffAt_const.prodMk hF.contDiffAt
  have hS:ContDiffAt ℝ (∞:WithTop ℕ∞)
      (fun q=>approximationSource d s (alignment d s q)) p:=by
    have hh:=(hsource s hss _ hfp).comp p hmap
    exact hh
  have hE:ContDiffAt ℝ (∞:WithTop ℕ∞)
      (fun q=>zeroGauge (approximationSource d s) (alignment d s q)) p:=by
    apply contDiffAt_pi.mpr
    intro r
    fin_cases r
    · exact contDiffAt_pi.mp hS 0
    · exact contDiffAt_pi.mp hS 1
    · exact contDiffAt_pi.mp hS 2
    · exact contDiffAt_pi.mp hS 3
    · exact contDiffAt_pi.mp hS 4
    · exact contDiffAt_pi.mp hS 5
    · exact contDiffAt_pi.mp hS 6
    · exact contDiffAt_const
  have hP:=pullback_smooth_at (jacobian (alignment d s))
    (fun q=>zeroGauge (approximationSource d s) (alignment d s q)) p
    (jacobian_smooth _ hF).contDiffAt hE
  have hy:0<p 3:=hp
  have hq:ContDiffAt ℝ (∞:WithTop ℕ∞) (fun q:Point=>q 3/(1+q 3)) p:=
    (contDiff_apply ℝ ℝ 3).contDiffAt.div
      (contDiffAt_const.add (contDiff_apply ℝ ℝ 3).contDiffAt) (by linarith)
  have hb:0<p 3/(1+p 3):=div_pos hy (by linarith)
  have hw:ContDiffAt ℝ (∞:WithTop ℕ∞) (fun q:Point=>(weight nu (q 3))⁻¹) p:=
    (hq.rpow_const_of_ne hb.ne').inv (Real.rpow_pos_of_pos hb nu).ne'
  have he:residual d nu s 0=fun q=>(weight nu (q 3))⁻¹ •
      pullbackValue (jacobian (alignment d s) q)
        (zeroGauge (approximationSource d s) (alignment d s q)):=by
    have hz:correctionPullback (Function.invFun (alignment d s)) (0:Correction)=0:=by
      apply Prod.ext <;> ext q i k <;> simp [correctionPullback,oneFormPullback]
    funext q
    simp only [KWRegularityImports.residual,hz,weightedOutput,coordinatePullback,augmented_zero]
    rfl
  rw [he]
  exact hw.smul hP

/-- Measurability is derived for the actual zero-correction residual,
not supplied as a premise and not asserted outside the integrated domain. -/
theorem small_forcing_regular (d:Data) (hd:ValidData d) (hs:ScalarSmooth d) :
    ∃rho:ℝ,0<rho ∧ ∀s:Amplitude,amplitudeSize s<rho → ∀nu:ℝ,
      ContinuousOn (residual d nu s 0) halfSpace ∧
      AEStronglyMeasurable (residual d nu s 0) halfSpaceMeasure := by
  obtain ⟨rho,hrho,h⟩:=small_forcing_smooth d hd hs
  refine ⟨rho,hrho,?_⟩
  intro s hsmall nu
  have hc:ContinuousOn (residual d nu s 0) halfSpace:=
    fun p hp=>(h s hsmall nu p hp).continuousAt.continuousWithinAt
  have hH:MeasurableSet (halfSpace:Set Point):=
    (isOpen_lt continuous_const (continuous_apply 3)).measurableSet
  exact ⟨hc,hc.aestronglyMeasurable hH⟩

end KWA2ForcingRegularity
