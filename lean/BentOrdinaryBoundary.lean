import BentBoundaryPullback
import FrameConnectionSmoothness
import OrdinaryScalarBound
import Mathlib.Topology.Compactness.Compact

/-! Actual bent ordinary connection trace. Compact uniform convergence of
the literal spin coefficients is derived from their ambient continuity and
the nonvanishing boundary polynomial. The only analytic trace input is the
static O2 condition; no bent coefficient limit or holonomy is assumed. -/
noncomputable section
namespace KWTargetBentOrdinaryBoundary
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary
open KWTargetBentBoundaryPullback KWTargetFrameConnectionSmoothness
open Set Filter
open scoped Topology

private def spin (d : Data) (s : Amplitude) (y : ℝ) (q : BoundaryPoint) :
    Fin 3 → KWSU2Coordinates.Vec := fun i =>
  (omega d s q 1 0 i / distanceProduct d (extendPoint q y)) • M2 d (extendPoint q y) +
  omega d s q 2 1 i • T +
  (omega d s q 0 2 i / distanceProduct d (extendPoint q y)) • M1 d (extendPoint q y)

private theorem distance_product_zero (d : Data) (q : BoundaryPoint) :
    distanceProduct d (extendPoint q 0) = boundaryModulus d q := by
  rw [KWTargetOrdinaryBound.modulus_product]
  simp [distanceProduct, distance, extendPoint, KWTargetOrdinaryBound.planarDistance]

private theorem polynomial_smooth (d : Data) :
    Continuous (fun z : ℝ × BoundaryPoint => Pr d (extendPoint z.2 z.1)) ∧
    Continuous (fun z : ℝ × BoundaryPoint => Pi d (extendPoint z.2 z.1)) := by
  simp [Pr, Pi, roots, KWScalarCoordinateBridge.polyRe,
    KWScalarCoordinateBridge.polyIm, KWComplexRootPotential.polynomial,
    KWComplexRootPotential.factor, extendPoint]
  constructor <;> fun_prop

private theorem spin_continuousAt (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (q : BoundaryPoint) (hq : q ∈ ordinaryBoundary d) :
    ContinuousAt (fun z : ℝ × BoundaryPoint => spin d s z.1 z.2) (0,q) := by
  have hD : Continuous (fun z : ℝ × BoundaryPoint => distanceProduct d (extendPoint z.2 z.1)) := by
    change Continuous (fun z : ℝ × BoundaryPoint =>
      Real.sqrt ((z.2 1-center d 0)^2+(z.2 2)^2+z.1^2) *
      Real.sqrt ((z.2 1-center d 1)^2+(z.2 2)^2+z.1^2))
    fun_prop
  have hDn : distanceProduct d (extendPoint q 0) ≠ 0 := by
    rw [distance_product_zero]
    exact ne_of_gt hq
  have hM1 : Continuous (fun z : ℝ × BoundaryPoint => M1 d (extendPoint z.2 z.1)) := by
    apply continuous_pi
    intro k
    fin_cases k
    · exact continuous_const
    · exact (polynomial_smooth d).1
    · exact (polynomial_smooth d).2
  have hM2 : Continuous (fun z : ℝ × BoundaryPoint => M2 d (extendPoint z.2 z.1)) := by
    apply continuous_pi
    intro k
    fin_cases k
    · exact continuous_const
    · exact (polynomial_smooth d).2.neg
    · exact (polynomial_smooth d).1
  apply continuousAt_pi.mpr
  intro i
  change ContinuousAt (fun z : ℝ × BoundaryPoint =>
    (omega d s z.2 1 0 i / distanceProduct d (extendPoint z.2 z.1)) • M2 d (extendPoint z.2 z.1) +
    omega d s z.2 2 1 i • T +
    (omega d s z.2 0 2 i / distanceProduct d (extendPoint z.2 z.1)) • M1 d (extendPoint z.2 z.1)) (0,q)
  have hw (a b : Fin 3) : ContinuousAt (fun z : ℝ × BoundaryPoint => omega d s z.2 a b i) (0,q) :=
    ((omega_continuous d hd s hg a b i).comp continuous_snd).continuousAt
  have ht : ContinuousAt (fun _ : ℝ × BoundaryPoint => T) (0,q) := continuousAt_const
  have hx : ContinuousAt (fun z : ℝ × BoundaryPoint =>
      (omega d s z.2 1 0 i / distanceProduct d (extendPoint z.2 z.1)) • M2 d (extendPoint z.2 z.1)) (0,q) :=
    ((hw 1 0).div hD.continuousAt hDn).smul hM2.continuousAt
  have hy : ContinuousAt (fun z : ℝ × BoundaryPoint => omega d s z.2 2 1 i • T) (0,q) :=
    (hw 2 1).smul ht
  have hz : ContinuousAt (fun z : ℝ × BoundaryPoint =>
      (omega d s z.2 0 2 i / distanceProduct d (extendPoint z.2 z.1)) • M1 d (extendPoint z.2 z.1)) (0,q) :=
    ((hw 0 2).div hD.continuousAt hDn).smul hM1.continuousAt
  exact (hx.add hy).add hz

private theorem spin_zero (d : Data) (s : Amplitude) (q : BoundaryPoint) :
    ordinaryB d 0 q + spin d s 0 q = ordinaryB d s q := by
  ext i k
  rw [Pi.add_apply, Pi.add_apply, ordinaryB_zero]
  simp [spin, distance_product_zero, ordinaryB, boundaryT1, boundaryT2,
    Pi.add_apply, Pi.smul_apply, smul_smul, div_eq_mul_inv]
  ring

private theorem spin_uniform (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (K : Set BoundaryPoint) (hK : IsCompact K)
    (ho : K ⊆ ordinaryBoundary d) :
    TendstoUniformlyOn (spin d s) (spin d s 0) (𝓝[>] 0) K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have he : ∀ᶠ y : ℝ in 𝓝 0, ∀ q ∈ K, dist (spin d s 0 q) (spin d s y q) < ε := by
    apply hK.eventually_forall_of_forall_eventually
    intro q hq
    have hc := spin_continuousAt d hd s hg q (ho hq)
    have hproj : ContinuousAt (fun z : ℝ × BoundaryPoint => ((0 : ℝ),z.2)) (0,q) :=
      continuousAt_const.prodMk continuousAt_snd
    have hc0 : ContinuousAt (fun z : ℝ × BoundaryPoint => spin d s 0 z.2) (0,q) :=
      ContinuousAt.comp (f := fun z : ℝ × BoundaryPoint => ((0 : ℝ),z.2))
        (g := fun z : ℝ × BoundaryPoint => spin d s z.1 z.2) hc hproj
    have hdist : ContinuousAt (fun z : ℝ × BoundaryPoint =>
        dist (spin d s 0 z.2) (spin d s z.1 z.2)) (0,q) := hc0.dist hc
    exact hdist.eventually (eventually_lt_nhds (by simpa using hε))
  exact he.filter_mono nhdsWithin_le_nhds

private theorem low_trace (d : Data) (s : Amplitude) (hd : ValidData d)
    (hg : ValidGeometry d s) (q : BoundaryPoint) (y : ℝ) (hy : y ≤ d.Y) :
    tangentialRead d s (approximation d s).1 q y =
      tangentialRead d 0 (staticBackground d).1 q y + spin d s y q := by
  have h := congrArg Prod.fst (approximation_low_pullback d s hd hg (extendPoint q y) hy)
  have hq : boundaryPoint (extendPoint q y) = q := by
    ext i
    fin_cases i <;> rfl
  change oneFormPullback (collarMap d s) (approximation d s).1 (extendPoint q y) =
    (collar d s).1 (extendPoint q y) at h
  ext i k
  have hi := congrFun (congrFun h i.castSucc) k
  simp only [Pi.add_apply, tangentialRead, collarMap_zero, oneFormPullback_id]
  rw [hi]
  fin_cases i <;> simp [collar,spin,hq,extendCovector,
    Pi.add_apply,Pi.smul_apply] <;> ring

/-- Actual O2 for the bent approximation, from the original smooth geometry
and the static trace. Uniform limits of the additional rational spin terms
are proved on each ordinary compact set, rather than supplied as hypotheses. -/
theorem O2_of_static (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (hstatic : O2 d 0 (staticBackground d)) :
    O2 d s (approximation d s) := by
  intro K hK ho
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hs := Metric.tendstoUniformlyOn_iff.mp (hstatic K hK ho) (ε/2) (half_pos hε)
  have hc := Metric.tendstoUniformlyOn_iff.mp (spin_uniform d hd s hg K hK ho)
    (ε/2) (half_pos hε)
  have hY : 0 < d.Y := hd.2.2.2.2.1
  have hy : ∀ᶠ y : ℝ in 𝓝[>] 0, y < d.Y :=
    (eventually_lt_nhds hY).filter_mono nhdsWithin_le_nhds
  filter_upwards [hs,hc,hy] with y hsy hcy hyy q hq
  rw [low_trace d s hd hg q y hyy.le, ← spin_zero d s q]
  exact (dist_add_add_le _ _ _ _).trans_lt (by linarith [hsy q hq,hcy q hq])

end KWTargetBentOrdinaryBoundary
