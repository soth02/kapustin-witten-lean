import A3ScalarRemainderEquation
noncomputable section
namespace KWA3ScalarRemainderSmooth
open KWTargetApproximation KWTargetPerturbation KWMinimumTarget
open KWActualRemainderJets KWScalarCoordinateBridge
open KWA3ScalarRemainderEquation
open Set Filter
open scoped Topology ContDiff

theorem scalar_remainder_smooth (d : Data) (hs : ScalarSmooth d) (p : Point)
    (hp : p∈ordinaryRegion d) :
    ContDiffAt ℝ (∞ : WithTop ℕ∞) (scalarRemainder d) p := by
  have hc := ordinary_collar d p hp
  have ho : IsOpen scalarHalfSpace := isOpen_lt continuous_const (continuous_snd.snd)
  have hu : ContDiffAt ℝ (∞ : WithTop ℕ∞) d.scalar (spatialPoint p) :=
    hs.contDiffAt (ho.mem_nhds hp.1)
  have h1 : ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (KWTargetOrdinaryScalar.planarSquare d.a) (spatialPoint p) :=
    ((contDiffAt_fst.sub contDiffAt_const).pow 2).add (contDiffAt_snd.fst.pow 2)
  have h2 : ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (KWTargetOrdinaryScalar.planarSquare (-d.a)) (spatialPoint p) :=
    ((contDiffAt_fst.sub contDiffAt_const).pow 2).add (contDiffAt_snd.fst.pow 2)
  have hr : ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (KWTargetOrdinaryScalar.reference d.a) (spatialPoint p) :=
    (contDiffAt_snd.snd.log (ne_of_gt (show 0<(spatialPoint p).2.2 from hp.1))).add
      (contDiffAt_const.mul ((h1.log (ne_of_gt hc.2.1)).add (h2.log (ne_of_gt hc.2.2))))
  have ht : ContDiffAt ℝ (∞ : WithTop ℕ∞) spatialPoint p :=
    (contDiff_apply ℝ ℝ 1).contDiffAt.prodMk
      ((contDiff_apply ℝ ℝ 2).contDiffAt.prodMk (contDiff_apply ℝ ℝ 3).contDiffAt)
  have hf : ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (liftSpatial (KWTargetOrdinaryScalar.remainder d)) p := (hu.sub hr).comp p ht
  apply hf.congr_of_eventuallyEq
  filter_upwards [(ordinaryRegion_open d).mem_nhds hp] with q hq
  exact scalar_remainder_lift d q hq

end KWA3ScalarRemainderSmooth
