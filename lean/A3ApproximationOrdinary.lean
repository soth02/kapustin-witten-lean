import A3ApproximationOrdinaryLimits
import ScalarBackgroundImport

noncomputable section
namespace KWA3ApproximationOrdinary
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary KWMinimumTarget
open KWA3ApproximationOrdinaryFrames KWA3ApproximationOrdinaryLimits Set Filter
open scoped Topology

/-- Actual bent ordinary leading boundary condition. The Higgs read is
exactly the fixed static reconstruction; the additional connection spin is
bounded on compact ordinary windows and disappears after height scaling. -/
theorem O1_of_static (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (hstatic : O1 d 0 (staticBackground d)) :
    O1 d s (approximation d s) := by
  intro K hK ho
  obtain ⟨hphi,hA⟩ := hstatic K hK ho
  have hphi' : TendstoUniformlyOn (fun y q => y • (staticBackground d).2 (extendPoint q y))
      (ordinaryTauFrame d) (𝓝[>] 0) K := by simpa only [ordinaryRead_zero] using hphi
  have hA' : TendstoUniformlyOn (fun y q => y • (staticBackground d).1 (extendPoint q y))
      (fun _ => 0) (𝓝[>] 0) K := by simpa only [ordinaryRead_zero] using hA
  have hc := scaled_frame_connection_zero d hd s hg K hK hA'
  have hY : ∀ᶠ y : ℝ in 𝓝[>] 0, y < d.Y :=
    (eventually_lt_nhds hd.2.2.2.2.1).filter_mono nhdsWithin_le_nhds
  constructor
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro eps heps
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hphi' eps heps,hY] with y hy hyy q hq
    rw [(approximation_low_read d hd s hg q y hyy.le).2,
      KWOrdinaryFrameFields.higgs_frame_read d hd s hg]
    exact hy q hq
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro eps heps
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hc eps heps,hY] with y hy hyy q hq
    rw [(approximation_low_read d hd s hg q y hyy.le).1]
    exact hy q hq

/-- Base scalar import suffices; no thin second jets, inverse, contraction,
correction regularity, or bent boundary limit is an extra hypothesis. -/
theorem approximation_O1 (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (hI : KWTargetScalarImport.I0 d) :
    O1 d s (approximation d s) := by
  obtain ⟨beta,hbeta,_hbeta2,hordinary⟩ := hI.ordinary
  exact O1_of_static d hd s hg
    (KWTargetOrdinaryRates.gradient_bound_implies_ordinary_boundary d beta hbeta hI.trace hordinary).1

end KWA3ApproximationOrdinary
