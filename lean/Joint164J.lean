import ModelGap164J
set_option autoImplicit false
open scoped Topology
open Filter Set
namespace KWS3Flat164
open KWCoordinateLaplacian KWTargetApproximation KWTargetBoundary KWEnergyStepC3AK083N361

theorem joint_limit (d : Data) (hd : ValidData d) (h3 : KWMinimumTarget.S3 d)
    (j : Fin 2) (xi : Point) (hy : xi.2.2 = 0)
    (hr : 0 < Rp (KWTargetApproximation.center d j) xi)
    (hra : Rp (KWTargetApproximation.center d j) xi ≤ d.a) :
    Tendsto (fun q => d.scalar q - KWF405Model150.m d j q)
      (𝓝[{q | 0 < q.2.2 ∧ Rp (KWTargetApproximation.center d j) q < d.a}] xi) (𝓝 0) := by
  let p := KWTargetApproximation.center d j
  let H : Set Point := {q | 0 < q.2.2 ∧ Rp p q < d.a}
  let F := 𝓝[H] xi
  have hflat : Rp p xi = ‖zc xi-(p:ℂ)‖ := radius_flat p xi hy
  have hz : 0 < ‖zc xi-(p:ℂ)‖ := hflat ▸ hr
  have hza : ‖zc xi-(p:ℂ)‖ ≤ d.a := hflat ▸ hra
  have hnear : ∀ᶠ q in F, zc q ∈ Metric.closedBall (zc xi) (‖zc xi-(p:ℂ)‖/2) := by
    have hb := continuous_zc.continuousAt.preimage_mem_nhds
      (Metric.closedBall_mem_nhds (zc xi) (half_pos hz))
    exact Filter.mem_of_superset (Filter.mem_inf_of_left hb) (fun _ h => h)
  have hheight : Tendsto (fun q : Point => q.2.2) F (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have ht : Tendsto (fun q : Point => q.2.2) (𝓝 xi) (𝓝 xi.2.2) :=
        (continuous_snd.snd : Continuous (fun q : Point => q.2.2)).continuousAt.tendsto
      rw [hy] at ht
      exact ht.mono_left nhdsWithin_le_nhds
    · filter_upwards [(self_mem_nhdsWithin : ∀ᶠ q in F, q ∈ H)] with q hq
      exact hq.1
  have herr : Tendsto (fun q : Point => U d (extendPoint (boundaryEmbed (zc q)) q.2.2) -
      Real.log (q.2.2 * boundaryModulus d (boundaryEmbed (zc q)))) F (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro eps heps
    have hu := hheight.eventually (s3_uniform d hd.1 h3 j (zc xi) hz hza eps heps)
    filter_upwards [hu, hnear] with q hq hnearq
    simpa only [Real.dist_eq, sub_zero] using hq (zc q) hnearq
  have hgap : Tendsto (fun q : Point => Real.log ‖zc q-(p:ℂ)‖ - Real.log (Rp p q))
      F (𝓝 0) := by
    exact (model_gap_limit p xi hy hr).mono_left nhdsWithin_le_nhds
  have hsum := herr.add hgap
  simp only [add_zero] at hsum
  apply hsum.congr'
  filter_upwards [hnear, (self_mem_nhdsWithin : ∀ᶠ q in F, q ∈ H)] with q hq hH
  have hn := disk_avoids d.a hd.1 p (KWF405Model150.center_sq d j) (zc xi) hz hza (zc q) hq
  exact (source_gap d j q hH.1 hn.1 hn.2).symm

theorem euclidean_limit (d : Data) (hd : ValidData d) (h3 : KWMinimumTarget.S3 d)
    (j : Fin 2) (xi : EuclideanSpace ℝ (Fin 3))
    (hy : (KWIdent482.coords xi).2.2 = 0)
    (hr : 0 < Rp (KWTargetApproximation.center d j) (KWIdent482.coords xi))
    (hra : Rp (KWTargetApproximation.center d j) (KWIdent482.coords xi) ≤ d.a) :
    Tendsto (fun q => d.scalar (KWIdent482.coords q) - KWF405Model150.m d j (KWIdent482.coords q))
      (𝓝[{q | 0 < (KWIdent482.coords q).2.2 ∧
        Rp (KWTargetApproximation.center d j) (KWIdent482.coords q) < d.a}] xi) (𝓝 0) := by
  apply (joint_limit d hd h3 j (KWIdent482.coords xi) hy hr hra).comp
  apply tendsto_nhdsWithin_iff.mpr
  exact ⟨KWIdent482.coords.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
    self_mem_nhdsWithin⟩

end KWS3Flat164
