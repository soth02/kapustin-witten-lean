import VolumeLimit663
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Set Filter Topology
namespace Ball663
open Inner650
theorem punctured_balance (f : E → ℝ) (U : Set E) (hU : IsOpen U)
    (hBU : closedBall (0:E) 1 ⊆ U) (hf : ContDiffOn ℝ 2 f U) (x : E)
    (hx : x ∈ ball (0:E) 1) {eps a : ℝ} (he : 0 < eps)
    (he' : eps < (1-‖x‖)/4) (ha : 0 < a) (hUa : closedBall (0:E) (1+a) ⊆ U) :
    (∫ y in ball (0:E) 1, theta x eps y * density f x a y) +
      (∫ y, fderiv ℝ (theta x eps) y (literalGreenField f x y)) =
        ∫ w : sphere (0:E) 1, (inner (literalGreenField f x w) (w:E) : ℝ) ∂volume.toSphere := by
  have hv := volume_delta_limit f U hU hf x he ha hUa
  have ho := outer_limit f U hU hBU hf x he he'
  have hs := (hv.add (tendsto_const_nhds (x := ∫ y, fderiv ℝ (theta x eps) y
    (literalGreenField f x y)))).add ho
  have hz : Tendsto (fun delta : ℝ => (∫ y, Cutoff658.term0 f x eps delta y) +
      (∫ y, fderiv ℝ (theta x eps) y (literalGreenField f x y)) +
      (∫ y, Cutoff658.term2 f x eps delta y)) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT ha] with delta hd
    have hUd : closedBall (0:E) (1+delta) ⊆ U :=
      (closedBall_subset_closedBall (by linarith [hd.2])).trans hUa
    have hb := Cutoff658.cutoff_green_balance f U hU hBU hf x hx eps ⟨he,he'⟩ delta hd.1 hUd
    change 0 = (∫ y, Cutoff658.term0 f x eps delta y) +
      (∫ y, Cutoff658.term1 f x eps delta y) + (∫ y, Cutoff658.term2 f x eps delta y) at hb
    have hi : (∫ y, Cutoff658.term1 f x eps delta y) =
        ∫ y, fderiv ℝ (theta x eps) y (literalGreenField f x y) := by
      apply integral_congr_ae
      filter_upwards [] with y
      exact term1_eq f x y he he' hd.1
    rw [hi] at hb
    exact hb
  have hh := tendsto_nhds_unique hs hz
  linarith
theorem greenRepBall459 : GreenRepBall459 := by
  intro f U hU hBU hf x hx
  obtain ⟨a, ha, hUa⟩ := collar_exists U hU hBU
  have hv := volume_eps_limit f U hU hf x ha hUa
  have hi := inner_limit f U hU hBU hf x hx
  have hs := hv.add hi
  have hnx : ‖x‖ < 1 := by simpa using hx
  have hflux : Tendsto (fun eps : ℝ =>
      (∫ y in ball (0:E) 1, theta x eps y * density f x a y) +
        (∫ y, fderiv ℝ (theta x eps) y (literalGreenField f x y))) (𝓝[>] 0)
      (𝓝 (∫ w : sphere (0:E) 1, (inner (literalGreenField f x w) (w:E) : ℝ) ∂volume.toSphere)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < (1-‖x‖)/4 by linarith)] with eps he
    exact (punctured_balance f U hU hBU hf x hx he.1 he.2 ha hUa).symm
  have hh := tendsto_nhds_unique hs hflux
  calc
    f x - KWP7Ball459.newton f x = -KWP7Ball459.newton f x + f x := by ring
    _ = ∫ w : sphere (0:E) 1, (inner (literalGreenField f x w) (w:E) : ℝ) ∂volume.toSphere := hh
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with w
      apply flux_integrand_eq
      intro h
      have hn := norm_eq_of_mem_sphere w
      rw [h] at hn
      linarith
end Ball663
