import Input1DiskSquareTransfer1579
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
set_option autoImplicit false
open KWKerRealSourceBindCore717
open Set Filter
open scoped Topology
namespace Input1ConeVanish062

theorem cone_vanish {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (mu : ℝ) (hmu : 0 < mu) (h : Space → W)
    (hcont : ContinuousAt h northVec)
    (hind : ∀ x y : Space, 0 < x 2 → 0 < y 2 → x 0 = y 0 → x 1 = y 1 → h x = h y)
    (hhom : ∀ c : ℝ, 0 < c → ∀ x : Space, 0 < x 2 → h (c • x) = c ^ (-mu) • h x) :
    ∀ x : Space, 0 < x 2 → h x = 0 := by
  intro x hx
  let m : ℝ → Space := fun s => s • x + (1 - s * x 2) • sigma 2
  have hm0 : m 0 = northVec := by simp [m, sigma, northVec]
  have hm2 (s : ℝ) : m s 2 = 1 := by
    simp [m, sigma, EuclideanSpace.single_apply]
  have hmcont : Continuous m := by
    exact (continuous_id.smul continuous_const).add
      ((continuous_const.sub (continuous_id.mul continuous_const)).smul continuous_const)
  have hm : Tendsto m (𝓝[>] (0 : ℝ)) (𝓝 northVec) := by
    rw [← hm0]
    exact hmcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hh : Tendsto (fun s => h (m s)) (𝓝[>] (0 : ℝ)) (𝓝 (h northVec)) :=
    hcont.tendsto.comp hm
  have hp : Tendsto (fun s : ℝ => s ^ mu) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [Real.zero_rpow hmu.ne'] using
      (Real.continuousAt_rpow_const 0 mu (Or.inr hmu.le)).tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have heq (s : ℝ) (hs : 0 < s) : s ^ mu • h (m s) = h x := by
    have hid : h (s • x) = h (m s) := by
      apply hind _ _
      · simpa using mul_pos hs hx
      · rw [hm2]; norm_num
      · simp [m, sigma, EuclideanSpace.single_apply]
      · simp [m, sigma, EuclideanSpace.single_apply]
    rw [← hid, hhom s hs x hx, smul_smul, Real.rpow_neg hs.le,
      mul_inv_cancel₀ (Real.rpow_pos_of_pos hs mu).ne', one_smul]
  have hz : Tendsto (fun _ : ℝ => h x) (𝓝[>] (0 : ℝ)) (𝓝 (0 : W)) := by
    have ht := hp.smul hh
    simp only [zero_smul] at ht
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact heq s hs
  exact tendsto_nhds_unique tendsto_const_nhds hz

end Input1ConeVanish062
