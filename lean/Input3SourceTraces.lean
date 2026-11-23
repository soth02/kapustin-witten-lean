import Input3SourceTop
import Input3SourceHeight
import Input3CollarModes

open GmOffDiagSym159 Input3SeparatedKernel Filter Set
open scoped Topology Matrix
set_option autoImplicit false
noncomputable section
namespace Input3SourceInverse

private theorem vanishing_product {L : Filter ℝ} (f g : ℝ → ℂ) (M : ℝ)
    (hf : Tendsto f L (𝓝 0)) (hM : ∀ᶠ s in L, ‖g s‖ ≤ M) :
    Tendsto (fun s => f s * g s) L (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (by simpa using hf.norm.mul_const M)
  filter_upwards [hM] with s hs
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left hs (norm_nonneg _)

theorem lower_trace (n : Lattice) {y : ℝ} (hy : 0 < y) (hy4 : y < 4) (u : ℝ → Fin 24 → ℂ)
    {M : ℝ} (hu : ∀ s ∈ Ioo (0:ℝ) 4, ‖u s‖ ≤ M) (k : Fin 24) :
    Tendsto (fun s => (kPlus n y s *ᵥ u s) k) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨b,_,_,hlo,_⟩ := Input3CollarModes.envelope y hy hy4
  have ht (l : Fin 24) : Tendsto (fun s => kPlus n y s k l) (𝓝[>] 0) (𝓝 0) := by
    have id₀ : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 (0:ℝ)) := tendsto_id.mono_left nhdsWithin_le_nhds
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (by simpa using id₀.mul_const (b n))
    filter_upwards [Ioo_mem_nhdsGT (half_pos hy)] with s hs
    have H := (Input3UniformModes.entry_le _ k l).trans (hlo 0 s hs.1 hs.2.le n)
    simpa only [coeff,if_pos (show s ≤ y by linarith [hs.2]),mult,if_true] using H
  have hb (l : Fin 24) : ∀ᶠ s in 𝓝[>] (0:ℝ), ‖u s l‖ ≤ M := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<4)] with s hs using (norm_le_pi_norm _ l).trans (hu s hs)
  simpa [Matrix.mulVec,dotProduct] using tendsto_finset_sum Finset.univ
    (fun l _ => vanishing_product _ _ M (ht l) (hb l))

theorem upper_trace_of_projection (n : Lattice) (hn : n ≠ 0) (y : ℝ) (u : ℝ → Fin 24 → ℂ)
    {M : ℝ} (hu : ∀ s ∈ Ioo (0:ℝ) 4, ‖u s‖ ≤ M)
    (h4 : ∀ l, Tendsto (fun s => (cR KWXprimeU0.PiCoord *ᵥ u s) l) (𝓝[<] 4) (𝓝 0))
    (k : Fin 24) : Tendsto (fun s => (kMinus n y s *ᵥ u s) k) (𝓝[<] 4) (𝓝 0) := by
  let K := kMinus n y 4
  have hvar (l : Fin 24) : Tendsto (fun s => (kMinus n y s k l - K k l) * u s l) (𝓝[<] 4) (𝓝 0) := by
    have h := (Input3SourceHeight.kMinus_deriv n hn y (show (0:ℝ)<4 by norm_num) k l).continuousAt.continuousWithinAt (s := Iio 4)
    apply vanishing_product _ _ M (by simpa only [K,sub_self] using h.sub_const (K k l))
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0:ℝ)<4)] with s hs using (norm_le_pi_norm _ l).trans (hu s hs)
  have A := tendsto_finset_sum Finset.univ (fun l _ => hvar l)
  have B := tendsto_finset_sum Finset.univ (fun l _ => (h4 l).const_mul (K k l))
  have H : Tendsto (fun s => ((kMinus n y s - K) *ᵥ u s) k + (K *ᵥ (cR KWXprimeU0.PiCoord *ᵥ u s)) k)
      (𝓝[<] 4) (𝓝 0) := by simpa [Matrix.mulVec,dotProduct] using A.add B
  apply H.congr' (Eventually.of_forall fun s => ?_)
  rw [Matrix.mulVec_mulVec,show K * cR KWXprimeU0.PiCoord = K from (Input3SourceHeight.kMinus_top n y).symm,Matrix.sub_mulVec,Pi.sub_apply,sub_add_cancel]

end Input3SourceInverse
