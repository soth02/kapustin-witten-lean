import Input3SourceFiniteRows

open MeasureTheory Set KWTargetPerturbation CubeOrthogonality1160
open Input3SeparatedKernel Input3PhysicalKernel
noncomputable section
namespace Input3SourceModes

/-- The subtracted 920 source action on finite horizontal data, at arbitrary fixed evaluation
    point in the open slab. Integrability applies to the original combined subtraction. -/
theorem modal_fubini (S : Finset Lattice) (c : Lattice → ℝ → Fin 24 → ℂ) (h : Point → KWFmu370.St)
    (i : Fin 5) {y : ℝ} (hy : 0 < y) (hy4 : y < 4) (x : Tangent) (k : Fin 24)
    (hI : Integrable (psi i h (pt x y)) sourceMeasure)
    (hfin : ∀ᵐ s ∂volume.restrict (Ioo (0:ℝ) 4), ∀ᵐ z ∂volume.restrict Dcell,
      ∀ l, coord l (h (pt z s)) = ∑ n ∈ S, c n s l * phase 3 n z) :
    IntegrableOn (fun s : ℝ => ((s⁻¹:ℝ):ℂ) * convolution S c h i y x k s) (Ioo 0 4) ∧
    coord k (∫ q, psi i h (pt x y) q ∂sourceMeasure) =
      ∫ s in Ioo (0:ℝ) 4, ((s⁻¹:ℝ):ℂ) * convolution S c h i y x k s := by
  have hF := source_fubini (fun q => coord k (psi i h (pt x y) q)) ((coord k).integrable_comp hI)
  have hn : ∀ᵐ s : ℝ ∂volume.restrict (Ioo 0 4), s ≠ y := ae_restrict_of_ae (by simp [ae_iff])
  have he : (fun s : ℝ => ((s⁻¹:ℝ):ℂ) * ∫ z in Dcell, coord k (psi i h (pt x y) (pt z s)))
      =ᵐ[volume.restrict (Ioo (0:ℝ) 4)] (fun s : ℝ => ((s⁻¹:ℝ):ℂ) * convolution S c h i y x k s) := by
    filter_upwards [hn,hfin,ae_restrict_mem (μ := (volume:Measure ℝ)) measurableSet_Ioo] with s hne hs hm
    exact congrArg (((s⁻¹:ℝ):ℂ) * ·) (slice_convolution S c h i hy hy4 hm.1 hm.2 hne.symm x k hs)
  exact ⟨hF.1.congr he, ((coord k).integral_comp_comm hI).symm.trans (hF.2.trans (integral_congr_ae he))⟩

end Input3SourceModes
