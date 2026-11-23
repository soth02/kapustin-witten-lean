import Input3SourceTraces
import Input3SourceFTC
import Input3SpectralAction

open GmOffDiagSym159 Input3SeparatedKernel Input3SourceHeight Input3FiniteSourceAction
open MeasureTheory Filter Set
open scoped Matrix Interval Topology
set_option autoImplicit false
noncomputable section
namespace Input3SourceInverse

/-- A bounded measurable physical profile can be integrated mode by mode on the
whole source interval, including the scale 1/s at zero. -/
theorem mode_integrable (i : Fin 5) (n : Lattice) {y : ℝ} (hy : 0 < y) (hy4 : y < 4)
    (g : ℝ → V) (hg : AEStronglyMeasurable g (volume.restrict (Ioo (0:ℝ) 4)))
    {D : ℝ} (hD : ∀ s ∈ Ioo (0:ℝ) 4, ‖g s‖ ≤ D) (k : Fin 24) :
    IntegrableOn (modeTerm i n y g k) (Ioo 0 4) := by
  have he : modeTerm i n y g k = fun s => ∑ l : Fin 24, (((s⁻¹:ℝ):ℂ)*coeff i y s n k l) * g s l := by
    funext s; simp only [modeTerm,Matrix.mulVec,dotProduct,Finset.mul_sum,mul_assoc]
  rw [he]
  apply integrable_finset_sum
  intro l _
  apply entry_product i n hy hy4 ((continuous_apply l).comp_aestronglyMeasurable hg) (D := D)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs using (norm_le_pi_norm _ l).trans (hD s hs)

/-- The corrected nonzero Fourier mode recovers every bounded solution of the
normalized radial equation with positive projected trace zero at height four. -/
theorem nonzero_value (n : Lattice) (hn : n ≠ 0) (u g : ℝ → V)
    (hg : AEStronglyMeasurable g (volume.restrict (Ioo (0:ℝ) 4)))
    (hGB : ∃ D : ℝ, ∀ s ∈ Ioo (0:ℝ) 4, ‖g s‖ ≤ D)
    (hUB : ∃ M : ℝ, ∀ s ∈ Ioo (0:ℝ) 4, ‖u s‖ ≤ M)
    (hd : ∀ s ∈ Ioo (0:ℝ) 4, ∀ l, HasDerivAt (fun t => u t l) (rhs n u g s l) s)
    (h4 : ∀ l, Tendsto (fun s => (cR KWXprimeU0.PiCoord *ᵥ u s) l) (𝓝[<] 4) (𝓝 0))
    {y : ℝ} (hy : 0 < y) (hy4 : y < 4) (k : Fin 24) :
    IntegrableOn (modeTerm 0 n y g k) (Ioo 0 4) ∧ (∫ s in Ioo (0:ℝ) 4, modeTerm 0 n y g k s) = u y k := by
  obtain ⟨D,hD⟩ := hGB
  obtain ⟨M,hM⟩ := hUB
  have hi := mode_integrable 0 n hy hy4 g hg hD k
  exact ⟨hi,interior_inverse n hn u g hy hy4 hd k hi (lower_trace n hy hy4 u hM k)
    (upper_trace_of_projection n hn y u hM h4 k)⟩

end Input3SourceInverse
