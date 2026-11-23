import Input3BoundedModeInverse
import Input3ModalDerivativeRows

open GmOffDiagSym159 Input3SeparatedKernel Input3SourceHeight Input3FiniteSourceAction
open MeasureTheory Set Filter
open scoped Matrix Interval Topology
set_option autoImplicit false
noncomputable section
namespace Input3SourceInverse

theorem nonzero_rows (n : Lattice) (hn : n ≠ 0) (u g : ℝ → V)
    (hg : AEStronglyMeasurable g (volume.restrict (Ioo (0:ℝ) 4)))
    (hGB : ∃ D : ℝ, ∀ s ∈ Ioo (0:ℝ) 4, ‖g s‖ ≤ D)
    (hUB : ∃ M : ℝ, ∀ s ∈ Ioo (0:ℝ) 4, ‖u s‖ ≤ M)
    (hd : ∀ s ∈ Ioo (0:ℝ) 4, ∀ l, HasDerivAt (fun t => u t l) (rhs n u g s l) s)
    (h4 : ∀ l, Tendsto (fun s => (cR KWXprimeU0.PiCoord *ᵥ u s) l) (𝓝[<] 4) (𝓝 0))
    {y : ℝ} (hy : 0 < y) (hy4 : y < 4) :
    (∀ i k, IntegrableOn (modeTerm i n y g k) (Ioo 0 4)) ∧
    (∀ k, applied 0 n y g k = u y k) ∧
    (∀ j : Fin 3, ∀ k, applied j.succ.castSucc n y g k = (Complex.I * ((y*xi n j:ℝ):ℂ)) * u y k) ∧
    (∀ k, applied 4 n y g k = (y:ℂ) * deriv (fun t => u t k) y) := by
  have hv := nonzero_value n hn u g hg hGB hUB hd h4 hy hy4
  obtain ⟨D,hD⟩ := hGB
  exact ⟨fun i k => mode_integrable i n hy hy4 g hg hD k,
    all_rows_of_value n u g hy (hd y ⟨hy,hy4⟩) (fun k => (hv k).1) (fun k => (hv k).2)⟩

end Input3SourceInverse
