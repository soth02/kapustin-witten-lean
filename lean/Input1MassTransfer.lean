import Input1SquaredMass
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace Input1MassTransfer

variable {α β V W : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [NormedAddCommGroup V] [NormedAddCommGroup W] {μ : Measure α} {ν : Measure β}

theorem memLp_of_mass_bound (C : ℝ≥0∞) (hc : C ≠ ⊤) (g : β → W) (f : α → V)
    (hm : AEStronglyMeasurable g ν) (hf : MemLp f 2 μ)
    (h : (∫⁻ x, ‖g x‖ₑ^2 ∂ν) ≤ C * (∫⁻ y, ‖f y‖ₑ^2 ∂μ)) : MemLp g 2 ν :=
  (Input1SquaredMass.memLp_iff g).mpr ⟨hm,h.trans_lt
    (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hc) ((Input1SquaredMass.memLp_iff f).mp hf).2)⟩

theorem tendsto_of_mass_bound {ι : Type*} {l : Filter ι} (C : ℝ≥0∞) (hc : C ≠ ⊤)
    (g : ι → β → W) (f : ι → α → V)
    (hf : Tendsto (fun i => ∫⁻ y, ‖f i y‖ₑ^2 ∂μ) l (𝓝 0))
    (h : ∀ i, (∫⁻ x, ‖g i x‖ₑ^2 ∂ν) ≤ C * (∫⁻ y, ‖f i y‖ₑ^2 ∂μ)) :
    Tendsto (fun i => eLpNorm (g i) 2 ν) l (𝓝 0) := by
  apply (Input1SquaredMass.tendsto_iff _).mpr
  have upper : Tendsto (fun i => C * (∫⁻ y, ‖f i y‖ₑ^2 ∂μ)) l (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hf (Or.inr hc)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds upper (fun _ => zero_le _) h

end Input1MassTransfer
