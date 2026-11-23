import Input1LocalLiftMass
import Input1AngularGraphMass
import Input1MassTransfer
set_option autoImplicit false
open KWKerRealSourceBindCore717 KWKerRealRadialBind718 KWISpecSourceCompletion735
open Filter MeasureTheory Set Input1ConeWeakLift
open scoped ENNReal Topology
namespace Input1CartesianGraphLimit

/-- The same angular core sequence approximates the actual lift and has vanishing
Cartesian Xi₂ residual locally on every compact subset of the positive cone. -/
theorem approximation (lambda : ℝ) (z : SourceHS735)
    (he : sourceOmega735 z = lambda • sourceInclusion735 z)
    (f : Sphere → V) (hm : Measurable f) (hf : MemLp f 2 area)
    (hc : hf.toLp f = sourceInclusion735 z) :
    ∃ u : ℕ → Core, ∀ K : Set Space, IsCompact K → K ⊆ {x : Space | 0 < x 2} →
      Tendsto (fun n => eLpNorm (fun x => coreLift lambda (u n) x - lift lambda f x) 2
        (volume.restrict K)) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (Xi2 (coreLift lambda (u n))) 2 (volume.restrict K)) atTop (𝓝 0) := by
  obtain ⟨u,he',hr'⟩ := Input1AngularGraphMass.graph_masses lambda z he f hf hc
  refine ⟨u,?_⟩
  intro K hK hu
  obtain ⟨C,hC,heB⟩ := Input1LocalLiftMass.bound lambda K hK hu
  obtain ⟨D,hD,hrB⟩ := Input1LocalLiftMass.bound (lambda+1) K hK hu
  have hzero (x : Space) (hx : x ∈ K) : x ≠ 0 := by
    rintro rfl
    simpa using hu hx
  constructor
  · apply Input1MassTransfer.tendsto_of_mass_bound C hC _ _ he'
    intro n
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (heB (fun p => (u n).val p - f p)
      ((core_continuous _).measurable.sub hm))
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    rw [Input1LocalLiftMass.error_on lambda _ f x (hzero x hx)]
  · apply Input1MassTransfer.tendsto_of_mass_bound D hD _ _ hr'
    intro n
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (hrB (fun p => Omega (u n) p - lambda • (u n).val p)
      ((Omega_continuous _).measurable.sub (measurable_const.smul (core_continuous _).measurable)))
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    simp only [← ofReal_norm_eq_enorm,Input1LocalLiftMass.residual_norm_on lambda _ x (hzero x hx)]

end Input1CartesianGraphLimit
#print axioms Input1CartesianGraphLimit.approximation
