import Input1Case2Trace
import Input1OriginalPoleBounds
import Input1QuotientMass
set_option autoImplicit false
noncomputable section
open Filter MeasureTheory KWKerRealSourceBindCore717 KWKerRealRadialBind718 KWISpecSourceCompletion735
open Input1Case2Quotient Input1Case2Gauge Input1Case2Embedding Input1CapExtension Input1UpperGraphGeometry1547
open scoped ContDiff Topology
open Input1Case2Trace
namespace Input1Case2Data

theorem pole (lambda : ℝ) (hl : (1/2 : ℝ) ≤ lambda) (hu : lambda ≤ (3/2 : ℝ))
    (zeta : SourceHS735) (f0 : Sphere → V) (hf : MemLp f0 2 area)
    (hclass : hf.toLp f0 = sourceInclusion735 zeta) (H : E → V)
    (hae : ∀ᵐ p ∂area, f0 p = H (diskCoordinates p))
    (hs : ContDiffOn ℝ ∞ (Input1SameClass.cone lambda H) {x : Space | 0 < x 2})
    (hXi : ∀ x : Space, 0 < x 2 → Xi2 (Input1SameClass.cone lambda H) x = 0) :
    ∃ K : ℝ, ∀ᶠ p in 𝓝 Input1QuotientIntegrability.north,
      ‖G (Input1SameClass.cone lambda H) p.val‖ ≤ K := by
  obtain ⟨K,_,hK⟩ := (Input1OriginalPoleBounds.bounds lambda hl hu zeta f0 hf hclass H hae hs hXi).1
  have tend : Tendsto (fun p : Sphere => p.val) (𝓝 Input1QuotientIntegrability.north) (𝓝 (sigma 2)) :=
    continuous_subtype_val.continuousAt
  have hupp : ∀ᶠ p : Sphere in 𝓝 Input1QuotientIntegrability.north, p ∈ upper :=
    upper_open.mem_nhds (by change 0 < (sigma 2) 2; simp [sigma])
  refine ⟨K,?_⟩
  filter_upwards [tend.eventually hK,hupp] with p hp hpu
  rw [G,norm_embed,ratio]
  exact hp p rfl hpu

theorem mass_hardy (lambda : ℝ) (hl : (1/2 : ℝ) ≤ lambda) (hu : lambda ≤ (3/2 : ℝ))
    (zeta : SourceHS735) (f0 : Sphere → V) (hf : MemLp f0 2 area)
    (hclass : hf.toLp f0 = sourceInclusion735 zeta) (H : E → V)
    (hae : ∀ᵐ p ∂area, f0 p = H (diskCoordinates p))
    (hs : ContDiffOn ℝ ∞ (Input1SameClass.cone lambda H) {x : Space | 0 < x 2})
    (hXi : ∀ x : Space, 0 < x 2 → Xi2 (Input1SameClass.cone lambda H) x = 0) :
    let psi := Input1SameClass.cone lambda H
    Integrable (fun p : Sphere => ‖G psi p.val‖^2) area ∧
    Integrable (fun p : Sphere => ‖(tau p)⁻¹ • G psi p.val‖^2) area := by
  let psi := Input1SameClass.cone lambda H
  apply Input1QuotientMass.mass_hardy (fun p => G psi p.val) (measurable _ hs)
    ((smooth psi hs).continuousOn.comp continuous_subtype_val.continuousOn (fun _ hp => hp))
  · simp only [G,norm_embed]
    exact collar_hardy lambda H f0 hf hae hs
  · exact pole lambda hl hu zeta f0 hf hclass H hae hs hXi

end Input1Case2Data
#print axioms Input1Case2Data.pole
#print axioms Input1Case2Data.mass_hardy
