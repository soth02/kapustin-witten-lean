import Input1PuncturedLimit
import Input1QuotientMass
import Input1NorthCapacityLimit
set_option autoImplicit false
noncomputable section
open Filter MeasureTheory KWKerRealSourceBindCore717 Input1CapExtension
open scoped ContDiff Topology
namespace Input1PuncturedVanishing

/-- The common scalar and charged quotient estimate for the original angular operator.
Only the equatorial weighted L² bound and local boundedness at the regular pole are
needed in addition to the actual homogeneous differential equation off the axis. -/
theorem vanish (lambda : ℝ) (hl : (1/2 : ℝ) ≤ lambda) (hu : lambda ≤ (3/2 : ℝ))
    (G : Space → V) (hs : ContDiffOn ℝ ∞ G domain)
    (hom : ∀ c : ℝ, 0 < c → ∀ x ∈ domain, G (c • x) = c ^ (-(lambda-1)) • G x)
    (pde : Input1PuncturedEnergy.CartesianEquation G)
    (hm : AEStronglyMeasurable (fun p : Sphere => ‖G p.val‖^2) area)
    (hcoll : IntegrableOn (fun p : Sphere => ‖G p.val‖^2 / (tau p)^2) {p : Sphere | tau p ≤ 1/2} area)
    (hbound : ∃ M : ℝ, ∀ᶠ p : Sphere in 𝓝 Input1QuotientIntegrability.north, ‖G p.val‖ ≤ M) :
    ∀ q ∈ domain, G q = 0 := by
  let g := fun p : Sphere => G p.val
  have hcont : ContinuousOn g {p : Sphere | p.val ∈ domain} :=
    hs.continuousOn.comp continuous_subtype_val.continuousOn (fun _ hp => hp)
  obtain ⟨hM,hH⟩ := Input1QuotientMass.mass_hardy g hm hcont hcoll hbound
  obtain ⟨M, hn⟩ := hbound
  obtain ⟨b,hb,hbM⟩ := Input1NorthCapacityLimit.cap_of_eventually_bound g M hn
  have herr := Input1NorthCapacityLimit.energy_tendsto g hm hb (fun p hp _ => hbM p hp)
  apply Input1PuncturedLimit.vanish lambda hl hu G hs hom pde hM hH
    Input1NorthCapacityLimit.outer Input1NorthCapacityLimit.outer_pos _ herr
  exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ Input1NorthCapacityLimit.outer_tendsto
    (Eventually.of_forall Input1NorthCapacityLimit.outer_pos)

end Input1PuncturedVanishing
#print axioms Input1PuncturedVanishing.vanish
