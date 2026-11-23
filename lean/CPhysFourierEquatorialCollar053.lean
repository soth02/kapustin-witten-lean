import CPhysData
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Support

set_option autoImplicit false

namespace CPhysFourierEquatorialCollar053

open KWCPhys363

/-- Compact support in the open halfspace gives a strictly positive height gap.
The compact-order API also applies when the support is empty. -/
theorem source_height_gap
    (v : KWA3StaticSlices.SliceCorrection)
    (hv : KWA3SliceCore.SliceCore v) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : Cartesian, z 2 < δ → sourceValue v z = 0 := by
  obtain ⟨δ, hδ, hK⟩ := hv.2.1.exists_forall_le'
    (continuous_apply (2 : Fin 3)).continuousOn
    (show ∀ z ∈ tsupport (KWA3SliceCore.sliceValue v), (0 : ℝ) < z 2 from
      fun z hz => hv.2.2 hz)
  refine ⟨δ, hδ, ?_⟩
  intro z hz
  have hzK : z ∉ tsupport (KWA3SliceCore.sliceValue v) := by
    intro hzK
    exact (not_lt_of_ge (hK z hzK)) hz
  have hzero := image_eq_zero_of_nmem_tsupport hzK
  have hfst : v.1 z = 0 := by
    simpa only [KWA3SliceCore.sliceValue, Prod.fst_zero] using congrArg Prod.fst hzero
  have hsnd : v.2 z = 0 := by
    simpa only [KWA3SliceCore.sliceValue, Prod.snd_zero] using congrArg Prod.snd hzero
  funext k
  simp [sourceValue, hfst, hsnd]

theorem spatialPoint_height (r : ℝ) (h : Height) (φ : ℝ) :
    spatialPoint r h φ 2 = r * (h : ℝ) := by
  simp [spatialPoint, spherePoint]

/-- The original Fourier integrand vanishes for every azimuth below the gap. -/
theorem prof_height_gap
    (v : KWA3StaticSlices.SliceCorrection)
    (hv : KWA3SliceCore.SliceCore v) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (n : ℤ) (t : ℝ) (h : KWCPhys363.Height),
        Real.exp t * (h : ℝ) < δ →
          KWCPhys363.prof v n t h = 0 := by
  obtain ⟨δ, hδ, hsource⟩ := source_height_gap v hv
  refine ⟨δ, hδ, ?_⟩
  intro n t h hh
  have hzero : ∀ φ : ℝ, sourceValue v (spatialPoint (Real.exp t) h φ) = 0 := by
    intro φ
    apply hsource
    simpa only [spatialPoint_height] using hh
  funext k
  simp [prof, mv, hzero]

/-- At fixed log-radius the collar is uniform in the signed Fourier mode. -/
theorem prof_equatorial_collar
    (v : KWA3StaticSlices.SliceCorrection)
    (hv : KWA3SliceCore.SliceCore v) (t : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (n : ℤ) (h : KWCPhys363.Height),
        (h : ℝ) < ε →
          KWCPhys363.prof v n t h = 0 := by
  obtain ⟨δ, hδ, hgap⟩ := prof_height_gap v hv
  refine ⟨δ / Real.exp t, div_pos hδ (Real.exp_pos t), ?_⟩
  intro n h hh
  apply hgap n t h
  exact (mul_comm (Real.exp t) (h : ℝ)) ▸
    ((lt_div_iff₀ (Real.exp_pos t)).mp hh)

end CPhysFourierEquatorialCollar053
