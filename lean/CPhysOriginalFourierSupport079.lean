import CPhysFourierEquatorialCollar053
import Mathlib.Topology.Order.Compact

set_option autoImplicit false

namespace CPhysOriginalFourierSupport079

open KWCPhys363

/-- Exact Cartesian radius identity, including the positive-height pole.
This is not an assertion about the public Pi norm. -/
theorem spatialPoint_radius_square (r : ℝ) (h : Height) (φ : ℝ) :
    (spatialPoint r h φ 0)^2 + (spatialPoint r h φ 1)^2 +
      (spatialPoint r h φ 2)^2 = r^2 := by
  have hh0 : 0 < (h : ℝ) := h.property.1
  have hh1 : (h : ℝ) ≤ 1 := h.property.2
  have hp : 0 ≤ 1 - (h : ℝ)^2 := by nlinarith
  have hs := Real.sq_sqrt hp
  have ht := Real.sin_sq_add_cos_sq φ
  change (r * (Real.sqrt (1 - (h : ℝ)^2) * Real.cos φ))^2 +
    (r * (Real.sqrt (1 - (h : ℝ)^2) * Real.sin φ))^2 +
    (r * (h : ℝ))^2 = r^2
  calc
    _ = r^2 * ((Real.sqrt (1 - (h : ℝ)^2))^2 *
        ((Real.sin φ)^2 + (Real.cos φ)^2) + (h : ℝ)^2) := by ring
    _ = r^2 := by rw [hs, ht]; ring

/-- The exact frozen target: all constants precede all modes, radii and heights. -/
theorem original_profile_common_support
    (v : KWA3StaticSlices.SliceCorrection)
    (hv : KWA3SliceCore.SliceCore v) :
    ∃ lo hi eps : ℝ, lo < hi ∧ 0 < eps ∧
      ∀ (n : ℤ) (t : ℝ) (h : KWCPhys363.Height),
        (t < lo ∨ hi < t ∨ (h : ℝ) < eps) →
          KWCPhys363.prof v n t h = 0 := by
  obtain ⟨δ, hδ, hgap⟩ := CPhysFourierEquatorialCollar053.prof_height_gap v hv
  let Q : Cartesian → ℝ := fun z => (z 0)^2 + (z 1)^2 + (z 2)^2
  have hQ : Continuous Q :=
    (((continuous_apply (0 : Fin 3)).pow 2).add
      ((continuous_apply (1 : Fin 3)).pow 2)).add
        ((continuous_apply (2 : Fin 3)).pow 2)
  obtain ⟨m, hm⟩ := hv.2.1.bddAbove_image hQ.continuousOn
  have hbound : ∀ z ∈ tsupport (KWA3SliceCore.sliceValue v), Q z ≤ m :=
    fun z hz => hm ⟨z, hz, rfl⟩
  let R : ℝ := max (δ + 1) (|m| + 1)
  have hRδ : δ < R := by
    have := le_max_left (δ + 1) (|m| + 1)
    dsimp [R]; linarith
  have hR0 : 0 < R := lt_trans hδ hRδ
  have hR1 : 1 ≤ R := by
    have := le_max_right (δ + 1) (|m| + 1)
    have := abs_nonneg m
    dsimp [R]; linarith
  have hmR : m < R := by
    have := le_max_right (δ + 1) (|m| + 1)
    have := le_abs_self m
    dsimp [R]; linarith
  have hmR2 : m < R^2 := by nlinarith
  have hupper : ∀ (n : ℤ) (t : ℝ) (h : Height), R < Real.exp t → prof v n t h = 0 := by
    intro n t h hRt
    have hr2 : m < (Real.exp t)^2 := by
      nlinarith [Real.exp_pos t]
    have hzero : ∀ φ : ℝ, sourceValue v (spatialPoint (Real.exp t) h φ) = 0 := by
      intro φ
      have hzK : spatialPoint (Real.exp t) h φ ∉
          tsupport (KWA3SliceCore.sliceValue v) := by
        intro hzK
        have hb := hbound _ hzK
        have he : Q (spatialPoint (Real.exp t) h φ) = (Real.exp t)^2 :=
          spatialPoint_radius_square (Real.exp t) h φ
        rw [he] at hb
        exact (not_lt_of_ge hb) hr2
      have hz := image_eq_zero_of_nmem_tsupport hzK
      have hfst : v.1 (spatialPoint (Real.exp t) h φ) = 0 := by
        simpa only [KWA3SliceCore.sliceValue, Prod.fst_zero] using congrArg Prod.fst hz
      have hsnd : v.2 (spatialPoint (Real.exp t) h φ) = 0 := by
        simpa only [KWA3SliceCore.sliceValue, Prod.snd_zero] using congrArg Prod.snd hz
      funext k
      simp [sourceValue, hfst, hsnd]
    funext k
    simp [prof, mv, hzero]
  refine ⟨Real.log δ, Real.log R, δ / R,
    Real.log_lt_log hδ hRδ, div_pos hδ hR0, ?_⟩
  intro n t h hh
  rcases hh with hlo | hhi | heps
  · apply hgap n t h
    have het : Real.exp t < δ := (Real.lt_log_iff_exp_lt hδ).mp hlo
    have heh : Real.exp t * (h : ℝ) ≤ Real.exp t := by
      simpa using mul_le_mul_of_nonneg_left h.property.2 (Real.exp_pos t).le
    exact lt_of_le_of_lt heh het
  · exact hupper n t h ((Real.log_lt_iff_lt_exp hR0).mp hhi)
  · by_cases ht : R < Real.exp t
    · exact hupper n t h ht
    · apply hgap n t h
      have hRh : R * (h : ℝ) < δ := by
        have := (lt_div_iff₀ hR0).mp heps
        simpa only [mul_comm] using this
      exact lt_of_le_of_lt
        (mul_le_mul_of_nonneg_right (le_of_not_gt ht) h.property.1.le) hRh

end CPhysOriginalFourierSupport079
