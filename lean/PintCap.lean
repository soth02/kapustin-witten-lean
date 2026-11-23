import CapBasisConsumer341
import Seam287
import Mathlib.Analysis.Normed.Group.Bounded

set_option autoImplicit false

namespace KWPintCap

open KWA3StaticSlices

/-- Height is coordinate 2, with the literal strict OmegaSet face. -/
theorem omega_height (R h : Real) (z : SpatialPoint)
    (hz : z ∈ KWEnergyStepC3S12Seam287.OmegaSet R h) : h / 2 < z 2 := by
  exact hz.2

/-- The two radii have the identical Euclidean formula. -/
theorem radius_eq_rad (z : SpatialPoint) :
    KWCapBasisConsumer341.radius z = KWEnergyStepC3S7Lean246.rad z := rfl

theorem omega_subset_cap (R h : Real) :
    KWEnergyStepC3S12Seam287.OmegaSet R h ⊆ KWCapBasisConsumer341.cap R h := by
  intro z hz
  exact ⟨le_of_lt hz.1, le_of_lt hz.2⟩

/-- Each coordinate is bounded by the Euclidean radius, including negative coordinates. -/
theorem abs_coord_le_radius (z : SpatialPoint) (i : Fin 3) :
    |z i| ≤ KWCapBasisConsumer341.radius z := by
  unfold KWCapBasisConsumer341.radius
  apply Real.abs_le_sqrt
  fin_cases i <;> simp <;> nlinarith [sq_nonneg (z 0), sq_nonneg (z 1), sq_nonneg (z 2)]

theorem radius_continuous : Continuous KWCapBasisConsumer341.radius := by
  unfold KWCapBasisConsumer341.radius
  exact Real.continuous_sqrt.comp
    (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2) |>.add
      ((continuous_apply 2).pow 2))

theorem cap_isClosed (R h : Real) : IsClosed (KWCapBasisConsumer341.cap R h) := by
  exact (isClosed_le radius_continuous continuous_const).inter
    (isClosed_le continuous_const (continuous_apply 2))

/-- Bound in the ambient supremum norm; max handles negative radii and empty caps. -/
theorem cap_isBounded (R h : Real) : Bornology.IsBounded (KWCapBasisConsumer341.cap R h) := by
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨max (2 * R + 2) 0, ?_⟩
  intro z hz
  apply (pi_norm_le_iff_of_nonneg (le_max_right _ _)).mpr
  intro i
  rw [Real.norm_eq_abs]
  exact (abs_coord_le_radius z i).trans (hz.1.trans (le_max_left _ _))

theorem cap_isCompact (R h : Real) : IsCompact (KWCapBasisConsumer341.cap R h) := by
  exact Metric.isCompact_of_isClosed_isBounded (cap_isClosed R h) (cap_isBounded R h)

end KWPintCap
