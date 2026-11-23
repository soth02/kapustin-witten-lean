import Lin368
/-! Job 368 first test: `DomS k` elaborates and `LS k` is additive on two explicit elements
(272's `vH k 1`, Seam272:151, and `wX k`, Nonvac272:11). -/
noncomputable section
namespace KWL368F
open KWMW268 KWMW272 KWL368

theorem vH_mem (k : ℕ) (mu : ℝ) : vH k mu ∈ DomS k := (vH_in_HmuS k mu).1

theorem wX_mem (k : ℕ) : KWMW272X.wX k ∈ DomS k := (KWMW272X.wX_in_XlamS k 0).1

theorem first_add (k : ℕ) :
    LS k (⟨vH k 1, vH_mem k 1⟩ + ⟨KWMW272X.wX k, wX_mem k⟩) =
      LS k ⟨vH k 1, vH_mem k 1⟩ + LS k ⟨KWMW272X.wX k, wX_mem k⟩ := map_add _ _ _

/-- The same identity through the pointwise formula (not just `map_add`): the sum field is read by `physS`. -/
theorem first_add_pt (k : ℕ) (m : MPt k) :
    physS (lift k (vH k 1 + KWMW272X.wX k)) (chart k m) =
      physS (lift k (vH k 1)) (chart k m) + physS (lift k (KWMW272X.wX k)) (chart k m) := by
  rw [lift_add]; exact physS_add (vH_mem k 1) (wX_mem k) _

end KWL368F
