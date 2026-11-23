import KerRealSectorTwoSeamAdapter1183

/-!
# J10 seam (a) unit SA0 (1190): sector-2 coordinate norm identity and bound

Contract unit `KerRealSeamAPort1186.SA0_stmt` (src/KerRealSeamAPortContract1186.lean:86-89, sha256 ac188a95...4fce),
restated verbatim under this namespace with the contract's `open` lines; this module does NOT import the contract.
Port source: accepted Written 1172 PROOF §2 (orthonormal sector-2 coordinates).
-/

set_option autoImplicit false

namespace KerRealSeamACoordNorm1190

open MeasureTheory Set
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWE3HExt146 KWTargetApproximation
open KerRealSectorTwoSeamAdapter1183

/-- Verbatim restatement of the contract unit `KerRealSeamAPort1186.SA0_stmt`. -/
def SA0_coordNorm_stmt1190 : Prop :=
  ∀ (f : Field) (x : KerRealE1SymbolBridge924.Z),
    ‖F2 f x‖ ^ 2 = ∑ k ∈ Finset.range 6, (co 2 k f x) ^ 2 ∧
    ∀ k : ℕ, k < 6 → |co 2 k f x| ≤ ‖F2 f x‖

/-- Coordinate spelling of `F2` (definitional): the `i`-th Euclidean coordinate is `co 2 i`. -/
theorem F2_coord_apply1190 (f : Field) (x : KerRealE1SymbolBridge924.Z) (i : Fin 6) :
    F2 f x i = co 2 (i : ℕ) f x := rfl

/-- SA0, identity: `‖F2 f x‖² = Σ_{k<6} (co 2 k f x)²` (`EuclideanSpace.norm_eq`, then `Fin 6` to `range 6`). -/
theorem F2_normSq_eq_sum1190 (f : Field) (x : KerRealE1SymbolBridge924.Z) :
    ‖F2 f x‖ ^ 2 = ∑ k ∈ Finset.range 6, (co 2 k f x) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))]
  simp only [F2_coord_apply1190, Real.norm_eq_abs, sq_abs]
  exact Fin.sum_univ_eq_sum_range (fun k => (co 2 k f x) ^ 2) 6

/-- SA0, bound: `|co 2 k f x| ≤ ‖F2 f x‖` for `k < 6` (one term of the sum of squares). -/
theorem co2_abs_le_normF2_1190 (f : Field) (x : KerRealE1SymbolBridge924.Z) (k : ℕ) (hk : k < 6) :
    |co 2 k f x| ≤ ‖F2 f x‖ := by
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [F2_normSq_eq_sum1190]
  exact Finset.single_le_sum (f := fun j => (co 2 j f x) ^ 2) (fun i _ => sq_nonneg _)
    (Finset.mem_range.mpr hk)

/-- Contract unit SA0 (`KerRealSeamAPort1186.SA0_stmt`, after unfolding `SA0_coordNorm_stmt1190`). -/
theorem seamA_SA0_coordNorm1190 : SA0_coordNorm_stmt1190 :=
  fun f x => ⟨F2_normSq_eq_sum1190 f x, fun k hk => co2_abs_le_normF2_1190 f x k hk⟩

end KerRealSeamACoordNorm1190
