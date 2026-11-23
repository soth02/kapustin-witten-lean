import KerRealSectorTwoSeamAdapter1183
import Mathlib.Analysis.SpecialFunctions.Integrals

/-!
# J10 seam (a) unit F3 (1191): fibre integrability of the sector-2 pair from the pointwise bound

Port of accepted Written 1172 PROOF §5 (last paragraph): for `0 < s`,
`‖pair (co 2 3 f q s) (co 2 2 f q s)‖ ≤ |co 2 3| + |co 2 2| ≤ 2 K s^(-1/2)`; the map is continuous on
`Ioi 0` (from `hf`; `co` is an inner product with a fixed vector); `s^(-1/2)` is interval integrable
(exponent `-1/2 > -1`); hence the pair is interval integrable on `0..y`.

* `Bound1172i`, `Fibre1172ii`: restated verbatim from the accepted contract
  `KerRealSeamAPortContract1186` (src :32-33, :36-40); this module does NOT import that contract.
* `seamA_F3_fibreFromBound1191`: its type is, after unfolding, `KerRealSeamAPort1186.F3_stmt`
  (src :185-186); matched by `example` in the check unit only.
-/

set_option autoImplicit false

namespace KerRealSeamAFibreFromBound1191

open MeasureTheory Set
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWE3HExt146 KWTargetApproximation
open KerRealSectorTwoSeamAdapter1183

/-- Pointwise weakening of accepted Written 1172 (i) (verbatim from contract 1186 src :32-33). -/
def Bound1172i (f : Field) : Prop :=
  ∃ K : ℝ, ∀ z : SpatialPoint, 0 < z 2 → ∀ k : ℕ, k < 6 → |co 2 k f z| ≤ K / Real.sqrt (z 2)

/-- The integrability clause of accepted Written 1172 (ii) (verbatim from contract 1186 src :36-40). -/
def Fibre1172ii (f : Field) : Prop :=
  ∀ q : Fin 2 → ℝ, ∀ y : ℝ, 0 < y →
    IntervalIntegrable
      (fun s => pair (co 2 3 f (![q 0, q 1, s] : SpatialPoint)) (co 2 2 f (![q 0, q 1, s] : SpatialPoint)))
      volume 0 y

/-- The 2-vector (L2) norm of `pair x y` is at most `|x| + |y|`. -/
theorem norm_pair_le_abs_add_abs1191 (x y : ℝ) : ‖pair x y‖ ≤ |x| + |y| := by
  have h2 : ‖pair x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    simp [pair, Fin.sum_univ_two]
  have hn : 0 ≤ ‖pair x y‖ := norm_nonneg _
  have hxy : 0 ≤ |x| * |y| := mul_nonneg (abs_nonneg x) (abs_nonneg y)
  nlinarith [abs_nonneg x, abs_nonneg y, sq_abs x, sq_abs y]

/-- `(x, y) ↦ pair x y` is continuous. -/
theorem continuous_pair1191 : Continuous (fun p : ℝ × ℝ => pair p.1 p.2) := by
  unfold pair
  exact (PiLp.continuous_equiv_symm 2 (fun _ : Fin 2 => ℝ)).comp
    (continuous_fst.matrixVecCons (continuous_snd.matrixVecCons continuous_const))

/-- The vertical line `s ↦ ![q 0, q 1, s]` is continuous. -/
theorem continuous_vertical1191 (q : Fin 2 → ℝ) :
    Continuous (fun s : ℝ => (![q 0, q 1, s] : SpatialPoint)) :=
  continuous_const.matrixVecCons
    (continuous_const.matrixVecCons (continuous_id.matrixVecCons continuous_const))

/-- The fibre pair is continuous on the open half line `Ioi 0` when `f` is continuous on `spatialH`. -/
theorem continuousOn_fibrePair1191 (f : Field) (hf : ContinuousOn f spatialH) (q : Fin 2 → ℝ) :
    ContinuousOn
      (fun s : ℝ => pair (co 2 3 f (![q 0, q 1, s] : SpatialPoint)) (co 2 2 f (![q 0, q 1, s] : SpatialPoint)))
      (Ioi 0) := by
  have hmaps : MapsTo (fun s : ℝ => (![q 0, q 1, s] : SpatialPoint)) (Ioi 0) spatialH := by
    intro s hs
    exact hs
  have hfc : ContinuousOn (fun s : ℝ => f (![q 0, q 1, s] : SpatialPoint)) (Ioi 0) :=
    hf.comp (continuous_vertical1191 q).continuousOn hmaps
  have hco : ∀ k : ℕ, ContinuousOn (fun s : ℝ => co 2 k f (![q 0, q 1, s] : SpatialPoint)) (Ioi 0) := by
    intro k
    unfold co
    exact hfc.inner continuousOn_const
  exact continuous_pair1191.comp_continuousOn ((hco 3).prodMk (hco 2))

/-- Contract unit F3 (`KerRealSeamAPort1186.F3_stmt`, src :185-186): under `hf`, `Bound1172i ⇒ Fibre1172ii`. -/
theorem seamA_F3_fibreFromBound1191 :
    ∀ f : Field, ContDiffOn ℝ (↑(⊤ : ℕ∞)) f spatialH → Bound1172i f → Fibre1172ii f := by
  intro f hf hB q y hy
  obtain ⟨K, hK⟩ := hB
  have hcont := continuousOn_fibrePair1191 f hf.continuousOn q
  have hdom : IntervalIntegrable (fun s : ℝ => 2 * K * s ^ (-(1 / 2 : ℝ))) volume 0 y :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul (2 * K)
  have hI : Set.uIoc (0 : ℝ) y = Ioc 0 y := Set.uIoc_of_le hy.le
  refine hdom.mono_fun' ?_ ?_
  · have hsub : Set.uIoc (0 : ℝ) y ⊆ Ioi 0 := by
      rw [hI]
      exact Ioc_subset_Ioi_self
    exact (hcont.mono hsub).aestronglyMeasurable measurableSet_uIoc
  · refine (ae_restrict_iff' measurableSet_uIoc).2 (Filter.Eventually.of_forall ?_)
    intro s hs
    rw [hI] at hs
    have hs0 : 0 < s := hs.1
    have hval : (![q 0, q 1, s] : SpatialPoint) 2 = s := rfl
    have hz : 0 < (![q 0, q 1, s] : SpatialPoint) 2 := by
      rw [hval]
      exact hs0
    have h3 := hK _ hz 3 (by norm_num)
    have h2 := hK _ hz 2 (by norm_num)
    rw [hval] at h3 h2
    have hrp : s ^ (-(1 / 2 : ℝ)) = (Real.sqrt s)⁻¹ := by
      rw [Real.rpow_neg hs0.le, ← Real.sqrt_eq_rpow]
    show ‖pair (co 2 3 f (![q 0, q 1, s] : SpatialPoint)) (co 2 2 f (![q 0, q 1, s] : SpatialPoint))‖
        ≤ 2 * K * s ^ (-(1 / 2 : ℝ))
    calc ‖pair (co 2 3 f (![q 0, q 1, s] : SpatialPoint)) (co 2 2 f (![q 0, q 1, s] : SpatialPoint))‖
        ≤ |co 2 3 f (![q 0, q 1, s] : SpatialPoint)| + |co 2 2 f (![q 0, q 1, s] : SpatialPoint)| :=
          norm_pair_le_abs_add_abs1191 _ _
      _ ≤ K / Real.sqrt s + K / Real.sqrt s := add_le_add h3 h2
      _ = 2 * K * s ^ (-(1 / 2 : ℝ)) := by
          rw [hrp]
          ring

end KerRealSeamAFibreFromBound1191
