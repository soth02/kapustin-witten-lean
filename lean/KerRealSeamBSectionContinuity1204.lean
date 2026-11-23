import KerRealSeamBUniformBound1201
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Seam (b) U2: continuity of the literal bottom-anchored primitives

Only accepted theorem suppliers are imported. The sorry-bearing 1183 contract is
confined to the check unit. R integrates co 2 3; I integrates co 2 2, from 0 to y.
The approximation heights y/(n+1) include the allowed endpoint epsilon = y at n=0.
No value, derivative, or limit of the field at the bottom face is assumed.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace KerRealSeamBSectionContinuity1204

open Filter KWJoinObjects796 KWA3SliceCore
open scoped Topology
open KerRealSeamBSectionPair1189 (primR primI Fibre1172ii)
open KerRealSeamBTruncatedPrimitives1192 (truncR truncI)
open KerRealSeamAFibreFromBound1191 (Bound1172i)

/-- The literal 1183 U2 statement, at accepted premise-free objects. -/
def U2Stmt1204 : Prop :=
  ∀ f : Field, ContDiffOn ℝ (↑(⊤ : ℕ∞)) f spatialH → Bound1172i f → Fibre1172ii f →
    ∀ y : ℝ, 0 < y → Continuous (primR f y) ∧ Continuous (primI f y)

/-- Uniformly approximating the literal primitives by smooth truncated primitives
proves continuity at each positive height, with exactly the contract's binders. -/
theorem seamB_sectionContinuous1204 : U2Stmt1204 := by
  intro f hf hB hF y hy
  obtain ⟨K, _hKnonneg, hK⟩ := KerRealSeamBUniformBound1201.seamB_uniformBound1201 f hB hF
  let e : ℕ → ℝ := fun n => y / ((n : ℝ) + 1)
  have hepos (n : ℕ) : 0 < e n := by
    dsimp [e]
    positivity
  have hele (n : ℕ) : e n ≤ y := by
    exact div_le_self hy.le (by have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
  have helim : Tendsto e atTop (𝓝 0) := by
    simpa only [e, div_eq_mul_inv, one_mul, mul_zero] using
      (tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ => y * (1 / ((n : ℝ) + 1))) atTop (𝓝 (y * 0)))
  have hKlim : Tendsto (fun n => K * Real.sqrt (e n)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, mul_zero] using
      (tendsto_const_nhds.mul ((Real.continuous_sqrt.tendsto 0).comp helim))
  have uniform (g : (Fin 2 → ℝ) → ℝ) (G : ℕ → (Fin 2 → ℝ) → ℝ)
      (hG : ∀ n q, |g q - G n q| ≤ K * Real.sqrt (e n)) :
      TendstoUniformly G g atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro δ hδ
    have hsmall : ∀ᶠ n in atTop, K * Real.sqrt (e n) < δ :=
      hKlim.eventually_lt tendsto_const_nhds hδ
    filter_upwards [hsmall] with n hn q
    rw [Real.dist_eq]
    exact (hG n q).trans_lt hn
  have hc (n : ℕ) :=
    KerRealSeamBTruncatedPrimitives1192.seamB_truncatedPrimitives1192 f hf (e n) y (hepos n) (hele n)
  exact ⟨(uniform (primR f y) (fun n => truncR f (e n) y)
      (fun n q => (hK (e n) y (hepos n) (hele n) q).1)).continuous
        (Eventually.of_forall fun n => (hc n).1.continuous),
    (uniform (primI f y) (fun n => truncI f (e n) y)
      (fun n q => (hK (e n) y (hepos n) (hele n) q).2)).continuous
        (Eventually.of_forall fun n => (hc n).2.1.continuous)⟩

end KerRealSeamBSectionContinuity1204
