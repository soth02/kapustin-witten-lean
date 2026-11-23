import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Data.Real.Archimedean

/-!
# KERNEL-LEAF-L1E-SCALEND-Lean (job kernel-leaf-l1e-scalend-lean-124)

Lean twin of the accepted written leaf L1e-SCALEND (review 090, PROOF.md lines 18-20, 119-120).

Value type: everything here is REAL.  The scalar profile `U` is a real function of the real coordinates
`(x, w, y)` of the upper half-space `ℂ × (0,∞)` (`z = x + i w`, `|z|^2 = x^2 + w^2`), exactly as in 086:19-23
(S1-S3 are real scalar statements).  No component of the 24-real `SliceCorrection` occurs, so no
complexification transfer is used or needed.  The corpus objects `SliceCore`, `spatialDensity` and
`A3CoreIBP` concern the 24-component correction field and do not express the scalar end profile; the new
definitions below are anchored to the written objects by `u2_eq_U2`, `rad_sq` and `mem_endRegion`.

The accepted 016/090 barrier enters as the NAMED hypothesis `hBar` (pattern CORE-E-COND-Lean, packet 112).
-/

open Filter Topology

namespace KWScalarEnd124

/-- `u_2 = log(y(x^2+w^2) + 4y^3/3)` (011END:60, 090 PROOF.md:18). -/
noncomputable def u2 (x w y : ℝ) : ℝ := Real.log (y * (x ^ 2 + w ^ 2) + 4 * y ^ 3 / 3)

/-- `r = |(z, y)|` in `ℝ^3`, `|z|^2 = x^2 + w^2`. -/
noncomputable def rad (x w y : ℝ) : ℝ := Real.sqrt (x ^ 2 + w ^ 2 + y ^ 2)

/-- The end region `{r ≥ R, y > 0}`. -/
def endRegion (R : ℝ) : Set (ℝ × ℝ × ℝ) := {p | R ≤ rad p.1 p.2.1 p.2.2 ∧ 0 < p.2.2}

/-- `η_0(R) = sup_{r ≥ R, y > 0} |U - u_2|` (090 PROOF.md:20), as a real `iSup` over the region. -/
noncomputable def eta0 (U : ℝ → ℝ → ℝ → ℝ) (R : ℝ) : ℝ :=
  ⨆ p : endRegion R, |U p.1.1 p.1.2.1 p.1.2.2 - u2 p.1.1 p.1.2.1 p.1.2.2|

/-- Anchor (seam E0, 090 PROOF.md:22-24): `u_2` is 016's `U_2 = log[y(|z|^2 + 4y^2/3)]`. -/
theorem u2_eq_U2 (x w y : ℝ) : u2 x w y = Real.log (y * ((x ^ 2 + w ^ 2) + 4 * y ^ 2 / 3)) := by
  unfold u2; congr 1; ring

/-- Anchor: `rad` is the Euclidean radius of `ℝ^3`. -/
theorem rad_sq (x w y : ℝ) : rad x w y ^ 2 = x ^ 2 + w ^ 2 + y ^ 2 := by
  unfold rad; exact Real.sq_sqrt (by positivity)

theorem rad_nonneg (x w y : ℝ) : 0 ≤ rad x w y := Real.sqrt_nonneg _

theorem rad_axis {y : ℝ} (hy : 0 ≤ y) : rad 0 0 y = y := by
  unfold rad; simp [Real.sqrt_sq hy]

/-- Anchor: membership in the end region is literally `R ≤ r ∧ 0 < y`. -/
theorem mem_endRegion (R x w y : ℝ) : (x, w, y) ∈ endRegion R ↔ R ≤ rad x w y ∧ 0 < y := Iff.rfl

theorem eta0_nonneg (U : ℝ → ℝ → ℝ → ℝ) (R : ℝ) : 0 ≤ eta0 U R :=
  Real.iSup_nonneg fun _ => abs_nonneg _

/-- First discriminator: under the barrier the supremum defining `η_0(R)` is bounded above. -/
theorem eta0_bddAbove (U : ℝ → ℝ → ℝ → ℝ) (R₀ A R : ℝ) (hR₀ : 0 < R₀) (hR : R₀ ≤ R)
    (hBar : ∀ x w y : ℝ, 0 < y → R₀ ≤ rad x w y → |U x w y - u2 x w y| ≤ A * R₀ / rad x w y) :
    BddAbove (Set.range fun p : endRegion R => |U p.1.1 p.1.2.1 p.1.2.2 - u2 p.1.1 p.1.2.1 p.1.2.2|) := by
  have hRpos : 0 < R := lt_of_lt_of_le hR₀ hR
  have hAR : 0 ≤ A * R₀ := by
    have h := hBar 0 0 R₀ hR₀ (by rw [rad_axis hR₀.le])
    rw [rad_axis hR₀.le] at h
    have h2 := mul_nonneg ((abs_nonneg _).trans h) hR₀.le
    rwa [div_mul_cancel₀ _ hR₀.ne'] at h2
  refine ⟨A * R₀ / R, ?_⟩
  rintro _ ⟨⟨⟨x, w, y⟩, hr, hy⟩, rfl⟩
  have hr' : R ≤ rad x w y := hr
  exact (hBar x w y hy (hR.trans hr')).trans (div_le_div_of_nonneg_left hAR hRpos hr')

/-- **L1e-SCALEND (primary export).** For `a > 0`, real `U`, and the named 016/090 barrier `hBar` with its
constants `R₀ ≥ 4a`, `A`: `η_0(R) ≤ A R₀ / R` for `R ≥ R₀`, and `η_0(R) → 0` as `R → ∞`. -/
theorem scalar_end_eta0 (U : ℝ → ℝ → ℝ → ℝ) (a R₀ A : ℝ) (ha : 0 < a) (hR₀ : 4 * a ≤ R₀)
    (hBar : ∀ x w y : ℝ, 0 < y → R₀ ≤ rad x w y → |U x w y - u2 x w y| ≤ A * R₀ / rad x w y) :
    (∀ R : ℝ, R₀ ≤ R → eta0 U R ≤ A * R₀ / R) ∧ Tendsto (eta0 U) atTop (𝓝 0) := by
  have hR₀pos : 0 < R₀ := by linarith
  have hAR : 0 ≤ A * R₀ := by
    have h := hBar 0 0 R₀ hR₀pos (by rw [rad_axis hR₀pos.le])
    rw [rad_axis hR₀pos.le] at h
    have h2 := mul_nonneg ((abs_nonneg _).trans h) hR₀pos.le
    rwa [div_mul_cancel₀ _ hR₀pos.ne'] at h2
  have hbound : ∀ R : ℝ, R₀ ≤ R → eta0 U R ≤ A * R₀ / R := by
    intro R hR
    have hRpos : 0 < R := lt_of_lt_of_le hR₀pos hR
    refine Real.iSup_le ?_ (div_nonneg hAR hRpos.le)
    rintro ⟨⟨x, w, y⟩, hr, hy⟩
    have hr' : R ≤ rad x w y := hr
    exact (hBar x w y hy (hR.trans hr')).trans (div_le_div_of_nonneg_left hAR hRpos hr')
  refine ⟨hbound, ?_⟩
  have hlim : Tendsto (fun R : ℝ => A * R₀ / R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun R => eta0_nonneg U R) ?_
  filter_upwards [eventually_ge_atTop R₀] with R hR using hbound R hR

/-- Card wording with `hBar` as an existential (`∃ R₀ ≥ 4a, A`).  The conclusion re-exports the same
witnesses.  NOTE (documented in COUNTERCHECKS.md): in this purely existential form `ha` is mathematically
redundant; its load-bearing role is certified on `scalar_end_eta0`. -/
theorem scalar_end_eta0_exists (U : ℝ → ℝ → ℝ → ℝ) (a : ℝ) (ha : 0 < a)
    (hBar : ∃ R₀ A : ℝ, 4 * a ≤ R₀ ∧
      ∀ x w y : ℝ, 0 < y → R₀ ≤ rad x w y → |U x w y - u2 x w y| ≤ A * R₀ / rad x w y) :
    ∃ R₀ A : ℝ, 4 * a ≤ R₀ ∧ (∀ R : ℝ, R₀ ≤ R → eta0 U R ≤ A * R₀ / R) ∧
      Tendsto (eta0 U) atTop (𝓝 0) := by
  obtain ⟨R₀, A, hR₀, hB⟩ := hBar
  exact ⟨R₀, A, hR₀, scalar_end_eta0 U a R₀ A ha hR₀ hB⟩

end KWScalarEnd124
