/-
  Packet 091 lane C — boundary behaviour of the frozen form `S`.

  Uses ONLY clauses 2-4 of `Y091` (collar, boundedness of `y 0`, `y 1` near the
  left pole, decay of `y 2`).  No calculus from lane A, no algebraic identity
  from lane B, no sign statement.
-/
import Mathlib.Topology.Order.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import SeedData091

set_option autoImplicit false

namespace KWFamilyI091

open Set Filter Topology

/-- Clause 2 (the profile's own collar) makes `S` vanish identically there. -/
theorem S_eq_zero_on_collar (y : ℝ → (Fin 3 → ℝ)) {δ t : ℝ}
    (hδ : ∀ r ∈ Ioo (0 : ℝ) δ, ∀ i : Fin 3, y r i = 0) (ht : t ∈ Ioo (0 : ℝ) δ) :
    S y t = 0 := by
  have h0 := hδ t ht 0
  have h1 := hδ t ht 1
  have h2 := hδ t ht 2
  simp [S, h0, h1, h2]

/-- `Ioo r 1` is a left neighbourhood of `1` whenever `r < 1`. -/
theorem Ioo_mem_nhdsWithin_Iio_one {r : ℝ} (hr : r < 1) : Ioo r (1 : ℝ) ∈ 𝓝[<] (1 : ℝ) := by
  rw [mem_nhdsWithin]
  refine ⟨Ioi r, isOpen_Ioi, hr, ?_⟩
  intro x hx
  exact ⟨hx.1, hx.2⟩

/-- First weight `w 0 = (1 - h^2)/h` tends to `0` at the left pole. -/
theorem w0_tendsto : Tendsto (fun t : ℝ => (1 - t ^ 2) / t) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  have hc : ContinuousAt (fun t : ℝ => (1 - t ^ 2) / t) 1 :=
    ContinuousAt.div (continuous_const.sub (continuous_pow 2)).continuousAt
      continuous_id.continuousAt (by norm_num)
  have h2 : Tendsto (fun t : ℝ => (1 - t ^ 2) / t) (𝓝 (1 : ℝ))
      (𝓝 ((1 - (1 : ℝ) ^ 2) / 1)) := hc.tendsto
  have he : ((1 - (1 : ℝ) ^ 2) / 1 : ℝ) = 0 := by norm_num
  rw [he] at h2
  exact h2.mono_left nhdsWithin_le_nhds

/-- Second weight `w 1 = 4 (1 - h^2)/h` tends to `0` at the left pole. -/
theorem w1_tendsto : Tendsto (fun t : ℝ => 4 * (1 - t ^ 2) / t) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  have hc : ContinuousAt (fun t : ℝ => 4 * (1 - t ^ 2) / t) 1 :=
    ContinuousAt.div (continuous_const.mul (continuous_const.sub (continuous_pow 2))).continuousAt
      continuous_id.continuousAt (by norm_num)
  have h2 : Tendsto (fun t : ℝ => 4 * (1 - t ^ 2) / t) (𝓝 (1 : ℝ))
      (𝓝 (4 * (1 - (1 : ℝ) ^ 2) / 1)) := hc.tendsto
  have he : (4 * (1 - (1 : ℝ) ^ 2) / 1 : ℝ) = 0 := by norm_num
  rw [he] at h2
  exact h2.mono_left nhdsWithin_le_nhds

/-- Third weight `w 2 = 2 (1 - 2 h^2)/h` tends to `-2`, NOT to `0`.  This is the
    discriminating coefficient fact behind the endpoint control below. -/
theorem w2_tendsto : Tendsto (fun t : ℝ => 2 * (1 - 2 * t ^ 2) / t) (𝓝[<] (1 : ℝ)) (𝓝 (-2)) := by
  have hc : ContinuousAt (fun t : ℝ => 2 * (1 - 2 * t ^ 2) / t) 1 :=
    ContinuousAt.div
      (continuous_const.mul (continuous_const.sub (continuous_const.mul (continuous_pow 2)))).continuousAt
      continuous_id.continuousAt (by norm_num)
  have h2 : Tendsto (fun t : ℝ => 2 * (1 - 2 * t ^ 2) / t) (𝓝 (1 : ℝ))
      (𝓝 (2 * (1 - 2 * (1 : ℝ) ^ 2) / 1)) := hc.tendsto
  have he : (2 * (1 - 2 * (1 : ℝ) ^ 2) / 1 : ℝ) = -2 := by norm_num
  rw [he] at h2
  exact h2.mono_left nhdsWithin_le_nhds

/-- A weight tending to `0` times an eventually bounded square tends to `0`. -/
theorem bdd_term_tendsto (w z : ℝ → ℝ) {c r : ℝ} (hr1 : r < 1)
    (hw : Tendsto w (𝓝[<] (1 : ℝ)) (𝓝 0))
    (hz : ∀ t ∈ Ioo r (1 : ℝ), |z t| ≤ c) :
    Tendsto (fun t => w t * (z t) ^ 2) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun t => |w t| * c ^ 2) ?_ ?_
  · filter_upwards [Ioo_mem_nhdsWithin_Iio_one hr1] with t ht
    have h1 : ‖w t * (z t) ^ 2‖ = |w t| * |z t| ^ 2 := by
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
    rw [h1]
    exact mul_le_mul_of_nonneg_left (by
      exact pow_le_pow_left₀ (abs_nonneg _) (hz t ht) 2) (abs_nonneg _)
  · have := hw.abs.mul_const (c ^ 2)
    simpa using this

/-- Clauses 3 and 4 alone force the boundary form to vanish at the left pole. -/
theorem S_tendsto_zero (y : ℝ → (Fin 3 → ℝ))
    (hb0 : ∃ c r : ℝ, 0 < r ∧ r < 1 ∧ ∀ t ∈ Ioo r (1 : ℝ), |y t 0| ≤ c)
    (hb1 : ∃ c r : ℝ, 0 < r ∧ r < 1 ∧ ∀ t ∈ Ioo r (1 : ℝ), |y t 1| ≤ c)
    (hd2 : Tendsto (fun t => y t 2) (𝓝[<] (1 : ℝ)) (𝓝 0)) :
    Tendsto (fun t => S y t) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  obtain ⟨c0, r0, _, hr0, hy0⟩ := hb0
  obtain ⟨c1, r1, _, hr1, hy1⟩ := hb1
  have hA : Tendsto (fun t => ((1 - t ^ 2) / t) * (y t 0) ^ 2) (𝓝[<] (1 : ℝ)) (𝓝 0) :=
    bdd_term_tendsto _ _ hr0 w0_tendsto hy0
  have hB : Tendsto (fun t => (4 * (1 - t ^ 2) / t) * (y t 1) ^ 2) (𝓝[<] (1 : ℝ)) (𝓝 0) :=
    bdd_term_tendsto _ _ hr1 w1_tendsto hy1
  have hsq : Tendsto (fun t => (y t 2) ^ 2) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    simpa using hd2.pow 2
  have hC : Tendsto (fun t => (2 * (1 - 2 * t ^ 2) / t) * (y t 2) ^ 2) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have := w2_tendsto.mul hsq
    simpa using this
  have hsum := (hA.add hB).add hC
  have hz : ((0 : ℝ) + 0 + 0) = 0 := by norm_num
  rw [hz] at hsum
  simpa only [S] using hsum

/-- Clause-4 filter justification: the interior filter of `Ioo 0 1` at `1` is
    finer than the left filter `𝓝[<] 1`, so a `𝓝[<] 1` limit is also an
    interior limit. -/
theorem nhdsWithin_Ioo_le_Iio : 𝓝[Ioo (0 : ℝ) 1] (1 : ℝ) ≤ 𝓝[<] (1 : ℝ) :=
  nhdsWithin_mono 1 (fun _ hx => hx.2)

/-- The form the parent consumes: `S → 0` along the interior filter. -/
theorem S_tendsto_zero_Ioo (y : ℝ → (Fin 3 → ℝ))
    (hb0 : ∃ c r : ℝ, 0 < r ∧ r < 1 ∧ ∀ t ∈ Ioo r (1 : ℝ), |y t 0| ≤ c)
    (hb1 : ∃ c r : ℝ, 0 < r ∧ r < 1 ∧ ∀ t ∈ Ioo r (1 : ℝ), |y t 1| ≤ c)
    (hd2 : Tendsto (fun t => y t 2) (𝓝[<] (1 : ℝ)) (𝓝 0)) :
    Tendsto (fun t => S y t) (𝓝[Ioo (0 : ℝ) 1] (1 : ℝ)) (𝓝 0) :=
  (S_tendsto_zero y hb0 hb1 hd2).mono_left nhdsWithin_Ioo_le_Iio

/-- CONTROL (frozen plan, "false endpoint assertion with `y2 ≡ 1`"):  dropping
    clause 4 breaks the boundary cancellation — the limit is `-2`, not `0`. -/
theorem S_pole_control_y2_const (y : ℝ → (Fin 3 → ℝ))
    (h0 : ∀ t, y t 0 = 0) (h1 : ∀ t, y t 1 = 0) (h2 : ∀ t, y t 2 = 1) :
    Tendsto (fun t => S y t) (𝓝[<] (1 : ℝ)) (𝓝 (-2)) := by
  have hfun : (fun t => S y t) = fun t : ℝ => 2 * (1 - 2 * t ^ 2) / t := by
    funext t
    simp [S, h0 t, h1 t, h2 t]
  rw [hfun]
  exact w2_tendsto

end KWFamilyI091

#print axioms KWFamilyI091.S_tendsto_zero_Ioo
#print axioms KWFamilyI091.S_pole_control_y2_const
