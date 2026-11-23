/-
Branch zero-passage-lean-018 — module 1.

Minute-12 discriminator for Z0-PASS-Lean: the FAITHFUL actual `B`/`B'` pole
entries at the literal index pair `(3,9)` on the original open height interval,
reduced modulo the curve `h^2 + s^2 = 1` with `s = sq096 h > 0`, plus the
collar vanishing of the actual zero-mode current and the `h -> 0+` endpoint
limit `J0`.

Nothing here assumes a pole-zero, integrability, decomposition or sign premise.
-/
import ZeroCompact014
import BoundsConsumer015

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

namespace KWPassage018

open Set Filter Topology MeasureTheory
open KWPhysK2096 KWSparse097 KWInteger084 KWData086 KWCurrent009

/-! ### 0. The curve `h^2 + s^2 = 1` on the original interior. -/

theorem s_pos018 {h : ℝ} (h0 : 0 < h) (h1 : h < 1) : 0 < sq096 h := by
  have : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  simpa [sq096] using Real.sqrt_pos.2 this

theorem s_sq018 {h : ℝ} (h0 : 0 < h) (h1 : h < 1) : (sq096 h) ^ 2 = 1 - h ^ 2 := by
  have : (0:ℝ) ≤ 1 - h ^ 2 := by nlinarith
  simpa [sq096] using Real.sq_sqrt this

/-! ### 1. The `B'` seam: `Bp009` is the literal sparse-table derivative. -/

theorem Bp_eq_dBtab018 {h : ℝ} (h0 : 0 < h) (h1 : h < 1) (i j : Fin 24) :
    Bp009 h i j = dBtab097 h i j := by
  have hEq : (fun t : ℝ => B096 t i j) =ᶠ[nhds h] (fun t : ℝ => Btab097 t i j) :=
    Filter.eventuallyEq_of_mem (Ioo_mem_nhds h0 h1)
      (fun t ht => KWDiagAll098.B096_eq_Btab097 ht.1 ht.2 i j)
  have hd : HasDerivAt (fun t : ℝ => B096 t i j) (dBtab097 h i j) h :=
    (KWLaneB1098.hasDerivAt_Btab098 h0 h1 i j).congr_of_eventuallyEq hEq
  exact hd.deriv

/-! ### 2. THE MINUTE-12 DISCRIMINATOR — faithful `(3,9)` pole entries. -/

/-- `B(3,9) = -s/2` on the original interior, from the literal 097 table
`h^2/s + s/2 - 1/s` reduced modulo `s^2 = 1 - h^2` with `s > 0`. -/
theorem B_3_9_018 {h : ℝ} (h0 : 0 < h) (h1 : h < 1) :
    B096 h 3 9 = -(sq096 h) / 2 := by
  have hs := s_pos018 h0 h1
  have hsq := s_sq018 h0 h1
  rw [KWDiagAll098.B096_eq_Btab097 h0 h1 3 9]
  show Btab097N 3 9 h (sq096 h) = _
  show h ^ 2 / sq096 h + sq096 h / 2 - 1 / sq096 h = _
  field_simp
  nlinarith [hsq, hs]

/-- `B'(3,9) = h/(2 s)` on the original interior, from the literal 097 table
`h^3/s^3 + 3h/(2s) - h/s^3` reduced modulo `s^2 = 1 - h^2` with `s > 0`. -/
theorem Bp_3_9_018 {h : ℝ} (h0 : 0 < h) (h1 : h < 1) :
    Bp009 h 3 9 = h / (2 * sq096 h) := by
  have hs := s_pos018 h0 h1
  have hsq := s_sq018 h0 h1
  have hs0 : sq096 h ≠ 0 := ne_of_gt hs
  have hp0 : (1 : ℝ) - h ^ 2 ≠ 0 := by nlinarith
  have hcube : sq096 h ^ 3 = (1 - h ^ 2) * sq096 h := by
    rw [pow_succ, hsq]
  rw [Bp_eq_dBtab018 h0 h1 3 9]
  show dBtab097N 3 9 h (sq096 h) = _
  show h ^ 3 / sq096 h ^ 3 + 3 * h / (2 * sq096 h) - h / sq096 h ^ 3 = _
  rw [hcube]
  field_simp
  ring

/-! ### 3. Collar vanishing of the ACTUAL zero-mode current. -/

theorem Qf_zero_left018 (M : Fin 24 → Fin 24 → ℝ) (y : Fin 24 → ℝ)
    {x : Fin 24 → ℝ} (hx : ∀ i, x i = 0) : Qf009 x M y = 0 := by
  unfold Qf009
  simp [hx]

/-- On the accepted 015 collar the actual current `current009 0 q r` VANISHES
identically: both meridian profiles are zero there, and at `n = 0` the literal
`X`-term carries the factor `2 * (0 : ℤ)`. -/
theorem current_zero_on_collar018 (q : Pair084) (r : ℝ) {h : ℝ}
    (hu : ∀ j : Fin 24, uMer086 q r h j = 0)
    (hv : ∀ j : Fin 24, vMer086 q r h j = 0) :
    current009 0 q r h = 0 := by
  unfold current009
  rw [Qf_zero_left018 _ _ hu, Qf_zero_left018 _ _ hv, Qf_zero_left018 _ _ hv]
  ring

/-! ### 4. `J0` — the `h -> 0+` endpoint limit of the actual current. -/

/-- **Z0-PASS clause J0 (independent proof).**  The actual zero-mode current
tends to `0` along `nhdsWithin 0 (Ioi 0)`.  Proved from the accepted 015 collar
alone; no pole, rate or integrability input is used. -/
theorem actual_current_tendsto_zero018
    (q : Pair084) (hq : PairCore084 q) (r : ℝ) (hr : 0 < r)
    (hm : Mode084 0 q r) :
    Tendsto (fun h : ℝ => current009 0 q r h) (nhdsWithin 0 (Ioi (0:ℝ))) (nhds 0) := by
  obtain ⟨δ, hpole, C, M, hδ0, _, _, _, _, hallu⟩ :=
    KWBounds015.real_bounds015 q hq r hr hm
  obtain ⟨δ', hpole', C', M', hδ0', _, _, _, _, hallv⟩ :=
    KWBounds015.imag_bounds015 q hq r hr hm
  set ε : ℝ := min δ δ' with hε
  have hε0 : 0 < ε := lt_min hδ0 hδ0'
  have hmem : Ioo (0:ℝ) ε ∈ nhdsWithin (0:ℝ) (Ioi 0) :=
    Ioo_mem_nhdsWithin_Ioi ⟨le_rfl, hε0⟩
  refine Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [hmem] with h hh
  have hu : ∀ j : Fin 24, uMer086 q r h j = 0 := by
    intro j
    have := (hallu j).2.1 h ⟨hh.1, lt_of_lt_of_le hh.2 (min_le_left _ _)⟩
    exact this.1
  have hv : ∀ j : Fin 24, vMer086 q r h j = 0 := by
    intro j
    have := (hallv j).2.1 h ⟨hh.1, lt_of_lt_of_le hh.2 (min_le_right _ _)⟩
    exact this.1
  exact (current_zero_on_collar018 q r hu hv).symm

#print axioms B_3_9_018
#print axioms Bp_3_9_018
#print axioms actual_current_tendsto_zero018

end KWPassage018
