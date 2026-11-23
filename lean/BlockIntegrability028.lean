/-
zero-passage-full-028 / BlockIntegrability028: the singular-selector integrability mechanism.
For each j ∈ Z the weighted squares u_j²/p and v_j²/p are integrable on (0,1): zero on the accepted
015 collar, continuous inside, and bounded by L² near the pole because |u_j| ≤ L·√(1−h²) (accepted Z020).
This is the scalar "selector²/p ≤ L²" step of the frozen plan; it is a CHILD (the six literal Q027
singular blocks M22, N11=N'11=e, P11, f, g are NOT assembled here).  No sign, no existence.
-/
import ActualPoleRates020
import ThreeIntegrals015
import PhysicalData096

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section
namespace KWPassageF028
open Set Filter Topology MeasureTheory
open KWInteger084 KWData086 KWBounds015 KWPassage019 KWPoleRates020 KWThree015 KWPhysK2096

/-- A pole window on which `√(1−h²) ≤ η`, starting no earlier than `a`. -/
theorem pole_window028 {a η : ℝ} (ha1 : a < 1) (hη : 0 < η) :
    ∃ hpole : ℝ, a ≤ hpole ∧ hpole < 1 ∧ ∀ h ∈ Ico hpole 1, Real.sqrt (1 - h ^ 2) ≤ η := by
  have hev : ∀ᶠ h in nhdsWithin (1:ℝ) (Iio 1), Real.sqrt (1 - h ^ 2) < η :=
    sqrt_tendsto_zero019.eventually (gt_mem_nhds hη)
  obtain ⟨c, hc1, hsub⟩ : ∃ c < (1:ℝ), Ioo c 1 ⊆ {h : ℝ | Real.sqrt (1 - h ^ 2) < η} := by
    first
    | exact mem_nhdsLT_iff_exists_Ioo_subset.1 hev
    | exact mem_nhdsWithin_Iio_iff_exists_Ioo_subset.1 hev
  refine ⟨max a ((c + 1) / 2), le_max_left _ _, max_lt ha1 (by linarith), ?_⟩
  intro h hh
  have h1 : (c + 1) / 2 ≤ h := le_trans (le_max_right _ _) hh.1
  exact le_of_lt (hsub ⟨by linarith, hh.2⟩)

/-- Generic: a profile that vanishes on the collar, is smooth inside, and decays at rate
`L·√(1−h²)` on a pole window has `F²/p` integrable on `(0,1)`. -/
theorem selector_sq_div_p_integrable028 (q : Pair084) (hq : PairCore084 q) (r : ℝ) (hr : 0 < r)
    (k : Sum (Fin 24) (Fin 24)) (η L : ℝ) (hη : 0 < η)
    (hk : ∀ h : ℝ, 0 < h → h < 1 → Real.sqrt (1 - h ^ 2) ≤ η →
      |profile015 q r k h| ≤ L * Real.sqrt (1 - h ^ 2)) :
    IntegrableOn (fun h : ℝ => (profile015 q r k h) ^ 2 / p096 h) (Ioo (0:ℝ) 1) volume := by
  obtain ⟨δ, hδ0, hδ1, hcol⟩ := actual_collar015 q hq r hr
  obtain ⟨hpole, hah, hp1, hwin⟩ := pole_window028 hδ1 hη
  refine piece_integrable015 (b := L ^ 2) hδ0 hah hp1 ?_ ?_ ?_
  · intro x hx; rw [(hcol k x hx).1]; simp
  · have hF : ContinuousOn (profile015 q r k) (Ioo (0:ℝ) 1) :=
      (actual_smooth015 q hq r k).continuousOn
    have hp : ContinuousOn (fun h : ℝ => p096 h) (Ioo (0:ℝ) 1) := by
      unfold p096; exact (continuous_const.sub (continuous_pow 2)).continuousOn
    refine (hF.pow 2).div hp ?_
    intro x hx; unfold p096; nlinarith [hx.1, hx.2]
  · intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le (lt_of_lt_of_le hδ0 hah) hx.1
    have hx1 : x < 1 := hx.2
    have hpos : 0 < 1 - x ^ 2 := by nlinarith
    have hb := hk x hx0 hx1 (hwin x hx)
    have h2 : |profile015 q r k x| ^ 2 ≤ (L * Real.sqrt (1 - x ^ 2)) ^ 2 :=
      pow_le_pow_left (abs_nonneg _) hb 2
    rw [sq_abs, mul_pow, Real.sq_sqrt hpos.le] at h2
    have hG : (profile015 q r k x) ^ 2 / p096 x ≤ L ^ 2 := by
      unfold p096; exact (div_le_iff₀ hpos).2 h2
    have hG0 : 0 ≤ (profile015 q r k x) ^ 2 / p096 x := by
      unfold p096; exact div_nonneg (sq_nonneg _) hpos.le
    rw [abs_of_nonneg hG0]; exact hG

/-- **Singular-selector integrability on `Z`.**  For every `j ∈ Zset020`, both `u_j²/p` and `v_j²/p`
are integrable on `(0,1)` (original coordinates), from the accepted Z020 rate. -/
theorem singular_selector_integrable028 (q : Pair084) (hq : PairCore084 q) (r : ℝ) (hr : 0 < r)
    (hm : Mode084 0 q r) (j : Fin 24) (hj : j ∈ Zset020) :
    IntegrableOn (fun h : ℝ => (uMer086 q r h j) ^ 2 / p096 h) (Ioo (0:ℝ) 1) volume ∧
    IntegrableOn (fun h : ℝ => (vMer086 q r h j) ^ 2 / p096 h) (Ioo (0:ℝ) 1) volume := by
  obtain ⟨η, L, hη, _, hrate⟩ := actual_pole_rates020 q hq r hr hm
  exact ⟨selector_sq_div_p_integrable028 q hq r hr (Sum.inl j) η L hη
            (fun h h0 h1 hs => (hrate j hj h h0 h1 hs).1),
         selector_sq_div_p_integrable028 q hq r hr (Sum.inr j) η L hη
            (fun h h0 h1 hs => (hrate j hj h h0 h1 hs).2)⟩

#print axioms singular_selector_integrable028

end KWPassageF028
