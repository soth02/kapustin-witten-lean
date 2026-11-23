/-
Packet 101, lane A -- integrability of the actual `R` quadratic sum on `Ioo 0 1`.

The work is done by the ABSTRACT lemma `rSum_generic101`, whose statement never
mentions `uMer086` / `vMer086`; the actual theorem instantiates it from the
accepted 093 admission.  Beyond that admission only two facts about the matrix
`KWPhysK2096.R096` are used: continuity on the interior and a `p096`-weighted
entry bound on a pole interval.  No decay, positivity or `ClassT` premise.
-/
import IntegralData101

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWPotentialIntegral101

open Finset
open KWInteger084
open KWData086

/-- Abstract three-region estimate for the `R` quadratic sum. -/
theorem rSum_generic101 (U V : ℝ → Fin 24 → ℝ) (δ C ρ MR : ℝ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hC : 0 ≤ C)
    (hU : ∀ i : Fin 24, ContinuousOn (fun h : ℝ => U h i) (Set.Ioo (0:ℝ) 1))
    (hV : ∀ i : Fin 24, ContinuousOn (fun h : ℝ => V h i) (Set.Ioo (0:ℝ) 1))
    (hR : ∀ i j : Fin 24,
      ContinuousOn (fun h : ℝ => KWPhysK2096.R096 h i j) (Set.Ioo (0:ℝ) 1))
    (hUz : ∀ h ∈ Set.Ioo (0:ℝ) δ, ∀ i : Fin 24, U h i = 0)
    (hVz : ∀ h ∈ Set.Ioo (0:ℝ) δ, ∀ i : Fin 24, V h i = 0)
    (hUb : ∀ h ∈ Set.Ioo ρ 1, ∀ i : Fin 24, |U h i| ≤ C * KWHigh093.s093 h)
    (hVb : ∀ h ∈ Set.Ioo ρ 1, ∀ i : Fin 24, |V h i| ≤ C * KWHigh093.s093 h)
    (hMR : ∀ (i j : Fin 24), ∀ h ∈ Set.Ioo ρ 1,
      KWPhysK2096.p096 h * |KWPhysK2096.R096 h i j| ≤ MR) :
    MeasureTheory.IntegrableOn
      (fun h : ℝ => ∑ i : Fin 24, ∑ j : Fin 24,
        (U h i * KWPhysK2096.R096 h i j * U h j
          + V h i * KWPhysK2096.R096 h i j * V h j)) (Set.Ioo (0:ℝ) 1) := by
  refine KWIntegrability004.integrableOn_Ioo01_of_collar_bound004 _ δ ρ
    (576 * (2 * (C ^ 2 * MR))) hδ0 hδ1 hρ0 hρ1 ?_ ?_ ?_
  · refine continuousOn_finset_sum _ (fun i _ => continuousOn_finset_sum _ (fun j _ => ?_))
    exact ContinuousOn.add (((hU i).mul (hR i j)).mul (hU j))
      (((hV i).mul (hR i j)).mul (hV j))
  · intro h hh
    refine Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun j _ => ?_))
    rw [hUz h hh i, hVz h hh i]
    ring
  · intro h hx
    have hh0 : 0 < h := lt_trans hρ0 hx.1
    have hnn : (0:ℝ) ≤ 1 - h ^ 2 := by nlinarith [hx.2]
    have hsq : KWHigh093.s093 h * KWHigh093.s093 h = 1 - h ^ 2 := by
      show Real.sqrt (1 - h ^ 2) * Real.sqrt (1 - h ^ 2) = 1 - h ^ 2
      exact Real.mul_self_sqrt hnn
    have hsnn : (0:ℝ) ≤ KWHigh093.s093 h := by
      show (0:ℝ) ≤ Real.sqrt (1 - h ^ 2); exact Real.sqrt_nonneg _
    have key : ∀ (a b : ℝ) (i j : Fin 24), |a| ≤ C * KWHigh093.s093 h →
        |b| ≤ C * KWHigh093.s093 h →
        |a * KWPhysK2096.R096 h i j * b| ≤ C ^ 2 * MR := by
      intro a b i j ha hb
      have hpR : (1 - h ^ 2) * |KWPhysK2096.R096 h i j| ≤ MR := hMR i j h hx
      have hCs : (0:ℝ) ≤ C * KWHigh093.s093 h := mul_nonneg hC hsnn
      rw [abs_mul, abs_mul]
      calc |a| * |KWPhysK2096.R096 h i j| * |b|
          ≤ (C * KWHigh093.s093 h) * |KWPhysK2096.R096 h i j| * (C * KWHigh093.s093 h) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right ha (abs_nonneg _)) hb (abs_nonneg _) ?_
            exact mul_nonneg hCs (abs_nonneg _)
        _ = C ^ 2 * ((1 - h ^ 2) * |KWPhysK2096.R096 h i j|) := by rw [← hsq]; ring
        _ ≤ C ^ 2 * MR := mul_le_mul_of_nonneg_left hpR (by positivity)
    have hentry : ∀ i j : Fin 24,
        |U h i * KWPhysK2096.R096 h i j * U h j
          + V h i * KWPhysK2096.R096 h i j * V h j| ≤ 2 * (C ^ 2 * MR) := by
      intro i j
      refine le_trans (abs_add _ _) ?_
      have h1 := key (U h i) (U h j) i j (hUb h hx i) (hUb h hx j)
      have h2 := key (V h i) (V h j) i j (hVb h hx i) (hVb h hx j)
      linarith
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine le_trans (Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)) ?_
    refine le_trans (Finset.sum_le_sum (fun i _ =>
      Finset.sum_le_sum (fun j _ => hentry i j))) ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring_nf
    exact le_refl _

/-- **Lane A reduction.**  The actual `R` sum is integrable on `Ioo 0 1` as soon
as `R096` is continuous on the interior and its `p096`-weighted entries are
bounded on every pole interval `Ioo ρ 1`. -/
theorem rSum_integrable101_of (n : ℤ) (q : Pair084) (hq : PairCore084 q) (r : ℝ) (hr : 0 < r)
    (hn : 2 ≤ n) (hm : Mode084 n q r)
    (hcontR : ∀ i j : Fin 24,
      ContinuousOn (fun h : ℝ => KWPhysK2096.R096 h i j) (Set.Ioo (0:ℝ) 1))
    (hRb : ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∃ MR : ℝ, ∀ (i j : Fin 24), ∀ h ∈ Set.Ioo ρ 1,
      KWPhysK2096.p096 h * |KWPhysK2096.R096 h i j| ≤ MR) :
    MeasureTheory.IntegrableOn (rSum101 q r) I101 := by
  obtain ⟨-, hcd, hcol, hbnd, -, -, -⟩ :=
    KWHighJoin093.high_mode_actual_admission093 n q hq r hr hn hm
  obtain ⟨δ, hδ0, hδ1, hcol⟩ := hcol
  obtain ⟨C, ρ, hC, hρ0, hρ1, hbnd⟩ := hbnd
  obtain ⟨MR, hMR⟩ := hRb ρ hρ0 hρ1
  exact rSum_generic101 (fun h i => uMer086 q r h i) (fun h i => vMer086 q r h i)
    δ C ρ MR hδ0 hδ1 hρ0 hρ1 hC
    (fun i => (hcd i).1.continuousOn) (fun i => (hcd i).2.continuousOn) hcontR
    (fun h hh i => (hcol h hh i).1) (fun h hh i => (hcol h hh i).2)
    (fun h hh i => (hbnd h hh i).1) (fun h hh i => (hbnd h hh i).2.1) hMR

end KWPotentialIntegral101
