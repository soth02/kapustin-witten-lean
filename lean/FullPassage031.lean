/-
Job zero-passage-f2-join-031 (Z0-PASS-F2-Lean): full unshifted zero-mode passage on the ORIGINAL domain.
Identity: compact FTC (actual_zero_compact_density014) along a_k = 1/(k+3) -> 0+, b_k = 1 - a_k -> 1-,
passed to Ioo 0 1 by compact_integral_limit105 applied separately to the ACTUAL f, D, Ru, Rv;
the oriented bracket J(b_k) - J(a_k) is discharged by J1 (pole_current_limit028) and J0
(actual_current_tendsto_zero018).  Parent actual_zero_passage031 = every clause family of written017.
Suppliers (accepted, read-only): 019 chart origin/trace limits, 020 pole zeros/rates, 018 J0, 028 J1,
014 derivative/compact identity, 029 derivative integrabilities + weighted Gram blocks, 030 raw blocks.
-/
import FIntegrable031
import PoleCurrent028
import TraceRate018
import Blocks029
import ActualPoleRates020

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section
namespace KWPassageF2031
open Set Filter Topology MeasureTheory
open KWInteger084 KWData086 KWCurrent009 KWCompact010 KWPhysK2096 KWProfileData090 KWBounds015
open KWActual070 KWSelectorTransport026
open KWZeroCompact014 KWDerInt029 KWRawInt030 KWLimitA105 KWPassageF028 KWPassage018 KWPassage019
open KWPoleRates020 KWZeroRaw012 KWFullQJoin027

/-- Interior exhaustion: a_k = 1/(k+3). -/
def aSeq031 (k : ℕ) : ℝ := 1 / ((k + 3 : ℕ) : ℝ)
/-- b_k = 1 - a_k. -/
def bSeq031 (k : ℕ) : ℝ := 1 - aSeq031 k

theorem aSeq_pos031 (k : ℕ) : 0 < aSeq031 k := by
  unfold aSeq031; positivity

theorem aSeq_le031 (k : ℕ) : aSeq031 k ≤ 1 / 3 := by
  unfold aSeq031
  have hk : (3:ℝ) ≤ ((k + 3 : ℕ) : ℝ) := by
    push_cast; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ (k:ℝ))]
  exact one_div_le_one_div_of_le (by norm_num) hk

theorem aSeq_lt_bSeq031 (k : ℕ) : aSeq031 k < bSeq031 k := by
  unfold bSeq031; linarith [aSeq_le031 k]

theorem bSeq_lt_one031 (k : ℕ) : bSeq031 k < 1 := by
  unfold bSeq031; linarith [aSeq_pos031 k]

theorem aSeq_tendsto031 : Tendsto aSeq031 atTop (nhds (0:ℝ)) := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).comp (tendsto_add_atTop_nat 3)
  exact h

theorem bSeq_tendsto031 : Tendsto bSeq031 atTop (nhds (1:ℝ)) := by
  have h := (tendsto_const_nhds (x := (1:ℝ))).sub aSeq_tendsto031
  simpa [bSeq031] using h

/-- J(b_k) -> 0 along the interior exhaustion (J1, accepted 028). -/
theorem J_at_b_tendsto031 (q : Pair084) (hq : PairCore084 q) (r : ℝ) (hr : 0 < r)
    (hm : Mode084 0 q r) :
    Tendsto (fun k : ℕ => current009 0 q r (bSeq031 k)) atTop (nhds 0) :=
  (pole_current_limit028 q hq r hr hm).comp
    (tendsto_nhdsWithin_iff.2
      ⟨bSeq_tendsto031, Eventually.of_forall (fun k => Set.mem_Iio.2 (bSeq_lt_one031 k))⟩)

/-- J(a_k) -> 0 along the interior exhaustion (J0, accepted 018). -/
theorem J_at_a_tendsto031 (q : Pair084) (hq : PairCore084 q) (r : ℝ) (hr : 0 < r)
    (hm : Mode084 0 q r) :
    Tendsto (fun k : ℕ => current009 0 q r (aSeq031 k)) atTop (nhds 0) :=
  (actual_current_tendsto_zero018 q hq r hr hm).comp
    (tendsto_nhdsWithin_iff.2
      ⟨aSeq_tendsto031, Eventually.of_forall (fun k => Set.mem_Ioi.2 (aSeq_pos031 k))⟩)

/-- The literal UNSHIFTED full-interval identity on Ioo 0 1. -/
theorem passage_identity031 (q : Pair084) (hq : PairCore084 q) (r : ℝ) (hr : 0 < r)
    (hm : Mode084 0 q r) :
    (∫ h in Ioo (0:ℝ) 1, profileDensity090 0 q r h)
      = (∫ h in Ioo (0:ℝ) 1, D010 q r h) + (∫ h in Ioo (0:ℝ) 1, Ru010 q r h)
        + (∫ h in Ioo (0:ℝ) 1, Rv010 q r h) := by
  obtain ⟨hD, hJ⟩ := der_int_children029 q hq r hr hm
  obtain ⟨_, _, hu, hv⟩ := raw_int030 q hq r hr hm
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hRu⟩ := hu
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hRv⟩ := hv
  have hf := f_compact_limit031 q hq r hr hm aSeq_pos031 aSeq_lt_bSeq031 bSeq_lt_one031
    aSeq_tendsto031 bSeq_tendsto031
  have hDl := compact_integral_limit105 hD aSeq_pos031 aSeq_lt_bSeq031 bSeq_lt_one031
    aSeq_tendsto031 bSeq_tendsto031
  have hRul := compact_integral_limit105 hRu aSeq_pos031 aSeq_lt_bSeq031 bSeq_lt_one031
    aSeq_tendsto031 bSeq_tendsto031
  have hRvl := compact_integral_limit105 hRv aSeq_pos031 aSeq_lt_bSeq031 bSeq_lt_one031
    aSeq_tendsto031 bSeq_tendsto031
  have hJb := J_at_b_tendsto031 q hq r hr hm
  have hJa := J_at_a_tendsto031 q hq r hr hm
  -- oriented compact FTC identity on every window (accepted 014): ... + J b - J a
  have hk : ∀ k : ℕ,
      (∫ h in aSeq031 k..bSeq031 k, profileDensity090 0 q r h)
        = (∫ h in aSeq031 k..bSeq031 k, D010 q r h) + (∫ h in aSeq031 k..bSeq031 k, Ru010 q r h)
          + (∫ h in aSeq031 k..bSeq031 k, Rv010 q r h)
          + current009 0 q r (bSeq031 k) - current009 0 q r (aSeq031 k) :=
    fun k => (actual_zero_compact_density014 q r (aSeq031 k) (bSeq031 k) hq hr hm
      (aSeq_pos031 k) (aSeq_lt_bSeq031 k) (bSeq_lt_one031 k)).2.2.2.2.2.2
  have hlim2 : Tendsto (fun k : ℕ => ∫ h in aSeq031 k..bSeq031 k, profileDensity090 0 q r h) atTop
      (nhds ((∫ h in Ioo (0:ℝ) 1, D010 q r h) + (∫ h in Ioo (0:ℝ) 1, Ru010 q r h)
        + (∫ h in Ioo (0:ℝ) 1, Rv010 q r h) + 0 - 0)) :=
    Tendsto.congr (fun k => (hk k).symm) ((((hDl.add hRul).add hRvl).add hJb).sub hJa)
  have huniq := tendsto_nhds_unique hf hlim2
  rw [add_zero, sub_zero] at huniq
  exact huniq

/-- **Parent (Z0-PASS-Lean, unchanged written017 conjunction).**  Clause families in order:
N (chart origin = pole trace value), T (actual trace convergence at the pole), PZ (pole value and
chart origin vanish on Z), RATE (first-order sqrt(1-h^2) rate on Z), J0, J1, the five separate
full-interval integrabilities f, D, Ru, Rv, deriv J, the literal derivative formula A and the
decomposition f = D + Ru + Rv + J', the verbatim raw_int030 conjunction (Q012 fourteen-block
evaluation, Ru/Rv = Q012 on the meridians, all 28 raw block integrabilities + Ru/Rv), the verbatim
blocks_all029 conjunction (28 weighted derivative Gram blocks: measurable, 0 <= blk <= D, integrable),
D = sum of the weighted blocks, weights = wt026, and the unshifted identity F. -/
theorem actual_zero_passage031 (q : Pair084) (hq : PairCore084 q) (r : ℝ) (hr : 0 < r)
    (hm : Mode084 0 q r) :
    -- N
    (∀ j : Fin 24,
        chart015 q r (Sum.inl j) 0 = (X070 q.1 q.2 r northPole019 j).re ∧
        chart015 q r (Sum.inr j) 0 = (X070 q.1 q.2 r northPole019 j).im)
    -- T
    ∧ (∀ k : Sum (Fin 24) (Fin 24),
        Tendsto (fun h : ℝ => profile015 q r k h) (nhdsWithin 1 (Iio 1))
          (nhds (chart015 q r k 0)))
    -- PZ
    ∧ (∀ j ∈ Zset020,
        (X070 q.1 q.2 r northPole019 j).re = 0 ∧ (X070 q.1 q.2 r northPole019 j).im = 0 ∧
        chart015 q r (Sum.inl j) 0 = 0 ∧ chart015 q r (Sum.inr j) 0 = 0)
    -- RATE
    ∧ (∃ η L : ℝ, 0 < η ∧ 0 ≤ L ∧
        ∀ j ∈ Zset020, ∀ h : ℝ, 0 < h → h < 1 → Real.sqrt (1 - h ^ 2) ≤ η →
          |profile015 q r (Sum.inl j) h| ≤ L * Real.sqrt (1 - h ^ 2) ∧
          |profile015 q r (Sum.inr j) h| ≤ L * Real.sqrt (1 - h ^ 2))
    -- J0, J1
    ∧ Tendsto (fun h : ℝ => current009 0 q r h) (nhdsWithin 0 (Ioi (0:ℝ))) (nhds 0)
    ∧ Tendsto (fun h : ℝ => current009 0 q r h) (nhdsWithin 1 (Iio (1:ℝ))) (nhds 0)
    -- five separate integrabilities: f, D, Ru, Rv, deriv J
    ∧ IntegrableOn (fun h : ℝ => profileDensity090 0 q r h) (Ioo (0:ℝ) 1) volume
    ∧ IntegrableOn (fun h : ℝ => D010 q r h) (Ioo (0:ℝ) 1) volume
    ∧ IntegrableOn (Ru010 q r) (Ioo (0:ℝ) 1) volume
    ∧ IntegrableOn (Rv010 q r) (Ioo (0:ℝ) 1) volume
    ∧ IntegrableOn (fun h : ℝ => deriv (fun t : ℝ => current009 0 q r t) h) (Ioo (0:ℝ) 1) volume
    -- A: literal derivative formula, and f = D + Ru + Rv + J'
    ∧ (∀ h : ℝ, 0 < h → h < 1 →
        deriv (fun t : ℝ => current009 0 q r t) h
          = 2 * Qf009 (du086 q r h) (B096 h) (uMer086 q r h)
            + 2 * Qf009 (dv086 q r h) (B096 h) (vMer086 q r h)
            + Qf009 (uMer086 q r h) (Bp009 h) (uMer086 q r h)
            + Qf009 (vMer086 q r h) (Bp009 h) (vMer086 q r h))
    ∧ (∀ h : ℝ, 0 < h → h < 1 →
        profileDensity090 0 q r h
          = D010 q r h + Ru010 q r h + Rv010 q r h
            + deriv (fun t : ℝ => current009 0 q r t) h)
    -- BLK raw: verbatim raw_int030 conjunction (28 raw block integrabilities + Ru, Rv)
    ∧ ((∀ h : ℝ, 0 < h → h < 1 → ∀ z : Fin 24 → ℝ,
      Q012 h z = blkA h z + blkB h z + blkT h z + blkTp h z + blkU1 h z + blkU2 h z + blkS0 h z
        + blkS21 h z + blkAp h z + blkAm h z + blkBp h z + blkBm h z + blkGa h z + blkDe h z)
    ∧ (∀ h : ℝ, Ru010 q r h = Q012 h (uMer086 q r h) ∧ Rv010 q r h = Q012 h (vMer086 q r h))
    ∧ (IntegrableOn (fun h => blkA h (uMer086 q r h)) (Ioo (0:ℝ) 1) volume
    ∧ IntegrableOn (fun h => blkB h (uMer086 q r h)) (Ioo (0:ℝ) 1) volume
    ∧ IntegrableOn (fun h => blkT h (uMer086 q r h)) (Ioo (0:ℝ) 1) volume
    ∧ IntegrableOn (fun h => blkTp h (uMer086 q r h)) (Ioo (0:ℝ) 1) volume
    ∧ IntegrableOn (fun h => blkU1 h (uMer086 q r h)) (Ioo (0:ℝ) 1) volume
    ∧ IntegrableOn (fun h => blkU2 h (uMer086 q r h)) (Ioo (0:ℝ) 1) volume
    ∧ IntegrableOn (fun h => blkS0 h (uMer086 q r h)) (Ioo (0:ℝ) 1) volume
    ∧ IntegrableOn (fun h => blkS21 h (uMer086 q r h)) (Ioo (0:ℝ) 1) volume
    ∧ IntegrableOn (fun h => blkAp h (uMer086 q r h)) (Ioo (0:ℝ) 1) volume
    ∧ IntegrableOn (fun h => blkAm h (uMer086 q r h)) (Ioo (0:ℝ) 1) volume
    ∧ IntegrableOn (fun h => blkBp h (uMer086 q r h)) (Ioo (0:ℝ) 1) volume
    ∧ IntegrableOn (fun h => blkBm h (uMer086 q r h)) (Ioo (0:ℝ) 1) volume
    ∧ IntegrableOn (fun h => blkGa h (uMer086 q r h)) (Ioo (0:ℝ) 1) volume
    ∧ IntegrableOn (fun h => blkDe h (uMer086 q r h)) (Ioo (0:ℝ) 1) volume
    ∧ IntegrableOn (Ru010 q r) (Ioo (0:ℝ) 1) volume)
    ∧ (IntegrableOn (fun h => blkA h (vMer086 q r h)) (Ioo (0:ℝ) 1) volume
    ∧ IntegrableOn (fun h => blkB h (vMer086 q r h)) (Ioo (0:ℝ) 1) volume
    ∧ IntegrableOn (fun h => blkT h (vMer086 q r h)) (Ioo (0:ℝ) 1) volume
    ∧ IntegrableOn (fun h => blkTp h (vMer086 q r h)) (Ioo (0:ℝ) 1) volume
    ∧ IntegrableOn (fun h => blkU1 h (vMer086 q r h)) (Ioo (0:ℝ) 1) volume
    ∧ IntegrableOn (fun h => blkU2 h (vMer086 q r h)) (Ioo (0:ℝ) 1) volume
    ∧ IntegrableOn (fun h => blkS0 h (vMer086 q r h)) (Ioo (0:ℝ) 1) volume
    ∧ IntegrableOn (fun h => blkS21 h (vMer086 q r h)) (Ioo (0:ℝ) 1) volume
    ∧ IntegrableOn (fun h => blkAp h (vMer086 q r h)) (Ioo (0:ℝ) 1) volume
    ∧ IntegrableOn (fun h => blkAm h (vMer086 q r h)) (Ioo (0:ℝ) 1) volume
    ∧ IntegrableOn (fun h => blkBp h (vMer086 q r h)) (Ioo (0:ℝ) 1) volume
    ∧ IntegrableOn (fun h => blkBm h (vMer086 q r h)) (Ioo (0:ℝ) 1) volume
    ∧ IntegrableOn (fun h => blkGa h (vMer086 q r h)) (Ioo (0:ℝ) 1) volume
    ∧ IntegrableOn (fun h => blkDe h (vMer086 q r h)) (Ioo (0:ℝ) 1) volume
    ∧ IntegrableOn (Rv010 q r) (Ioo (0:ℝ) 1) volume))
    -- BLK derivative: verbatim blocks_all029 conjunction (28 weighted derivative Gram assertions)
    ∧ (∀ b : Fin 14,
      (Measurable (blk029 b (uMer086 q r)) ∧
        (∀ h ∈ Ioo (0:ℝ) 1, 0 ≤ blk029 b (uMer086 q r) h ∧ blk029 b (uMer086 q r) h ≤ D010 q r h) ∧
        IntegrableOn (blk029 b (uMer086 q r)) (Ioo (0:ℝ) 1) volume) ∧
      (Measurable (blk029 b (vMer086 q r)) ∧
        (∀ h ∈ Ioo (0:ℝ) 1, 0 ≤ blk029 b (vMer086 q r) h ∧ blk029 b (vMer086 q r) h ≤ D010 q r h) ∧
        IntegrableOn (blk029 b (vMer086 q r)) (Ioo (0:ℝ) 1) volume))
    ∧ (∀ h : ℝ, 0 < h → h < 1 →
        D010 q r h = (∑ b : Fin 14, blk029 b (uMer086 q r) h) + ∑ b : Fin 14, blk029 b (vMer086 q r) h)
    ∧ (∀ k : Fin 24, w029 k = wt026 k)
    -- F: unshifted identity
    ∧ (∫ h in Ioo (0:ℝ) 1, profileDensity090 0 q r h)
        = (∫ h in Ioo (0:ℝ) 1, D010 q r h) + (∫ h in Ioo (0:ℝ) 1, Ru010 q r h)
          + (∫ h in Ioo (0:ℝ) 1, Rv010 q r h) := by
  obtain ⟨hD, hJ⟩ := der_int_children029 q hq r hr hm
  have hraw := raw_int030 q hq r hr hm
  obtain ⟨_, _, hu, hv⟩ := hraw
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hRu⟩ := hu
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hRv⟩ := hv
  exact ⟨fun j => ⟨chart_origin_re019 q r j, chart_origin_im019 q r j⟩,
    fun k => actual_profile_tendsto_origin019 q hq r k,
    fun j hj => ⟨(pole_zeros020 q hq r hr hm j hj).1, (pole_zeros020 q hq r hr hm j hj).2,
      (chart_origin_zero020 q r hm j hj).1, (chart_origin_zero020 q r hm j hj).2⟩,
    actual_pole_rates020 q hq r hr hm,
    actual_current_tendsto_zero018 q hq r hr hm,
    pole_current_limit028 q hq r hr hm,
    f_integrable031 q hq r hr hm, hD, hRu, hRv, hJ,
    fun h h0 h1 => derivJ_formula029 q hq r h0 h1,
    f_decomp031 q hq r hr hm,
    raw_int030 q hq r hr hm,
    blocks_all029 q hq r hr hm,
    fun h h0 h1 => D010_blocks029 q hq r h0 h1,
    w029_eq_wt026,
    passage_identity031 q hq r hr hm⟩

end KWPassageF2031
