/-
zero-raw-integrability-030 / Consumer030: the actual instantiation.
On the original domain (q : Pair084, PairCore084 q, 0 < r, Mode084 0 q r), all fourteen literal Q027
blocks for u = uMer086 q r and all fourteen for v = vMer086 q r are separately IntegrableOn (Ioo 0 1);
their left-associated sums are literally Q012 h u / Q012 h v = Ru010 q r h / Rv010 q r h (rfl through
Qf009 = B012), each separately integrable.  Suppliers: actual_collar015 (collar), actual_smooth015
(interior continuity), actual_zero_profile_bounds015 (coordinate squares), singular_selector_integrable028
(coordinate squares over p on Zset020), full_decomposition027 clause (Q) (block evaluation).
No sign, no existence, no derivative, no J1.
-/
import Blocks030

set_option autoImplicit false
set_option maxHeartbeats 2000000

noncomputable section
namespace KWRawInt030
open Set Filter Topology MeasureTheory
open KWInteger084 KWData086 KWBounds015 KWThree015 KWPhysK2096 KWPassageF028 KWRawResidues020
open KWBasis016 KWZeroRaw012 KWFullQJoin027 KWPoleRates020 KWCompact010 KWCurrent009

/-- `Ru010` IS `Q012` of `u` (Qf009 and B012 are the same literal double sum). -/
theorem Ru010_eq030 (q : Pair084) (r h : ℝ) : Ru010 q r h = Q012 h (uMer086 q r h) := rfl
theorem Rv010_eq030 (q : Pair084) (r h : ℝ) : Rv010 q r h = Q012 h (vMer086 q r h) := rfl

/-- The actual real-coordinate profile package on the accepted collar. -/
theorem prof_u030 (q : Pair084) (hq : PairCore084 q) (r : ℝ) (hr : 0 < r) (hm : Mode084 0 q r) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ Prof δ (uMer086 q r) ∧ Prof δ (vMer086 q r) := by
  obtain ⟨δ, hδ0, hδ1, hcol⟩ := actual_collar015 q hq r hr
  obtain ⟨δ', hpole, C, M, -, -, -, -, -, hall⟩ := actual_zero_profile_bounds015 q hq r hr hm
  refine ⟨δ, hδ0, hδ1, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro j; exact (actual_smooth015 q hq r (Sum.inl j)).continuousOn
  · intro j h hh; exact (hcol (Sum.inl j) h hh).1
  · intro j; obtain ⟨-, -, -, -, h5, -⟩ := hall (Sum.inl j); exact h5
  · intro j hj; exact (singular_selector_integrable028 q hq r hr hm j hj).1
  · intro j; exact (actual_smooth015 q hq r (Sum.inr j)).continuousOn
  · intro j h hh; exact (hcol (Sum.inr j) h hh).1
  · intro j; obtain ⟨-, -, -, -, h5, -⟩ := hall (Sum.inr j); exact h5
  · intro j hj; exact (singular_selector_integrable028 q hq r hr hm j hj).2

/-- **Z0-PASS-RAW-INT-Lean (u side).** All fourteen literal raw blocks of `u` are separately
integrable on `(0,1)`, and their sum `Ru010 q r` is integrable. -/
theorem raw_blocks_u030 (q : Pair084) (hq : PairCore084 q) (r : ℝ) (hr : 0 < r) (hm : Mode084 0 q r) :
    IntegrableOn (fun h => blkA h (uMer086 q r h)) (Ioo (0:ℝ) 1) volume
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
    ∧ IntegrableOn (Ru010 q r) (Ioo (0:ℝ) 1) volume := by
  obtain ⟨δ, hδ0, hδ1, hu, -⟩ := prof_u030 q hq r hr hm
  refine ⟨blkA_int030 hδ0 hδ1 hu, blkB_int030 hδ0 hδ1 hu, blkT_int030 hδ0 hδ1 hu,
    blkTp_int030 hδ0 hδ1 hu, blkU1_int030 hδ0 hδ1 hu, blkU2_int030 hδ0 hδ1 hu,
    blkS0_int030 hδ0 hδ1 hu, blkS21_int030 hδ0 hδ1 hu, blkAp_int030 hδ0 hδ1 hu,
    blkAm_int030 hδ0 hδ1 hu, blkBp_int030 hδ0 hδ1 hu, blkBm_int030 hδ0 hδ1 hu,
    blkGa_int030 hδ0 hδ1 hu, blkDe_int030 hδ0 hδ1 hu, ?_⟩
  refine (all_blocks_int030 hδ0 hδ1 hu).congr_fun ?_ measurableSet_Ioo
  intro h hh
  exact (blocks_eval030 h hh.1 hh.2 (uMer086 q r h)).symm

/-- **Z0-PASS-RAW-INT-Lean (v side).** -/
theorem raw_blocks_v030 (q : Pair084) (hq : PairCore084 q) (r : ℝ) (hr : 0 < r) (hm : Mode084 0 q r) :
    IntegrableOn (fun h => blkA h (vMer086 q r h)) (Ioo (0:ℝ) 1) volume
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
    ∧ IntegrableOn (Rv010 q r) (Ioo (0:ℝ) 1) volume := by
  obtain ⟨δ, hδ0, hδ1, -, hv⟩ := prof_u030 q hq r hr hm
  refine ⟨blkA_int030 hδ0 hδ1 hv, blkB_int030 hδ0 hδ1 hv, blkT_int030 hδ0 hδ1 hv,
    blkTp_int030 hδ0 hδ1 hv, blkU1_int030 hδ0 hδ1 hv, blkU2_int030 hδ0 hδ1 hv,
    blkS0_int030 hδ0 hδ1 hv, blkS21_int030 hδ0 hδ1 hv, blkAp_int030 hδ0 hδ1 hv,
    blkAm_int030 hδ0 hδ1 hv, blkBp_int030 hδ0 hδ1 hv, blkBm_int030 hδ0 hδ1 hv,
    blkGa_int030 hδ0 hδ1 hv, blkDe_int030 hδ0 hδ1 hv, ?_⟩
  refine (all_blocks_int030 hδ0 hδ1 hv).congr_fun ?_ measurableSet_Ioo
  intro h hh
  exact (blocks_eval030 h hh.1 hh.2 (vMer086 q r h)).symm

/-- **Primary event.** Both sides together, plus the literal `Ru010 = Q012 ∘ u` / `Rv010 = Q012 ∘ v`
identifications and the exact block evaluation on `0 < h < 1`. -/
theorem raw_int030 (q : Pair084) (hq : PairCore084 q) (r : ℝ) (hr : 0 < r) (hm : Mode084 0 q r) :
    (∀ h : ℝ, 0 < h → h < 1 → ∀ z : Fin 24 → ℝ,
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
    ∧ IntegrableOn (Rv010 q r) (Ioo (0:ℝ) 1) volume) :=
  ⟨fun h h0 h1 z => blocks_eval030 h h0 h1 z, fun h => ⟨rfl, rfl⟩,
   raw_blocks_u030 q hq r hr hm, raw_blocks_v030 q hq r hr hm⟩

/-- Non-vacuity of the block DEFINITIONS (mutation controls cannot see vacuity): the row-9 block is
not identically zero, and the singular row-9 block differs from the regular Ga block. -/
theorem blocks_nonvacuous030 :
    blkAp (1/2) (fun _ => 1) ≠ 0 ∧ blkAp (1/2) (fun _ => 1) ≠ blkGa (1/2) (fun _ => 1) := by
  unfold blkAp blkGa sel_ap sel_ga; norm_num

#print axioms raw_int030
#print axioms blocks_nonvacuous030

end KWRawInt030
