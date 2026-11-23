/-
SumGlue033 — job zero-energy-residual-033 (target Z0-E-Join-Lean).
R2: the THREE integral block-sum identities hSumD / hSumRu / hSumRv of the accepted parent-shaped conditional
`KWZeroEnergyJoin032.zero_energy_of_FI_SUM032`:
  ∫ D010  = derSum032 u + derSum032 v   from the accepted pointwise D010_blocks029 (= FullPassage031:198) and the
             28 blocks_all029 integrabilities, by setIntegral_congr + integral_add + integral_finset_sum over
             `Finset.univ : Finset (Fin 14)`, then the literal 14-term expansion `sum14_expand`;
  ∫ Ru010 = rawSum032 u  (and v)        from Ru010 = Q012 h u (Ru010_eq030, rfl), the accepted 14-block evaluation
             blocks_eval030 and the 14 raw_int030 integrabilities, by setIntegral_congr + 13 integral_add's (`int14`).
`rawSum032`/`derSum032` are the accepted 032 definitions, term-by-term and order-identical to those decompositions.
Mechanical glue over accepted declarations; no new mathematics, no premise.
-/
import ZeroEnergyJoin032
import FullPassage031

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace KWZeroEnergyResidual033
open Set MeasureTheory
open KWInteger084 KWData086 KWDerInt029 KWRawInt030 KWCompact010 KWEnergy085 KWZeroEnergyJoin032

/-- Literal fourteen-term expansion of a `Fin 14` sum (accepted 029 `decide`-filter idiom). -/
theorem sum14_expand (f : Fin 14 → ℝ) :
    ∑ b : Fin 14, f b
      = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 := by
  first
    | (have hS : (Finset.univ : Finset (Fin 14)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13} := by
         decide
       rw [hS]
       simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
         Fin.reduceEq, or_self, or_false, false_or, not_false_eq_true]
       ring)
    | (simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
       ring)
    | (simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, ← add_assoc]
       rfl)

/-- Fourteen-term integral additivity on `Ioo 0 1` (ascribed partial sums, accepted 032 idiom). -/
theorem int14 (f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 : ℝ → ℝ)
    (h0 : IntegrableOn f0 (Ioo (0:ℝ) 1) volume)
    (h1 : IntegrableOn f1 (Ioo (0:ℝ) 1) volume)
    (h2 : IntegrableOn f2 (Ioo (0:ℝ) 1) volume)
    (h3 : IntegrableOn f3 (Ioo (0:ℝ) 1) volume)
    (h4 : IntegrableOn f4 (Ioo (0:ℝ) 1) volume)
    (h5 : IntegrableOn f5 (Ioo (0:ℝ) 1) volume)
    (h6 : IntegrableOn f6 (Ioo (0:ℝ) 1) volume)
    (h7 : IntegrableOn f7 (Ioo (0:ℝ) 1) volume)
    (h8 : IntegrableOn f8 (Ioo (0:ℝ) 1) volume)
    (h9 : IntegrableOn f9 (Ioo (0:ℝ) 1) volume)
    (h10 : IntegrableOn f10 (Ioo (0:ℝ) 1) volume)
    (h11 : IntegrableOn f11 (Ioo (0:ℝ) 1) volume)
    (h12 : IntegrableOn f12 (Ioo (0:ℝ) 1) volume)
    (h13 : IntegrableOn f13 (Ioo (0:ℝ) 1) volume)
    :
    (∫ h in Ioo (0:ℝ) 1, (f0 h + f1 h + f2 h + f3 h + f4 h + f5 h + f6 h + f7 h + f8 h + f9 h + f10 h + f11 h + f12 h + f13 h))
      = (∫ h in Ioo (0:ℝ) 1, f0 h) + (∫ h in Ioo (0:ℝ) 1, f1 h) + (∫ h in Ioo (0:ℝ) 1, f2 h) + (∫ h in Ioo (0:ℝ) 1, f3 h) + (∫ h in Ioo (0:ℝ) 1, f4 h) + (∫ h in Ioo (0:ℝ) 1, f5 h) + (∫ h in Ioo (0:ℝ) 1, f6 h) + (∫ h in Ioo (0:ℝ) 1, f7 h) + (∫ h in Ioo (0:ℝ) 1, f8 h) + (∫ h in Ioo (0:ℝ) 1, f9 h) + (∫ h in Ioo (0:ℝ) 1, f10 h) + (∫ h in Ioo (0:ℝ) 1, f11 h) + (∫ h in Ioo (0:ℝ) 1, f12 h) + (∫ h in Ioo (0:ℝ) 1, f13 h) := by
  have I1 : IntegrableOn (fun h => f0 h + f1 h) (Ioo (0:ℝ) 1) volume := h0.add h1
  have I2 : IntegrableOn (fun h => f0 h + f1 h + f2 h) (Ioo (0:ℝ) 1) volume := I1.add h2
  have I3 : IntegrableOn (fun h => f0 h + f1 h + f2 h + f3 h) (Ioo (0:ℝ) 1) volume := I2.add h3
  have I4 : IntegrableOn (fun h => f0 h + f1 h + f2 h + f3 h + f4 h) (Ioo (0:ℝ) 1) volume := I3.add h4
  have I5 : IntegrableOn (fun h => f0 h + f1 h + f2 h + f3 h + f4 h + f5 h) (Ioo (0:ℝ) 1) volume := I4.add h5
  have I6 : IntegrableOn (fun h => f0 h + f1 h + f2 h + f3 h + f4 h + f5 h + f6 h) (Ioo (0:ℝ) 1) volume := I5.add h6
  have I7 : IntegrableOn (fun h => f0 h + f1 h + f2 h + f3 h + f4 h + f5 h + f6 h + f7 h) (Ioo (0:ℝ) 1) volume := I6.add h7
  have I8 : IntegrableOn (fun h => f0 h + f1 h + f2 h + f3 h + f4 h + f5 h + f6 h + f7 h + f8 h) (Ioo (0:ℝ) 1) volume := I7.add h8
  have I9 : IntegrableOn (fun h => f0 h + f1 h + f2 h + f3 h + f4 h + f5 h + f6 h + f7 h + f8 h + f9 h) (Ioo (0:ℝ) 1) volume := I8.add h9
  have I10 : IntegrableOn (fun h => f0 h + f1 h + f2 h + f3 h + f4 h + f5 h + f6 h + f7 h + f8 h + f9 h + f10 h) (Ioo (0:ℝ) 1) volume := I9.add h10
  have I11 : IntegrableOn (fun h => f0 h + f1 h + f2 h + f3 h + f4 h + f5 h + f6 h + f7 h + f8 h + f9 h + f10 h + f11 h) (Ioo (0:ℝ) 1) volume := I10.add h11
  have I12 : IntegrableOn (fun h => f0 h + f1 h + f2 h + f3 h + f4 h + f5 h + f6 h + f7 h + f8 h + f9 h + f10 h + f11 h + f12 h) (Ioo (0:ℝ) 1) volume := I11.add h12
  simp only [integral_add I12 h13, integral_add I11 h12, integral_add I10 h11, integral_add I9 h10, integral_add I8 h9, integral_add I7 h8, integral_add I6 h7, integral_add I5 h6, integral_add I4 h5, integral_add I3 h4, integral_add I2 h3, integral_add I1 h2, integral_add h0 h1]

/-- **hSumD.**  `∫ D010 = derSum032 u + derSum032 v`. -/
theorem sumD033 (q : Pair084) (hq : PairCore084 q) (r : ℝ) (hr : 0 < r) (hm : Mode084 0 q r) :
    (∫ h in Ioo (0:ℝ) 1, D010 q r h) = derSum032 (uMer086 q r) + derSum032 (vMer086 q r) := by
  have hall := blocks_all029 q hq r hr hm
  have hIu : ∀ b : Fin 14, IntegrableOn (blk029 b (uMer086 q r)) (Ioo (0:ℝ) 1) volume :=
    fun b => (hall b).1.2.2
  have hIv : ∀ b : Fin 14, IntegrableOn (blk029 b (vMer086 q r)) (Ioo (0:ℝ) 1) volume :=
    fun b => (hall b).2.2.2
  have hSu : IntegrableOn (fun h => ∑ b : Fin 14, blk029 b (uMer086 q r) h) (Ioo (0:ℝ) 1) volume :=
    integrable_finset_sum (Finset.univ : Finset (Fin 14)) (fun b _ => hIu b)
  have hSv : IntegrableOn (fun h => ∑ b : Fin 14, blk029 b (vMer086 q r) h) (Ioo (0:ℝ) 1) volume :=
    integrable_finset_sum (Finset.univ : Finset (Fin 14)) (fun b _ => hIv b)
  have hc : (∫ h in Ioo (0:ℝ) 1, D010 q r h)
      = ∫ h in Ioo (0:ℝ) 1, ((∑ b : Fin 14, blk029 b (uMer086 q r) h)
          + ∑ b : Fin 14, blk029 b (vMer086 q r) h) := by
    first
      | exact setIntegral_congr_fun measurableSet_Ioo (fun h hh => D010_blocks029 q hq r hh.1 hh.2)
      | exact setIntegral_congr measurableSet_Ioo (fun h hh => D010_blocks029 q hq r hh.1 hh.2)
  have hadd : (∫ h in Ioo (0:ℝ) 1, ((∑ b : Fin 14, blk029 b (uMer086 q r) h)
          + ∑ b : Fin 14, blk029 b (vMer086 q r) h))
      = (∫ h in Ioo (0:ℝ) 1, ∑ b : Fin 14, blk029 b (uMer086 q r) h)
        + ∫ h in Ioo (0:ℝ) 1, ∑ b : Fin 14, blk029 b (vMer086 q r) h :=
    integral_add hSu hSv
  have hfu : (∫ h in Ioo (0:ℝ) 1, ∑ b : Fin 14, blk029 b (uMer086 q r) h)
      = ∑ b : Fin 14, ∫ h in Ioo (0:ℝ) 1, blk029 b (uMer086 q r) h :=
    integral_finset_sum (Finset.univ : Finset (Fin 14)) (fun b _ => hIu b)
  have hfv : (∫ h in Ioo (0:ℝ) 1, ∑ b : Fin 14, blk029 b (vMer086 q r) h)
      = ∑ b : Fin 14, ∫ h in Ioo (0:ℝ) 1, blk029 b (vMer086 q r) h :=
    integral_finset_sum (Finset.univ : Finset (Fin 14)) (fun b _ => hIv b)
  rw [hc, hadd, hfu, hfv, sum14_expand, sum14_expand]
  unfold derSum032
  first | rfl | ring

/-- **hSumRu.**  `∫ Ru010 = rawSum032 u`. -/
theorem sumRu033 (q : Pair084) (hq : PairCore084 q) (r : ℝ) (hr : 0 < r) (hm : Mode084 0 q r) :
    (∫ h in Ioo (0:ℝ) 1, Ru010 q r h) = rawSum032 (uMer086 q r) := by
  obtain ⟨-, -, hw, -⟩ := raw_int030 q hq r hr hm
  obtain ⟨hA, hB, hT, hTp, hU1, hU2, hS0, hS21, hAp, hAm, hBp, hBm, hGa, hDe, -⟩ := hw
  have hc : (∫ h in Ioo (0:ℝ) 1, Ru010 q r h)
      = ∫ h in Ioo (0:ℝ) 1, (blkA h (uMer086 q r h) + blkB h (uMer086 q r h) + blkT h (uMer086 q r h) + blkTp h (uMer086 q r h) + blkU1 h (uMer086 q r h) + blkU2 h (uMer086 q r h) + blkS0 h (uMer086 q r h) + blkS21 h (uMer086 q r h) + blkAp h (uMer086 q r h) + blkAm h (uMer086 q r h) + blkBp h (uMer086 q r h) + blkBm h (uMer086 q r h) + blkGa h (uMer086 q r h) + blkDe h (uMer086 q r h)) := by
    first
      | exact setIntegral_congr_fun measurableSet_Ioo
          (fun h hh => (Ru010_eq030 q r h).trans (blocks_eval030 h hh.1 hh.2 _))
      | exact setIntegral_congr measurableSet_Ioo
          (fun h hh => (Ru010_eq030 q r h).trans (blocks_eval030 h hh.1 hh.2 _))
  rw [hc]
  unfold rawSum032
  exact int14 _ _ _ _ _ _ _ _ _ _ _ _ _ _ hA hB hT hTp hU1 hU2 hS0 hS21 hAp hAm hBp hBm hGa hDe

/-- **hSumRv.**  `∫ Rv010 = rawSum032 v`. -/
theorem sumRv033 (q : Pair084) (hq : PairCore084 q) (r : ℝ) (hr : 0 < r) (hm : Mode084 0 q r) :
    (∫ h in Ioo (0:ℝ) 1, Rv010 q r h) = rawSum032 (vMer086 q r) := by
  obtain ⟨-, -, -, hw⟩ := raw_int030 q hq r hr hm
  obtain ⟨hA, hB, hT, hTp, hU1, hU2, hS0, hS21, hAp, hAm, hBp, hBm, hGa, hDe, -⟩ := hw
  have hc : (∫ h in Ioo (0:ℝ) 1, Rv010 q r h)
      = ∫ h in Ioo (0:ℝ) 1, (blkA h (vMer086 q r h) + blkB h (vMer086 q r h) + blkT h (vMer086 q r h) + blkTp h (vMer086 q r h) + blkU1 h (vMer086 q r h) + blkU2 h (vMer086 q r h) + blkS0 h (vMer086 q r h) + blkS21 h (vMer086 q r h) + blkAp h (vMer086 q r h) + blkAm h (vMer086 q r h) + blkBp h (vMer086 q r h) + blkBm h (vMer086 q r h) + blkGa h (vMer086 q r h) + blkDe h (vMer086 q r h)) := by
    first
      | exact setIntegral_congr_fun measurableSet_Ioo
          (fun h hh => (Rv010_eq030 q r h).trans (blocks_eval030 h hh.1 hh.2 _))
      | exact setIntegral_congr measurableSet_Ioo
          (fun h hh => (Rv010_eq030 q r h).trans (blocks_eval030 h hh.1 hh.2 _))
  rw [hc]
  unfold rawSum032
  exact int14 _ _ _ _ _ _ _ _ _ _ _ _ _ _ hA hB hT hTp hU1 hU2 hS0 hS21 hAp hAm hBp hBm hGa hDe

end KWZeroEnergyResidual033
