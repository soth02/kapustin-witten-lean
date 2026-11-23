/-
zero-derivative-integrability-029 / Blocks029 (target Z0-PASS-DER-INT-Lean, required output 2).

The 14 weighted derivative Gram blocks of an arbitrary coordinate curve `z`, with LITERAL weights
  a  (a0,a1,a2)   = (1,2,2)     b  (b0,b1,b2)   = (1,2,2)
  t  (t0,t1,t2)   = (1,1,2)     t' (tp0,tp1,tp2)= (1,1,2)
  u  (u1,u2)      = (2,2)       v  (v1,v2)      = (2,2)
  s0 = 1,  s21 = 1,  ap = am = bp = bm = ga = de = 2,
indexed by `g029 : Fin 24 → Fin 14` (selector → block) and `w029 : Fin 24 → ℝ` (literal weight).
`w029 = wt026` is checked by 24 `rfl` arms, so the literal weights are exactly the accepted 026 ones.

For `z = uMer086 q r` and `z = vMer086 q r` on the original domain, every block is measurable,
nonnegative on `Ioo 0 1`, pointwise `≤ D010 q r h` there, and `IntegrableOn (Ioo 0 1) volume`.
The block ≤ D bound uses clause (D)(2) of accepted `KWFullQJoin027.full_decomposition027`
(the summed weighted derivative Gram identity) with the accepted 009 coordinate differentiability.
-/
import DerInt029

set_option autoImplicit false
set_option maxHeartbeats 2000000

noncomputable section
namespace KWDerInt029
open Set Filter MeasureTheory
open KWInteger084 KWData086 KWCurrent009 KWCompact010 KWPhysK2096
open KWSelectorTransport026 KWBasisBridge025

/-- selector `k` → block index. -/
noncomputable def g029 (k : Fin 24) : Fin 14 :=
  match (k : ℕ) with
  | 0 => 0 | 1 => 0 | 2 => 0
  | 3 => 1 | 4 => 1 | 5 => 1
  | 6 => 2 | 7 => 2 | 8 => 2
  | 9 => 3 | 10 => 3 | 11 => 3
  | 12 => 4 | 14 => 4
  | 13 => 5 | 15 => 5
  | 16 => 6 | 17 => 7 | 18 => 8 | 19 => 9 | 20 => 10 | 21 => 11 | 22 => 12 | 23 => 13
  | _ => 0

/-- the LITERAL block weights (the doubled T-column is `w029 8 = 2`). -/
noncomputable def w029 (k : Fin 24) : ℝ :=
  match (k : ℕ) with
  | 0 => 1 | 1 => 2 | 2 => 2
  | 3 => 1 | 4 => 2 | 5 => 2
  | 6 => 1 | 7 => 1 | 8 => 2
  | 9 => 1 | 10 => 1 | 11 => 2
  | 12 => 2 | 14 => 2
  | 13 => 2 | 15 => 2
  | 16 => 1 | 17 => 1 | 18 => 2 | 19 => 2 | 20 => 2 | 21 => 2 | 22 => 2 | 23 => 2
  | _ => 0

theorem w029_eq_wt026 : ∀ k : Fin 24, w029 k = wt026 k := by
  intro k; fin_cases k <;> rfl

theorem w029_nonneg : ∀ k : Fin 24, 0 ≤ w029 k := by
  intro k; fin_cases k <;> norm_num [w029]

/-- selector derivative of a coordinate curve. -/
noncomputable def dsel029 (z : ℝ → Fin 24 → ℝ) (k : Fin 24) (h : ℝ) : ℝ := deriv (fun t => selOf k (z t)) h

/-- The weighted derivative Gram block `b` of the curve `z`. -/
noncomputable def blk029 (b : Fin 14) (z : ℝ → Fin 24 → ℝ) (h : ℝ) : ℝ :=
  p096 h * ∑ k ∈ Finset.univ.filter (fun k : Fin 24 => g029 k = b), w029 k * (dsel029 z k h) ^ 2

/-- Explicit form of the T block: weights `(1,1,2)` on `(t0,t1,t2) = (selOf 6, selOf 7, selOf 8)`. -/
theorem blkT_explicit029 (z : ℝ → Fin 24 → ℝ) (h : ℝ) :
    blk029 2 z h = p096 h * (1 * (dsel029 z 6 h) ^ 2 + 1 * (dsel029 z 7 h) ^ 2
      + 2 * (dsel029 z 8 h) ^ 2) := by
  have hS : Finset.univ.filter (fun k : Fin 24 => g029 k = 2) = {6, 7, 8} := by decide
  unfold blk029; rw [hS]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Fin.reduceEq, or_self, not_false_eq_true]
  have h6 : w029 6 = 1 := rfl
  have h7 : w029 7 = 1 := rfl
  have h8 : w029 8 = 2 := rfl
  rw [h6, h7, h8]; ring

/-- Explicit form of the A block: weights `(1,2,2)` on `(a0,a1,a2) = (selOf 0, selOf 1, selOf 2)`. -/
theorem blkA_explicit029 (z : ℝ → Fin 24 → ℝ) (h : ℝ) :
    blk029 0 z h = p096 h * (1 * (dsel029 z 0 h) ^ 2 + 2 * (dsel029 z 1 h) ^ 2
      + 2 * (dsel029 z 2 h) ^ 2) := by
  have hS : Finset.univ.filter (fun k : Fin 24 => g029 k = 0) = {0, 1, 2} := by decide
  unfold blk029; rw [hS]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Fin.reduceEq, or_self, not_false_eq_true]
  have h0 : w029 0 = 1 := rfl
  have h1 : w029 1 = 2 := rfl
  have h2 : w029 2 = 2 := rfl
  rw [h0, h1, h2]; ring

/-- The 14 blocks sum to the accepted 026 weighted derivative Gram. -/
theorem blocks_sum029 (z : ℝ → Fin 24 → ℝ) (h : ℝ) :
    ∑ b : Fin 14, blk029 b z h = p096 h * ∑ k : Fin 24, wt026 k * (dsel029 z k h) ^ 2 := by
  unfold blk029
  rw [← Finset.mul_sum]
  congr 1
  simp only [w029_eq_wt026]
  exact Finset.sum_fiberwise Finset.univ g029 (fun k => wt026 k * (dsel029 z k h) ^ 2)

theorem blk_measurable029 (b : Fin 14) (z : ℝ → Fin 24 → ℝ) : Measurable (blk029 b z) := by
  unfold blk029
  have hp : Measurable (fun h : ℝ => p096 h) := by
    unfold p096; exact measurable_const.sub (measurable_id.pow_const 2)
  refine hp.mul (Finset.measurable_sum _ fun k _ => ?_)
  exact ((measurable_deriv _).pow_const 2).const_mul _

theorem blk_nonneg029 (b : Fin 14) (z : ℝ → Fin 24 → ℝ) {h : ℝ} (h0 : 0 < h) (h1 : h < 1) :
    0 ≤ blk029 b z h := by
  unfold blk029
  refine mul_nonneg (by unfold p096; nlinarith) (Finset.sum_nonneg fun k _ => ?_)
  exact mul_nonneg (w029_nonneg k) (sq_nonneg _)

/-- Weighted Gram of an actual coordinate curve equals its Euclidean derivative Gram (clause D(2)). -/
theorem gram_u029 (q : Pair084) (hq : PairCore084 q) (r : ℝ) {h : ℝ} (h0 : 0 < h) (h1 : h < 1) :
    (∑ i : Fin 24, (du086 q r h) i ^ 2)
      = ∑ k : Fin 24, wt026 k * (dsel029 (uMer086 q r) k h) ^ 2 := by
  have H := ((KWFullQJoin027.full_decomposition027 h h0 h1).2.2.2.2.2 (uMer086 q r)
    (fun i => (hasDerivAt_u009 q hq r h0 h1 i).differentiableAt)).2.1
  unfold dsel029; simp only [du_eq029]; exact H

theorem gram_v029 (q : Pair084) (hq : PairCore084 q) (r : ℝ) {h : ℝ} (h0 : 0 < h) (h1 : h < 1) :
    (∑ i : Fin 24, (dv086 q r h) i ^ 2)
      = ∑ k : Fin 24, wt026 k * (dsel029 (vMer086 q r) k h) ^ 2 := by
  have H := ((KWFullQJoin027.full_decomposition027 h h0 h1).2.2.2.2.2 (vMer086 q r)
    (fun i => (hasDerivAt_v009 q hq r h0 h1 i).differentiableAt)).2.1
  unfold dsel029; simp only [dv_eq029]; exact H

/-- `D010 = Σ_b blk_b(u) + Σ_b blk_b(v)` on the interior. -/
theorem D010_blocks029 (q : Pair084) (hq : PairCore084 q) (r : ℝ) {h : ℝ} (h0 : 0 < h) (h1 : h < 1) :
    D010 q r h = (∑ b : Fin 14, blk029 b (uMer086 q r) h) + ∑ b : Fin 14, blk029 b (vMer086 q r) h := by
  rw [blocks_sum029, blocks_sum029, ← gram_u029 q hq r h0 h1, ← gram_v029 q hq r h0 h1]
  unfold D010; ring

theorem blk_le_D029 (q : Pair084) (hq : PairCore084 q) (r : ℝ) (b : Fin 14) {h : ℝ}
    (h0 : 0 < h) (h1 : h < 1) :
    blk029 b (uMer086 q r) h ≤ D010 q r h ∧ blk029 b (vMer086 q r) h ≤ D010 q r h := by
  rw [D010_blocks029 q hq r h0 h1]
  have hu : blk029 b (uMer086 q r) h ≤ ∑ b : Fin 14, blk029 b (uMer086 q r) h :=
    Finset.single_le_sum (fun b _ => blk_nonneg029 b _ h0 h1) (Finset.mem_univ b)
  have hv : blk029 b (vMer086 q r) h ≤ ∑ b : Fin 14, blk029 b (vMer086 q r) h :=
    Finset.single_le_sum (fun b _ => blk_nonneg029 b _ h0 h1) (Finset.mem_univ b)
  have hsu : 0 ≤ ∑ b : Fin 14, blk029 b (uMer086 q r) h :=
    Finset.sum_nonneg fun b _ => blk_nonneg029 b _ h0 h1
  have hsv : 0 ≤ ∑ b : Fin 14, blk029 b (vMer086 q r) h :=
    Finset.sum_nonneg fun b _ => blk_nonneg029 b _ h0 h1
  constructor <;> linarith

theorem blk_integrable_of029 {G : ℝ → ℝ} (q : Pair084) (r : ℝ)
    (hD : IntegrableOn (fun h : ℝ => D010 q r h) (Ioo (0:ℝ) 1) volume)
    (hG : Measurable G) (h0 : ∀ h ∈ Ioo (0:ℝ) 1, 0 ≤ G h) (hle : ∀ h ∈ Ioo (0:ℝ) 1, G h ≤ D010 q r h) :
    IntegrableOn G (Ioo (0:ℝ) 1) volume := by
  refine Integrable.mono' hD hG.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall ?_)
  intro h hh
  rw [Real.norm_eq_abs, abs_of_nonneg (h0 h hh)]
  exact hle h hh

/-- **Required output 2 (all 28 block clauses).** -/
theorem blocks_all029 (q : Pair084) (hq : PairCore084 q) (r : ℝ) (hr : 0 < r) (hm : Mode084 0 q r) :
    ∀ b : Fin 14,
      (Measurable (blk029 b (uMer086 q r)) ∧
        (∀ h ∈ Ioo (0:ℝ) 1, 0 ≤ blk029 b (uMer086 q r) h ∧ blk029 b (uMer086 q r) h ≤ D010 q r h) ∧
        IntegrableOn (blk029 b (uMer086 q r)) (Ioo (0:ℝ) 1) volume) ∧
      (Measurable (blk029 b (vMer086 q r)) ∧
        (∀ h ∈ Ioo (0:ℝ) 1, 0 ≤ blk029 b (vMer086 q r) h ∧ blk029 b (vMer086 q r) h ≤ D010 q r h) ∧
        IntegrableOn (blk029 b (vMer086 q r)) (Ioo (0:ℝ) 1) volume) := by
  intro b
  have hD := D010_integrable029 q hq r hr hm
  refine ⟨⟨blk_measurable029 b _, fun h hh => ⟨blk_nonneg029 b _ hh.1 hh.2, (blk_le_D029 q hq r b hh.1 hh.2).1⟩, ?_⟩,
    ⟨blk_measurable029 b _, fun h hh => ⟨blk_nonneg029 b _ hh.1 hh.2, (blk_le_D029 q hq r b hh.1 hh.2).2⟩, ?_⟩⟩
  · exact blk_integrable_of029 q r hD (blk_measurable029 b _) (fun h hh => blk_nonneg029 b _ hh.1 hh.2)
      (fun h hh => (blk_le_D029 q hq r b hh.1 hh.2).1)
  · exact blk_integrable_of029 q r hD (blk_measurable029 b _) (fun h hh => blk_nonneg029 b _ hh.1 hh.2)
      (fun h hh => (blk_le_D029 q hq r b hh.1 hh.2).2)

end KWDerInt029
