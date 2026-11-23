/-
Packet 097 lane C -- column-basis restrictions of the FROZEN sparse table `Ktab097`.

Nothing here mentions the actual `Kphys2_096`: this module certifies only that the
frozen emitted table, restricted to the accepted 062 column basis, reproduces the
accepted 094/095 block tables and vanishes across accepted blocks.  The physical
equality `Kphys2_096 = Ktab097` is the parent's separate obligation.

No `sorry`, no new axiom, no stored flags: every statement is an index statement.
-/
import SparseData097
import CoordinatesAssembly096
import PhysicalK2Final096
import HardK2Final094
import RemainingFinal095

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWRestr097

open Finset KWMatrix062 KWCoords096 KWSparse097 KWPhysK2096

/-! ### Column contraction: each frozen column has one or two nonzero entries. -/

theorem sum_single (r : Fin 48) (f : Fin 48 → ℝ) :
    ∑ i : Fin 48, (if i = r then (1 : ℝ) else 0) * f i = f r := by
  simp

theorem sum_pair (r t : Fin 48) (sg : ℝ) (hrt : r ≠ t) (f : Fin 48 → ℝ) :
    ∑ i : Fin 48, (if i = r then (1 : ℝ) else (if i = t then sg else 0)) * f i
      = f r + sg * f t := by
  have hpt : ∀ i : Fin 48,
      (if i = r then (1 : ℝ) else (if i = t then sg else 0)) * f i
        = (if i = r then f i else 0) + (if i = t then sg * f i else 0) := by
    intro i
    by_cases h1 : i = r
    · subst h1; simp [hrt]
    · by_cases h2 : i = t <;> simp [h1, h2, Ne.symm hrt]
  rw [Finset.sum_congr rfl (fun i _ => hpt i), Finset.sum_add_distrib]
  simp

/-- `Kc096` with the two contractions arranged for the column lemmas. -/
theorem Kc_eval (K : Fin 48 → Fin 48 → ℝ) (a b : Fin 48) :
    Kc096 K a b = ∑ i : Fin 48, column062 a i * (∑ j : Fin 48, column062 b j * (K i j)) := by
  simp only [Kc096, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ =>
    Finset.sum_congr rfl (fun j _ => by ring))

/-- single column x single column. -/
theorem Kc_ss (K : Fin 48 → Fin 48 → ℝ) (a b ra rb : Fin 48)
    (ha : column062 a = fun i => if i = ra then (1 : ℝ) else 0)
    (hb : column062 b = fun i => if i = rb then (1 : ℝ) else 0) :
    Kc096 K a b = K ra rb := by
  rw [Kc_eval, ha]
  have inner : ∀ i : Fin 48, (∑ j : Fin 48, column062 b j * (K i j)) = K i rb := by
    intro i; rw [hb]; exact sum_single rb (fun j => K i j)
  simp only [inner]
  exact sum_single ra (fun i => K i rb)

/-- single column x pair column. -/
theorem Kc_sp (K : Fin 48 → Fin 48 → ℝ) (a b ra rb tb : Fin 48) (sb : ℝ)
    (hbt : rb ≠ tb)
    (ha : column062 a = fun i => if i = ra then (1 : ℝ) else 0)
    (hb : column062 b = fun i => if i = rb then (1 : ℝ) else (if i = tb then sb else 0)) :
    Kc096 K a b = K ra rb + sb * K ra tb := by
  rw [Kc_eval, ha]
  have inner : ∀ i : Fin 48, (∑ j : Fin 48, column062 b j * (K i j)) = K i rb + sb * K i tb := by
    intro i; rw [hb]; exact sum_pair rb tb sb hbt (fun j => K i j)
  simp only [inner]
  exact sum_single ra (fun i => K i rb + sb * K i tb)

/-- pair column x single column. -/
theorem Kc_ps (K : Fin 48 → Fin 48 → ℝ) (a b ra ta : Fin 48) (sa : ℝ) (rb : Fin 48)
    (hat : ra ≠ ta)
    (ha : column062 a = fun i => if i = ra then (1 : ℝ) else (if i = ta then sa else 0))
    (hb : column062 b = fun i => if i = rb then (1 : ℝ) else 0) :
    Kc096 K a b = K ra rb + sa * K ta rb := by
  rw [Kc_eval, ha]
  have inner : ∀ i : Fin 48, (∑ j : Fin 48, column062 b j * (K i j)) = K i rb := by
    intro i; rw [hb]; exact sum_single rb (fun j => K i j)
  simp only [inner]
  exact sum_pair ra ta sa hat (fun i => K i rb)

/-- pair column x pair column. -/
theorem Kc_pp (K : Fin 48 → Fin 48 → ℝ) (a b ra ta rb tb : Fin 48) (sa sb : ℝ)
    (hat : ra ≠ ta) (hbt : rb ≠ tb)
    (ha : column062 a = fun i => if i = ra then (1 : ℝ) else (if i = ta then sa else 0))
    (hb : column062 b = fun i => if i = rb then (1 : ℝ) else (if i = tb then sb else 0)) :
    Kc096 K a b = (K ra rb + sb * K ra tb) + sa * (K ta rb + sb * K ta tb) := by
  rw [Kc_eval, ha]
  have inner : ∀ i : Fin 48, (∑ j : Fin 48, column062 b j * (K i j)) = K i rb + sb * K i tb := by
    intro i; rw [hb]; exact sum_pair rb tb sb hbt (fun j => K i j)
  simp only [inner]
  exact sum_pair ra ta sa hat (fun i => K i rb + sb * K i tb)

/-! ### The first nonzero hard-block restriction (discriminating test). -/


theorem col_hard00 : column062 (hardSlot096 0 0) = fun i => if i = (3 : Fin 48) then (1 : ℝ) else 0 :=
  column062_2

theorem hard_0_0_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Kc096 (Ktab097 h) (hardSlot096 0 0) (hardSlot096 0 0)
      = KWHardK2094.K2block094 0 h 0 0 := by
  rw [Kc_ss (Ktab097 h) _ _ (3 : Fin 48) (3 : Fin 48) col_hard00 col_hard00]
  have hs : sq096 h = Real.sqrt (1 - h ^ 2) := rfl
  have hhne : h ≠ 0 := ne_of_gt h0
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hsq : sq096 h ^ 2 = 1 - h ^ 2 := by
    rw [hs]; exact Real.sq_sqrt (le_of_lt hpos)
  have hsne : sq096 h ≠ 0 := by
    rw [hs]; exact ne_of_gt (Real.sqrt_pos.mpr hpos)
  show Ktab097N 3 3 h (sq096 h) = KWHardK2094.K2E094 0 h (Real.sqrt (1 - h ^ 2)) 0 0
  rw [← hs]
  show -h ^ 2 / (2 : ℝ) - sq096 h ^ 2 / (2 : ℝ) + (5 : ℝ) / (2 : ℝ)
      + (4 : ℝ) / sq096 h ^ 2 + (2 : ℝ) * sq096 h ^ 2 / h ^ 2
    = ((2 : ℝ) + (2 : ℝ) * h ^ 2) / (h ^ 2 * sq096 h ^ 2)
  rw [hsq]
  field_simp
  ring

end KWRestr097
