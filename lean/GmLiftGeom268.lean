import Seam272
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Data.Real.Sqrt
open scoped BigOperators
open KWTargetPerturbation
set_option autoImplicit false
namespace GmLiftGeom268
theorem height_shift268 (p : Point) (i : Fin 3) (c : ℝ) :
    (p + (Pi.single i.castSucc c : Point)) 3 = p 3 := by
  have hi : (3 : Fin 4) ≠ i.castSucc := by fin_cases i <;> decide
  simp [Pi.single_apply, hi]
theorem slab_shift268 (p : Point) (i : Fin 3) (c : ℝ) :
    p + (Pi.single i.castSucc c : Point) ∈ KWMW272.Slab ↔ p ∈ KWMW272.Slab := by
  change (0 < (p + (Pi.single i.castSucc c : Point)) 3 ∧ (p + (Pi.single i.castSucc c : Point)) 3 < 4) ↔ _
  rw [height_shift268]
  rfl
theorem disp_shift268 (p q : Point) (i : Fin 3) :
    (fun j : Fin 3 => p j.castSucc - (q + (Pi.single i.castSucc (6 : ℝ) : Point)) j.castSucc) =
        (fun j : Fin 3 => p j.castSucc - q j.castSucc) - (Pi.single i (6 : ℝ) : Fin 3 → ℝ) ∧
      (fun j : Fin 3 => (p + (Pi.single i.castSucc (6 : ℝ) : Point)) j.castSucc - q j.castSucc) =
        (fun j : Fin 3 => p j.castSucc - q j.castSucc) + (Pi.single i (6 : ℝ) : Fin 3 → ℝ) := by
  constructor <;> funext j
  · by_cases h : j = i
    · subst j; simp [Pi.single_apply]; ring
    · have hc : j.castSucc ≠ i.castSucc := fun e => h (Fin.castSucc_inj.mp e)
      simp [Pi.single_apply, h, hc]
  · by_cases h : j = i
    · subst j; simp [Pi.single_apply]; ring
    · have hc : j.castSucc ≠ i.castSucc := fun e => h (Fin.castSucc_inj.mp e)
      simp [Pi.single_apply, h, hc]
theorem rT_shift268 (h6 : (0 : ℝ) < 6) (rT : Point → Point → ℝ)
    (hrT : ∀ p q : Point, rT p q = Real.sqrt ((∑ j : Fin 3,
      |toIocMod h6 (-3) (p j.castSucc - q j.castSucc)| ^ 2) + (p 3 - q 3) ^ 2))
    (p q : Point) (i : Fin 3) :
    rT p (q + (Pi.single i.castSucc (6 : ℝ) : Point)) = rT p q ∧
    rT (p + (Pi.single i.castSucc (6 : ℝ) : Point)) q = rT p q := by
  have hm (x : ℝ) : toIocMod h6 (-3) (x - 6) = toIocMod h6 (-3) x := by
    simpa only [one_zsmul] using toIocMod_sub_zsmul h6 (-3) x (1 : ℤ)
  have ha (x : ℝ) : toIocMod h6 (-3) (x + 6) = toIocMod h6 (-3) x :=
    toIocMod_add_right h6 (-3) x
  constructor
  · rw [hrT, hrT, height_shift268]
    congr 2
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : j = i
    · subst j
      simp only [Pi.add_apply, Pi.single_eq_same]
      rw [show p i.castSucc - (q i.castSucc + 6) = (p i.castSucc - q i.castSucc) - 6 by ring, hm]
    · have hc : j.castSucc ≠ i.castSucc := fun e => h (Fin.castSucc_inj.mp e)
      simp [Pi.single_apply, hc]
  · rw [hrT, hrT, height_shift268]
    congr 2
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : j = i
    · subst j
      simp only [Pi.add_apply, Pi.single_eq_same]
      rw [show p i.castSucc + 6 - q i.castSucc = (p i.castSucc - q i.castSucc) + 6 by ring, ha]
    · have hc : j.castSucc ≠ i.castSucc := fun e => h (Fin.castSucc_inj.mp e)
      simp [Pi.single_apply, hc]
theorem guards268 (h6 : (0 : ℝ) < 6) (rT : Point → Point → ℝ)
    (hrT : ∀ p q : Point, rT p q = Real.sqrt ((∑ j : Fin 3,
      |toIocMod h6 (-3) (p j.castSucc - q j.castSucc)| ^ 2) + (p 3 - q 3) ^ 2))
    (p q : Point) (hp : p ∈ KWMW272.Slab) (hq : q ∈ KWMW272.Slab) (hpq : rT p q ≠ 0) (i : Fin 3) :
    p + (Pi.single i.castSucc (6 : ℝ) : Point) ∈ KWMW272.Slab ∧
      q + (Pi.single i.castSucc (6 : ℝ) : Point) ∈ KWMW272.Slab ∧
      rT p (q + (Pi.single i.castSucc (6 : ℝ) : Point)) ≠ 0 ∧
      rT (p + (Pi.single i.castSucc (6 : ℝ) : Point)) q ≠ 0 := by
  obtain ⟨hqshift, hpshift⟩ := rT_shift268 h6 rT hrT p q i
  exact ⟨(slab_shift268 p i 6).mpr hp, (slab_shift268 q i 6).mpr hq,
    hqshift.trans_ne hpq, hpshift.trans_ne hpq⟩
end GmLiftGeom268
