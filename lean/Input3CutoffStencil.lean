import Input3HorizontalLowMass
import Input3LocalizedFourierProduct

open scoped BigOperators
open Set GmOffDiagOverlap159 Input3SeparatedKernel Input3HorizontalKernel Input3HorizontalScale Input3FrequencyCutoff

set_option autoImplicit false
noncomputable section
namespace Input3CutoffStencil

theorem shifted_coord (n : Lattice) (j : Fin 3) (k : ℕ) (l : Fin 3) :
    ((n+k • ej j) l:ℝ) = coord n j k l := by
  rw [GmLatticeGuard244.shift_apply244]
  by_cases hl : l=j <;> simp only [coord,hl,if_true,if_false,Int.cast_add,Int.cast_natCast,Int.cast_zero]

theorem inner {L : ℝ} (hL : 32 ≤ L) (n : Lattice) (j : Fin 3) (k : ℕ) (hk : k≤6)
    (hc : ∀ l, |(n l:ℝ)| ≤ L-6) : cutoff L j (n+k • ej j) = 1 := by
  apply box_one (by linarith)
  intro l
  rw [shifted_coord]
  have h := (axis_motion n j (t:=k) ⟨Nat.cast_nonneg _,by exact_mod_cast hk⟩ l).2
  linarith [hc l]

theorem outer {L : ℝ} (hL : 32 ≤ L) (n : Lattice) (j : Fin 3) (k : ℕ) (hk : k≤6)
    (hc : ∃ l, 4*L < |(n l:ℝ)|) : cutoff L j (n+k • ej j) = 0 := by
  by_contra hn
  obtain ⟨l,hl⟩ := hc
  have hh := box_support (by linarith : 0<L) j (fun l => ((n+k • ej j) l:ℝ)) hn l
  rw [shifted_coord] at hh
  have h := (axis_motion n j (t:=k) ⟨Nat.cast_nonneg _,by exact_mod_cast hk⟩ l).1
  linarith

theorem perpendicular (L : ℝ) (n : Lattice) (j : Fin 3) (k : ℕ) :
    (∀ l, l≠j → |((n+k • ej j) l:ℝ)| ≤ L) ↔ (∀ l, l≠j → |(n l:ℝ)| ≤ L) := by
  constructor <;> intro h l hl <;> simpa only [shifted_coord,coord,if_neg hl,add_zero] using h l hl

theorem sampled (L : ℝ) (n : Lattice) (j : Fin 3) (k : ℕ) (hb : ∀ l, l≠j → |(n l:ℝ)| ≤ L) :
    cutoff L j (n+k • ej j) = scaled L ((n j:ℝ)+(k:ℝ)) := by
  rw [cutoff,box,if_pos ((perpendicular L n j k).mpr hb),shifted_coord]
  simp [coord]

theorem disconnected (L : ℝ) (n : Lattice) (j : Fin 3) (k : ℕ) (hb : ¬∀ l, l≠j → |(n l:ℝ)| ≤ L) :
    cutoff L j (n+k • ej j) = 0 := by
  rw [cutoff,box,if_neg (fun h => hb ((perpendicular L n j k).mp h))]

theorem cutoff_in_scale : ∃ K : ℝ, 1 ≤ K ∧ ∀ {L : ℝ}, 32 ≤ L → ∀ (n : Lattice) (j : Fin 3),
    (∀ k, |(n k:ℝ)| ≤ 4*L) → ∀ t : ℝ,
    ContDiffAt ℝ 6 (fun u => 1-scaled L ((n j:ℝ)+u)) t ∧
      ∀ m : ℕ, m ≤ 6 → |iteratedDeriv m (fun u => 1-scaled L ((n j:ℝ)+u)) t| ≤ K*(scale L n)⁻¹^m := by
  obtain ⟨B,hB,H⟩ := Input3FourierProduct.cutoff_jets
  refine ⟨B*14^6,by nlinarith,?_⟩
  intro L hL n j hn t
  refine ⟨contDiffAt_const.sub (bump.contDiff.contDiffAt.comp t
    (contDiffAt_const.mul (contDiffAt_const.add contDiffAt_id))),?_⟩
  intro m hm
  let D := scale L n
  have hL0 : 0<L := by linarith
  have hD : 0<D := by dsimp [D,scale]; positivity
  have hDl : D ≤ 14*L := transition hL hn
  have hi : L⁻¹ ≤ 14*D⁻¹ := by rw [←one_div,←div_eq_mul_inv]; exact (div_le_div_iff₀ hL0 hD).mpr (by linarith)
  have hh := pow_le_pow_left₀ (inv_nonneg.mpr hL0.le) hi m
  rw [mul_pow] at hh
  have hhh := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤14) hm
  calc
    _ ≤ B*L⁻¹^m := H hL0 _ _ m hm
    _ ≤ B*(14^6*D⁻¹^m) := mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_right hhh (by positivity))) (by linarith)
    _ = _ := by ring

end Input3CutoffStencil
