import Input3AxialFrequencyCutoff
import Input3ComparableLattice

open scoped BigOperators
open Input3SeparatedKernel Input3LatticeShells Input3ComparableLattice GmActualSegment224 GmOffDiagSym159
set_option autoImplicit false
noncomputable section
namespace Input3HorizontalScale

noncomputable def coord (n : Lattice) (j : Fin 3) (t : ℝ) (k : Fin 3) : ℝ :=
  (n k:ℝ) + if k=j then t else 0

noncomputable def scale (L : ℝ) (n : Lattice) : ℝ := L+(shell n:ℝ)+1

theorem freq_eq (n : Lattice) (j : Fin 3) (t : ℝ) (k : Fin 3) :
    freq n j t k = (Real.pi/3)*coord n j t k := by
  by_cases h : k=j
  · simp [freq,shift,xi,coord,h]; ring
  · simp [freq,shift,xi,coord,h]

theorem coord_le_radius (n : Lattice) (j : Fin 3) (t : ℝ) (k : Fin 3) :
    |coord n j t k| ≤ radius (freq n j t) := by
  have hπ : 1 ≤ Real.pi/3 := by linarith [Real.pi_gt_three]
  have hk : |freq n j t k| ≤ radius (freq n j t) :=
    Real.abs_le_sqrt (Finset.single_le_sum (fun l _ => sq_nonneg (freq n j t l)) (Finset.mem_univ k))
  rw [freq_eq,abs_mul,abs_of_nonneg (by linarith : 0 ≤ Real.pi/3)] at hk
  exact (le_mul_of_one_le_left (abs_nonneg _) hπ).trans hk

theorem axis_motion (n : Lattice) (j : Fin 3) {t : ℝ} (ht : t ∈ Set.Icc 0 6) (k : Fin 3) :
    |(n k:ℝ)| ≤ |coord n j t k|+6 ∧ |coord n j t k| ≤ |(n k:ℝ)|+6 := by
  unfold coord
  by_cases h : k=j
  · rw [if_pos h]
    have hb := abs_add_le (n k:ℝ) t
    have hc := abs_sub ((n k:ℝ)+t) t
    rw [add_sub_cancel_right,abs_of_nonneg ht.1] at hc
    rw [abs_of_nonneg ht.1] at hb
    constructor <;> linarith [ht.2]
  · simp only [if_neg h,add_zero]; constructor <;> linarith

theorem radius_upper (L : ℝ) (hL : 32 ≤ L) (n : Lattice) (j : Fin 3) {t : ℝ}
    (ht : t ∈ Set.Icc 0 6) : radius (freq n j t) ≤ 8*scale L n := by
  have hπ : Real.pi/3 ≤ 2 := by linarith [Real.pi_lt_four]
  have hn (k : Fin 3) : |(n k:ℝ)| ≤ (shell n:ℝ) := by
    rw [shell_real]; exact Finset.single_le_sum (fun l _ => abs_nonneg (n l:ℝ)) (Finset.mem_univ k)
  have hD : 0 ≤ scale L n := by dsimp [scale]; positivity
  have h (k : Fin 3) : |freq n j t k| ≤ 2*scale L n := by
    rw [freq_eq,abs_mul,abs_of_nonneg (by positivity : 0 ≤ Real.pi/3)]
    have hh := (axis_motion n j ht k).2
    have hle : |coord n j t k| ≤ scale L n := by dsimp [scale]; linarith [hn k]
    exact mul_le_mul hπ hle (abs_nonneg _) (by norm_num)
  apply Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  change (∑ k : Fin 3, freq n j t k ^ 2) ≤ _
  rw [Fin.sum_univ_three]
  have sq (k : Fin 3) : (freq n j t k)^2 ≤ (2*scale L n)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h k) 2
  nlinarith only [sq 0,sq 1,sq 2,sq_nonneg (scale L n)]

theorem high_geometry {L : ℝ} (hL : 32 ≤ L) (n : Lattice) (j : Fin 3) {t : ℝ}
    (ht : t ∈ Set.Icc 0 6) (hl : ∃ k : Fin 3, L-6 < |(n k:ℝ)|) :
    let r := radius (freq n j t)
    L/2 ≤ r ∧ scale L n ≤ 8*r ∧ r ≤ 8*scale L n := by
  obtain ⟨k,hk⟩ := hl
  let r := radius (freq n j t)
  have hc (k : Fin 3) : |(n k:ℝ)| ≤ r+6 :=
    (axis_motion n j ht k).1.trans (by linarith only [coord_le_radius n j t k])
  have h1 : L/2 ≤ r := by linarith [hc k]
  refine ⟨h1,?_,radius_upper L hL n j ht⟩
  dsimp only [scale]
  rw [shell_real,Fin.sum_univ_three]
  linarith only [hc 0,hc 1,hc 2,h1,hL]

theorem transition {L : ℝ} (hL : 32 ≤ L) {n : Lattice} (h : ∀ k, |(n k:ℝ)| ≤ 4*L) :
    scale L n ≤ 14*L := by
  rw [scale,shell_real,Fin.sum_univ_three]; linarith [h 0,h 1,h 2]

end Input3HorizontalScale
