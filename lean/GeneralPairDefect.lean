import PhysicalStructuralJet
import PhysicalPairDeterminant

/-! Positivity and exact equality cases of the ordered physical pair defect. -/
noncomputable section
open scoped BigOperators
namespace KWGeneralPairDefect
open KWPhysicalPairCoefficient KWPhysicalStructuralJet KWPhysicalJetGeometry

def pairTerm (centers : List (ℝ × ℝ)) (x w y : ℝ) (i j : Fin centers.length) : ℝ :=
  (fullAmplitude centers x w y * mixed centers x w y i j -
      first centers x w y i * first centers x w y j) *
    ((R centers x w y i-R centers x w y j)^2+separation centers i j) /
      (R centers x w y i*R centers x w y j)

def defect (centers : List (ℝ × ℝ)) (x w y : ℝ) : ℝ :=
  ∑ i : Fin centers.length, ∑ j : Fin centers.length, pairTerm centers x w y i j

theorem pairTerm_self (centers : List (ℝ × ℝ)) (x w y : ℝ) (i : Fin centers.length) :
    pairTerm centers x w y i i = 0 := by
  simp [pairTerm, separation_self]

theorem pairTerm_nonnegative (centers : List (ℝ × ℝ)) (x w y : ℝ) (hy : 0 < y)
    (i j : Fin centers.length) : 0 ≤ pairTerm centers x w y i j := by
  by_cases hij : i = j
  · subst j
    rw [pairTerm_self]
  · have hd := KWPhysicalPairDeterminant.determinant_positive_at centers i j hij x w y hy
    have hr := R_positive centers x w y hy i
    have hs := R_positive centers x w y hy j
    unfold pairTerm mixed first
    rw [if_neg hij]
    exact div_nonneg (mul_nonneg (le_of_lt hd) (by unfold separation; positivity))
      (le_of_lt (mul_pos hr hs))

theorem pairTerm_merged (centers : List (ℝ × ℝ)) (x w y : ℝ)
    (i j : Fin centers.length) (h : centers[i.val] = centers[j.val]) :
    pairTerm centers x w y i j = 0 := by
  simp [pairTerm, R, separation, h]

theorem pairTerm_positive (centers : List (ℝ × ℝ)) (x w y : ℝ) (hy : 0 < y)
    (i j : Fin centers.length) (h : centers[i.val] ≠ centers[j.val]) :
    0 < pairTerm centers x w y i j := by
  have hij : i ≠ j := by rintro rfl; exact h rfl
  have hd := KWPhysicalPairDeterminant.determinant_positive_at centers i j hij x w y hy
  have hsep : 0 < separation centers i j := by
    unfold separation
    have hx := sq_nonneg (centers[i.val].1-centers[j.val].1)
    have hw := sq_nonneg (centers[i.val].2-centers[j.val].2)
    by_contra hn
    have hx0 : (centers[i.val].1-centers[j.val].1)^2 = 0 := by nlinarith
    have hw0 : (centers[i.val].2-centers[j.val].2)^2 = 0 := by nlinarith
    exact h (Prod.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp hx0))
      (sub_eq_zero.mp (sq_eq_zero_iff.mp hw0)))
  unfold pairTerm mixed first
  rw [if_neg hij]
  exact div_pos (mul_pos hd (add_pos_of_nonneg_of_pos (sq_nonneg _) hsep))
    (mul_pos (R_positive centers x w y hy i) (R_positive centers x w y hy j))

theorem pairTerm_zero_iff (centers : List (ℝ × ℝ)) (x w y : ℝ) (hy : 0 < y)
    (i j : Fin centers.length) : pairTerm centers x w y i j = 0 ↔ centers[i.val] = centers[j.val] := by
  constructor
  · intro hz
    by_contra hn
    have hp := pairTerm_positive centers x w y hy i j hn
    linarith
  · exact pairTerm_merged centers x w y i j

theorem defect_nonnegative (centers : List (ℝ × ℝ)) (x w y : ℝ) (hy : 0 < y) :
    0 ≤ defect centers x w y := by
  exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg
    (fun j _ => pairTerm_nonnegative centers x w y hy i j))

theorem defect_zero_iff (centers : List (ℝ × ℝ)) (x w y : ℝ) (hy : 0 < y) :
    defect centers x w y = 0 ↔ ∀ i j : Fin centers.length, centers[i.val] = centers[j.val] := by
  unfold defect
  rw [Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => Finset.sum_nonneg (fun j _ => pairTerm_nonnegative centers x w y hy i j))]
  simp only [Finset.mem_univ, forall_true_left]
  simp_rw [Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => pairTerm_nonnegative centers x w y hy _ j)]
  simp only [Finset.mem_univ, forall_true_left, pairTerm_zero_iff centers x w y hy]

theorem defect_positive (centers : List (ℝ × ℝ)) (x w y : ℝ) (hy : 0 < y)
    (i j : Fin centers.length) (h : centers[i.val] ≠ centers[j.val]) :
    0 < defect centers x w y := by
  have hn : defect centers x w y ≠ 0 := fun hz =>
    h ((defect_zero_iff centers x w y hy).mp hz i j)
  exact lt_of_le_of_ne (defect_nonnegative centers x w y hy) (Ne.symm hn)

end KWGeneralPairDefect
