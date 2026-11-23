import IndependentRadiusDerivatives
import RootPairIndexing
import GeneralEndpointIdentities

/-! Actual independent-radius second derivatives. List positions, not values,
distinguish factors; equal radii are allowed. No physical coordinate derivative. -/
noncomputable section
namespace KWRadiusHessian
open KWIndependentRadiusDerivatives KWRootPairIndexing
open scoped BigOperators

theorem erase_order {α : Type*} (l : List α) (i j : ℕ) (h : j < i) :
    (l.eraseIdx j).eraseIdx (i-1) = (l.eraseIdx i).eraseIdx j := by
  induction l generalizing i j with
  | nil => simp
  | cons a l ih =>
    cases i with
    | zero => omega
    | succ i =>
      cases j with
      | zero => simp
      | succ j =>
        cases i with
        | zero => omega
        | succ i =>
          simpa only [List.eraseIdx_cons_succ, Nat.succ_sub_one] using
            congrArg (List.cons a) (ih (i+1) j (by omega))

theorem hasDerivAt_diagonal (radii : List ℝ) (i : Fin radii.length) (r y : ℝ) :
    HasDerivAt (deriv (fun z => amplitude (radii.set i.val z) y)) 0 r := by
  have he : deriv (fun z => amplitude (radii.set i.val z) y) =
      fun _ => amplitude (radii.eraseIdx i.val) y := by
    funext z
    exact (hasDerivAt_radius radii i z y).deriv
  rw [he]
  exact hasDerivAt_const r _

theorem deriv_deriv_diagonal (radii : List ℝ) (i : Fin radii.length) (r y : ℝ) :
    deriv (deriv (fun z => amplitude (radii.set i.val z) y)) r = 0 :=
  (hasDerivAt_diagonal radii i r y).deriv

/-- Both differentiations are genuine derivatives of the double-updated amplitude. -/
theorem hasDerivAt_mixed (radii : List ℝ) (i j : Fin radii.length)
    (hne : i ≠ j) (r s y : ℝ) :
    HasDerivAt (fun z => deriv (fun t => amplitude ((radii.set i.val z).set j.val t) y) s)
      (amplitude (remainingAt radii i.val j.val) y) r := by
  have he : (fun z => deriv (fun t => amplitude ((radii.set i.val z).set j.val t) y) s) =
      fun z => amplitude ((radii.set i.val z).eraseIdx j.val) y := by
    funext z
    exact (hasDerivAt_radius (radii.set i.val z)
      ⟨j.val, by simpa only [List.length_set] using j.isLt⟩ s y).deriv
  rw [he]
  have hv : i.val ≠ j.val := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hv with hij | hji
  · have hi : i.val < (radii.eraseIdx j.val).length := by
      rw [List.length_eraseIdx_of_lt j.isLt]
      omega
    simp_rw [List.eraseIdx_set_gt hij]
    simpa only [remainingAt, max_eq_right (le_of_lt hij), min_eq_left (le_of_lt hij)] using
      hasDerivAt_radius (radii.eraseIdx j.val) ⟨i.val, hi⟩ r y
  · have hi : i.val-1 < (radii.eraseIdx j.val).length := by
      rw [List.length_eraseIdx_of_lt j.isLt]
      have := i.isLt
      omega
    simp_rw [List.eraseIdx_set_lt hji]
    have hd := hasDerivAt_radius (radii.eraseIdx j.val) ⟨i.val-1, hi⟩ r y
    rw [erase_order radii i.val j.val hji] at hd
    simpa only [remainingAt, max_eq_left (le_of_lt hji), min_eq_right (le_of_lt hji)] using hd

def mixedRadius (radii : List ℝ) (y : ℝ) (i j : Fin radii.length) : ℝ :=
  deriv (fun r => deriv (fun s => amplitude ((radii.set i.val r).set j.val s) y)
    radii[j.val]) radii[i.val]

theorem mixedRadius_eq (radii : List ℝ) (y : ℝ) (i j : Fin radii.length)
    (hne : i ≠ j) : mixedRadius radii y i j = amplitude (remainingAt radii i.val j.val) y :=
  (hasDerivAt_mixed radii i j hne radii[i.val] radii[j.val] y).deriv

theorem mixedRadius_symmetric (radii : List ℝ) (y : ℝ) (i j : Fin radii.length)
    (hne : i ≠ j) : mixedRadius radii y i j = mixedRadius radii y j i := by
  rw [mixedRadius_eq radii y i j hne, mixedRadius_eq radii y j i (Ne.symm hne)]
  simp only [remainingAt, max_comm, min_comm]

theorem mixedRadius_diagonal (radii : List ℝ) (y : ℝ) (i : Fin radii.length) :
    mixedRadius radii y i i = 0 := by
  unfold mixedRadius
  simp only [List.set_set, deriv_const]

/-- The second shift derivative is the sum of first shift derivatives after
deleting one occurrence. This follows from differentiating a proved function equality. -/
theorem secondShiftSlope_eq_sum (radii : List ℝ) (s : ℝ) :
    KWGeneralEndpointIdentities.secondShiftSlope radii s =
      ∑ i : Fin radii.length, KWShiftProductDerivative.shiftSlope (radii.eraseIdx i.val) s := by
  have he : KWShiftProductDerivative.shiftSlope radii =
      fun z => ∑ i : Fin radii.length, KWPolarizedWeight.productWeight (radii.eraseIdx i.val) 1 z := by
    funext z
    exact (sumEraseProduct_eq radii z).symm
  have hd := HasDerivAt.sum (u := (Finset.univ : Finset (Fin radii.length)))
    (fun i _ => KWShiftProductDerivative.hasDerivAt_shiftProduct (radii.eraseIdx i.val) s)
  have hactual := KWGeneralEndpointIdentities.hasDerivAt_shiftSlope radii s
  rw [he] at hactual
  exact hactual.unique hd

/-- The ordered second-deletion sum retains multiplicity and contains no diagonal factor deletion. -/
theorem secondShiftSlope_eq_double_sum (radii : List ℝ) (s : ℝ) :
    KWGeneralEndpointIdentities.secondShiftSlope radii s =
      ∑ i : Fin radii.length, ∑ j : Fin (radii.eraseIdx i.val).length,
        KWPolarizedWeight.productWeight ((radii.eraseIdx i.val).eraseIdx j.val) 1 s := by
  rw [secondShiftSlope_eq_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact (sumEraseProduct_eq (radii.eraseIdx i.val) s).symm

#print axioms deriv_deriv_diagonal
#print axioms hasDerivAt_mixed
#print axioms mixedRadius_eq
#print axioms mixedRadius_symmetric
#print axioms mixedRadius_diagonal
#print axioms secondShiftSlope_eq_double_sum
end KWRadiusHessian
