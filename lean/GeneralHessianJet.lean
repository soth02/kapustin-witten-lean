import RadiusHessian
import GeneralStructuralJet
import ErasureReindexing

/-! Actual radius-Hessian sums and the fixed-radii height wave identity.
All indexing is by occurrences, so repeated radii remain valid. -/
noncomputable section
namespace KWGeneralHessianJet
open KWIndependentRadiusDerivatives KWRootPairIndexing KWRadiusHessian
open KWGeneralStructuralJet KWErasureReindexing KWPolarizedWeight
open KWMovingEndpointDerivative KWShiftProductDerivative
open scoped BigOperators

theorem mixedRadius_piecewise (radii : List ℝ) (y : ℝ) (i j : Fin radii.length) :
    mixedRadius radii y i j =
      if i = j then 0 else amplitude (remainingAt radii i.val j.val) y := by
  by_cases h : i = j
  · subst j
    simp [mixedRadius_diagonal]
  · rw [if_neg h, mixedRadius_eq radii y i j h]

theorem weighted_hessian_row (radii : List ℝ) (y : ℝ) (i : Fin radii.length)
    (weight : ℝ → ℝ) :
    (∑ j : Fin radii.length, weight radii[j.val] * mixedRadius radii y i j) =
      ∑ k : Fin (radii.eraseIdx i.val).length,
        weight (radii.eraseIdx i.val)[k.val] * firstRadius (radii.eraseIdx i.val) y k := by
  classical
  have hz : weight radii[i.val] * mixedRadius radii y i i = 0 := by
    rw [mixedRadius_diagonal, mul_zero]
  have he : (∑ j : Fin radii.length, weight radii[j.val] * mixedRadius radii y i j) =
      ∑ j ∈ Finset.univ.erase i, weight radii[j.val] * mixedRadius radii y i j := by
    simpa only [hz, add_zero] using
      (Finset.sum_erase_add (Finset.univ : Finset (Fin radii.length)))
        (fun j => weight radii[j.val] * mixedRadius radii y i j) (Finset.mem_univ i) |>.symm
  rw [he]
  calc
    _ = ∑ j ∈ Finset.univ.erase i,
        weight radii[j.val] * amplitude (remainingAt radii i.val j.val) y := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [mixedRadius_eq radii y i j (Ne.symm (Finset.mem_erase.mp hj).1)]
    _ = _ := by
      rw [sum_double_erasure radii i (fun a rem => weight a * amplitude rem y)]
      simp_rw [firstRadius_eq]

theorem hessian_row (radii : List ℝ) (y : ℝ) (i : Fin radii.length) :
    (∑ j : Fin radii.length, mixedRadius radii y i j) =
      ∑ k : Fin (radii.eraseIdx i.val).length, firstRadius (radii.eraseIdx i.val) y k := by
  simpa only [one_mul] using weighted_hessian_row radii y i (fun _ => 1)

/-- The fixed-radii height second derivative equals the full ordered radius Hessian sum. -/
theorem wave_identity (radii : List ℝ) (y : ℝ) :
    deriv (deriv (amplitude radii)) y =
      ∑ i : Fin radii.length, ∑ j : Fin radii.length, mixedRadius radii y i j := by
  have he : amplitude radii = movingAverage (productWeight radii 1) :=
    funext (amplitude_eq_moving radii)
  rw [he, KWEndpointSecondDerivative.deriv_deriv_fixed_radii]
  simp_rw [hessian_row, sum_firstRadius_endpoint]
  rw [← Finset.sum_div, Finset.sum_sub_distrib]
  congr 1
  rw [← sumEraseProduct_eq radii y, ← sumEraseProduct_eq radii (-y)]
  rfl

/-- Differentiated Euler identity, proved from Euler on the erased list.
The derivative of `firstRadius` is actual height differentiation with all radii fixed. -/
theorem differentiated_euler (radii : List ℝ) (y : ℝ) (i : Fin radii.length) :
    (∑ j : Fin radii.length, radii[j.val] * mixedRadius radii y i j) +
      y * deriv (fun z => firstRadius radii z i) y =
      (radii.length : ℝ) * firstRadius radii y i := by
  have hlen : (radii.eraseIdx i.val).length + 1 = radii.length := by
    rw [List.length_eraseIdx_of_lt i.isLt]
    have := i.isLt
    omega
  have hreal : ((radii.eraseIdx i.val).length : ℝ) + 1 = (radii.length : ℝ) := by
    exact_mod_cast hlen
  have hrow := weighted_hessian_row radii y i id
  simp only [id_eq] at hrow
  rw [hrow]
  simp_rw [firstRadius_eq]
  have he := euler_identity (radii.eraseIdx i.val) y
  simp_rw [firstRadius_eq] at he
  rw [hreal] at he
  exact he

#print axioms weighted_hessian_row
#print axioms hessian_row
#print axioms wave_identity
#print axioms differentiated_euler
#print axioms mixedRadius_piecewise
end KWGeneralHessianJet
