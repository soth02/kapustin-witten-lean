import WeightedPairIntegral
import IntervalVariance
import PolarizedWeight
import ShiftProductDerivative
import Mathlib.Data.List.Perm.Basic

noncomputable section
namespace KWIndependentRadiusDerivatives
open KWPolarizedWeight KWIntervalVariance MeasureTheory
open scoped BigOperators

def amplitude (radii : List ℝ) (y : ℝ) : ℝ :=
  (y/2) * ∫ t, productWeight radii y t ∂intervalMeasure

def firstMoment (radii : List ℝ) (y : ℝ) : ℝ :=
  (y/2) * ∫ t, productWeight radii y t * t ∂intervalMeasure

theorem amplitude_perm {a b : List ℝ} (h : a.Perm b) (y : ℝ) :
    amplitude a y = amplitude b y := by
  unfold amplitude
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  exact (h.map _).prod_eq

theorem amplitude_cons (r : ℝ) (radii : List ℝ) (y : ℝ) :
    amplitude (r::radii) y = r * amplitude radii y + y * firstMoment radii y := by
  obtain ⟨h0,h1,_⟩ := moment_integrability (productWeight radii y)
    (productWeight_continuous radii y).continuousOn
  have he : (fun t => productWeight (r::radii) y t) =
      fun t => r*productWeight radii y t + y*(productWeight radii y t*t) := by
    funext t
    simp only [productWeight, List.map_cons, List.prod_cons]
    ring
  unfold amplitude firstMoment
  rw [he, integral_add (h0.const_mul r) (h1.const_mul y), integral_const_mul, integral_const_mul]
  ring

theorem amplitude_set_eq (radii : List ℝ) (i : Fin radii.length) (r y : ℝ) :
    amplitude (radii.set i.val r) y = r*amplitude (radii.eraseIdx i.val) y +
      y*firstMoment (radii.eraseIdx i.val) y := by
  rw [amplitude_perm (List.set_perm_cons_eraseIdx i.isLt r), amplitude_cons]

theorem hasDerivAt_radius (radii : List ℝ) (i : Fin radii.length) (r y : ℝ) :
    HasDerivAt (fun z => amplitude (radii.set i.val z) y)
      (amplitude (radii.eraseIdx i.val) y) r := by
  simp_rw [amplitude_set_eq]
  simpa only [one_mul] using
    ((hasDerivAt_id r).mul_const (amplitude (radii.eraseIdx i.val) y)).add_const
      (y*firstMoment (radii.eraseIdx i.val) y)

def firstRadius (radii : List ℝ) (y : ℝ) (i : Fin radii.length) : ℝ :=
  deriv (fun r => amplitude (radii.set i.val r) y) radii[i.val]

theorem firstRadius_eq (radii : List ℝ) (y : ℝ) (i : Fin radii.length) :
    firstRadius radii y i = amplitude (radii.eraseIdx i.val) y :=
  (hasDerivAt_radius radii i radii[i.val] y).deriv

def sumEraseProduct (radii : List ℝ) (s : ℝ) : ℝ :=
  ∑ i : Fin radii.length, productWeight (radii.eraseIdx i.val) 1 s

theorem sumEraseProduct_eq (radii : List ℝ) (s : ℝ) :
    sumEraseProduct radii s = KWShiftProductDerivative.shiftSlope radii s := by
  induction radii with
  | nil => simp [sumEraseProduct, KWShiftProductDerivative.shiftSlope]
  | cons r rs ih =>
    simp only [sumEraseProduct, List.length_cons, Fin.sum_univ_succ,
      Fin.val_zero, Fin.val_succ, List.eraseIdx_zero, List.eraseIdx_cons_succ,
      productWeight, List.map_cons, List.prod_cons, mul_one,
      ← Finset.mul_sum, KWShiftProductDerivative.shiftSlope]
    rw [← ih]
    simp [sumEraseProduct, productWeight]

theorem weighted_erasure_identity (radii : List ℝ) (s : ℝ) :
    (∑ i : Fin radii.length, radii[i.val] * productWeight (radii.eraseIdx i.val) 1 s) =
      (radii.length:ℝ) * productWeight radii 1 s - s*KWShiftProductDerivative.shiftSlope radii s := by
  have hterm (i : Fin radii.length) :
      (radii[i.val]+s)*productWeight (radii.eraseIdx i.val) 1 s = productWeight radii 1 s := by
    have h := ((List.getElem_cons_eraseIdx_perm i.isLt).map (fun r : ℝ => r+s)).prod_eq
    simpa [productWeight] using h
  have hsum : (∑ i : Fin radii.length, radii[i.val]*productWeight (radii.eraseIdx i.val) 1 s) +
      s*KWShiftProductDerivative.shiftSlope radii s = (radii.length:ℝ)*productWeight radii 1 s := by
    rw [← sumEraseProduct_eq]
    unfold sumEraseProduct
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    calc
      _ = ∑ i : Fin radii.length, (radii[i.val]+s)*productWeight (radii.eraseIdx i.val) 1 s := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = _ := by simp_rw [hterm]; simp
  linarith

end KWIndependentRadiusDerivatives
