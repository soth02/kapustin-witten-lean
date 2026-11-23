import CPhysData
import CPhysConjugateDomain013

set_option autoImplicit false
noncomputable section
namespace KWCPhysConjugateEnergy013
open KWCPhys363 KWCPhysConjugateDomain013

theorem vector_add (v w : C24) :
    conjugateVector (v + w) = conjugateVector v + conjugateVector w := by
  ext k
  simp [conjugateVector]

theorem vector_sub (v w : C24) :
    conjugateVector (v - w) = conjugateVector v - conjugateVector w := by
  ext k
  simp [conjugateVector]

theorem vector_real_smul (r : ℝ) (v : C24) :
    conjugateVector ((r : ℂ) • v) = (r : ℂ) • conjugateVector v := by
  ext k
  simp [conjugateVector, Complex.star_def]

theorem extend_conjugate (g : P) (h : ℝ) :
    extend (conjugateProfile g) h = conjugateVector (extend g h) := by
  by_cases hh : h ∈ Set.Ioc (0 : ℝ) 1
  · ext k
    simp [extend, hh, conjugateProfile, conjugateVector]
  · ext k
    simp [extend, hh, conjugateVector]

theorem heightDeriv_conjugate (g : P) (h : ℝ) :
    KWCPhys363.heightDeriv (conjugateProfile g) h =
      conjugateVector (KWCPhys363.heightDeriv g h) := by
  ext k
  change deriv (fun x => extend (conjugateProfile g) x k) h =
    star (deriv (fun x => extend g x k) h)
  have hf : (fun x => extend (conjugateProfile g) x k) =
      (fun x => star (extend g x k)) := by
    funext x
    exact congrFun (extend_conjugate g x) k
  rw [hf]
  exact DFunLike.congr_fun
    ((starL' ℝ : ℂ ≃L[ℝ] ℂ).comp_fderiv (f := fun x => extend g x k) (x := h)) 1

theorem angular_conjugate (n : ℤ) (g : P) (h : ℝ) :
    angular (-n) (conjugateProfile g) h = conjugateVector (angular n g h) := by
  unfold angular
  rw [extend_conjugate, mv_conjugate]
  ext k
  simp [conjugateVector, Complex.star_def]

theorem operator_conjugate (n : ℤ) (g : P) (h : ℝ) :
    KWCPhys363.Tn (-n) (conjugateProfile g) h =
      conjugateVector (KWCPhys363.Tn n g h) := by
  unfold Tn
  simp only [heightDeriv_conjugate, angular_conjugate, extend_conjugate,
    mv_conjugate, ← vector_real_smul, ← vector_add]

theorem square_conjugate (v : C24) : square (conjugateVector v) = square v := by
  simp [square, conjugateVector]

theorem AnDensity_conjugate (n : ℤ) (g : P) (h : ℝ) :
    AnDensity (-n) (conjugateProfile g) h = AnDensity n g h := by
  simp only [AnDensity, extend_conjugate, heightDeriv_conjugate,
    angular_conjugate, square_conjugate]

theorem shifted_operator_conjugate (n : ℤ) (g : P) (h : ℝ) :
    Tn (-n) (conjugateProfile g) h - (1 / 2 : ℂ) • extend (conjugateProfile g) h =
      conjugateVector (Tn n g h - (1 / 2 : ℂ) • extend g h) := by
  rw [operator_conjugate, extend_conjugate, vector_sub]
  have hs := vector_real_smul (1 / 2 : ℝ) (extend g h)
  simpa using congrArg (fun v => conjugateVector (Tn n g h) - v) hs.symm

theorem energy_conjugate (n : ℤ) (g : P) :
    KWCPhys363.An (-n) (conjugateProfile g) = KWCPhys363.An n g ∧
    KWCPhys363.Bn (-n) (conjugateProfile g) = KWCPhys363.Bn n g := by
  constructor
  · simp only [An, AnDensity_conjugate]
  · simp only [Bn, shifted_operator_conjugate, square_conjugate]

theorem bound_conjugate (K : ℝ) (n : ℤ)
    (hb : KWMW43Channels.ChanBound1 KWCPhys363.c_phys K n) :
    KWMW43Channels.ChanBound1 KWCPhys363.c_phys K (-n) := by
  change ∀ g, Dn (-n) g → An (-n) g ≤ ENNReal.ofReal K * Bn (-n) g
  intro g hg
  have hd : Dn n (conjugateProfile g) := by
    simpa only [neg_neg] using domain_conjugate (-n) g hg
  have hi := hb (conjugateProfile g) hd
  change An n (conjugateProfile g) ≤ ENNReal.ofReal K * Bn n (conjugateProfile g) at hi
  have he := energy_conjugate (-n) g
  have hA : An n (conjugateProfile g) = An (-n) g := by
    simpa only [neg_neg] using he.1
  have hB : Bn n (conjugateProfile g) = Bn (-n) g := by
    simpa only [neg_neg] using he.2
  rw [hA, hB] at hi
  exact hi

theorem bound_negative_iff (K : ℝ) (n : ℤ) :
    KWMW43Channels.ChanBound1 KWCPhys363.c_phys K (-n) ↔
      KWMW43Channels.ChanBound1 KWCPhys363.c_phys K n := by
  constructor
  · intro hb
    simpa only [neg_neg] using bound_conjugate K (-n) hb
  · exact bound_conjugate K n

theorem signed_two_three
    (h2 : KWMW43Channels.ChanBound1 KWCPhys363.c_phys 74 2)
    (h3 : KWMW43Channels.ChanBound1 KWCPhys363.c_phys 74 3) :
    ∀ n : ℤ, (|n| = 2 ∨ |n| = 3) →
      KWMW43Channels.ChanBound1 KWCPhys363.c_phys 74 n := by
  intro n hn
  have hc : n = 2 ∨ n = -2 ∨ n = 3 ∨ n = -3 := by
    by_cases hs : 0 ≤ n
    · rw [abs_of_nonneg hs] at hn
      omega
    · rw [abs_of_nonpos (le_of_not_ge hs)] at hn
      omega
  rcases hc with h | h | h | h
  · simpa only [h] using h2
  · simpa only [h] using (bound_negative_iff 74 2).mpr h2
  · simpa only [h] using h3
  · simpa only [h] using (bound_negative_iff 74 3).mpr h3

end KWCPhysConjugateEnergy013
