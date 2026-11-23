import Input3AngularGradientEntry
import Input3SlopeFreqOperator

open KWTargetPerturbation Input3PhysicalKernel Input3Shell Input3NearSlope
open GmOffDiagOverlap159 Input3SeparatedKernel Input3ComparableSymbol
set_option autoImplicit false
noncomputable section
namespace Input3GradientSynthesis

/-- All actual tangential operator derivatives have their correct row-dependent order. -/
theorem horizontal_frequencies : ∃ A : ℝ, 0<A ∧ ∀ (i : Fin 5) (j : Fin 3) (p q : Point),
    Guard p q → 2*|p 3-q 3| ≤ rT p q → rT p q ≤ p 3/2 → p 3 ≠ q 3 →
    ‖freqOp i j p q‖ ≤ A*slopeWeight i (p 3) (rT p q) := by
  obtain ⟨C,hC,H⟩ := physical_entry
  refine ⟨576*C,by positivity,?_⟩
  intro i j p q hg hh hR hne
  have hr : 0<rT p q := lt_of_le_of_ne (Real.sqrt_nonneg _) hg.2.2.symm
  have he (a b : Fin 24) : ‖(freqEntry i j (p 3) (q 3) (disp p q) a b).re‖ ≤ C*slopeWeight i (p 3) (rT p q) := by
    apply (Complex.abs_re_le_norm _).trans
    have hs : freqEntry i j (p 3) (q 3) (disp p q) a b =
        F216 (fun n => v j n*Input3SeparatedKernel.coeff i (p 3) (q 3) n a b) (disp p q) := by
      simp only [freqEntry,F216,smul_eq_mul,tsum_mul_left,xiFactor,v]
    rw [hs]; exact H i j p q hg.1 hg.2.1 hne hr hR hh a b
  exact (Input3NearSlope.lift_bound (mul_nonneg hC.le (slope_nonneg i hg.1.1.le hr.le)) he).trans_eq (by ring)

theorem angular_sector : ∃ C : ℝ, 0<C ∧ ∀ (i : Fin 5) (j : Fin 3) (p q : Point), Guard p q →
    2*|p 3-q 3| ≤ rT p q → rT p q ≤ p 3/16 → p 3≠q 3 →
    ‖freqOp i j p q‖ ≤ C*(p 3)*((rT p q)⁻¹)^5 := by
  obtain ⟨C,hC,H⟩ := horizontal_frequencies
  refine ⟨C,hC,?_⟩
  intro i j p q hg hh hR hne
  have hy := hg.1.1
  have hr : 0 < rT p q := lt_of_le_of_ne (Real.sqrt_nonneg _) hg.2.2.symm
  have h := H i j p q hg hh (by linarith) hne
  apply h.trans
  by_cases hi : i=0
  · simp only [slopeWeight,if_pos hi]
    have h1 : 1 ≤ p 3*(rT p q)⁻¹ := (le_div_iff₀ hr).mpr (by linarith)
    have h4 := mul_le_mul_of_nonneg_left h1 (pow_nonneg (inv_nonneg.mpr hr.le) 4)
    nlinarith only [mul_le_mul_of_nonneg_left h4 hC.le]
  · simp only [slopeWeight,if_neg hi]; rw [mul_assoc]

end Input3GradientSynthesis
