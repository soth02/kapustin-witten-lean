import Input3AllPeriodPropagation
import Input3UniformModes
import Mathlib.Analysis.SpecialFunctions.Integrals
open Set Filter MeasureTheory GmOffDiagSym159 Input3SeparatedKernel GmAffineEntrySumNorm1301
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Input3AllPeriod

abbrev Vec := Fin 24 → ℂ

def integrand (up : Bool) (k : ℕ) (n : Lattice) (y : ℝ) (g : ℝ→Vec) (s : ℝ) : Vec :=
  (s⁻¹ : ℝ) • (branch up k n y s).mulVec (g s)

def action (k : ℕ) (n : Lattice) (g : ℝ→Vec) (y : ℝ) : Vec :=
  (∫ s in (0:ℝ)..y, integrand true k n y g s) + ∫ s in y..4, integrand false k n y g s

theorem N_vec (X : M24) (v : Vec) : ‖X.mulVec v‖ ≤ N X*‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (N_nonneg _) (norm_nonneg _))).mpr
  intro i
  change ‖∑ j : Fin 24, X i j*v j‖ ≤ _
  apply (norm_sum_le _ _).trans
  calc
    ∑ j : Fin 24, ‖X i j*v j‖ ≤ ∑ j : Fin 24, ‖X i j‖*‖v‖ := by
      apply Finset.sum_le_sum;intro j _;rw [norm_mul];exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) (norm_nonneg _)
    _ = (∑ j : Fin 24, ‖X i j‖)*‖v‖ := (Finset.sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun l _ => Finset.sum_nonneg (fun j _ => norm_nonneg (X l j))) (Finset.mem_univ i)) (norm_nonneg _)

theorem integrand_cont (b : Bool) (k : ℕ) (n : Lattice) (y : ℝ) {g : ℝ→Vec}
    (hc : ContinuousOn g (Ioo 0 4)) : ContinuousOn (integrand b k n y g) (Ioo 0 4) := by
  intro s hs
  have cs : ContinuousAt (fun t : ℝ => t⁻¹) s := continuousAt_inv₀ hs.1.ne'
  have cu (j : Fin 24) : ContinuousAt (fun t => g t j) s :=
    (continuous_apply j).continuousAt.comp (hc.continuousAt (isOpen_Ioo.mem_nhds hs))
  have ck (i j : Fin 24) := (source_deriv b k n y hs.1 i j).continuousAt
  apply ContinuousAt.continuousWithinAt
  apply cs.smul
  apply continuousAt_pi.mpr;intro i
  exact tendsto_finset_sum Finset.univ fun j _ => (ck i j).tendsto.mul (cu j).tendsto

theorem integrand_bound (b : Bool) (k : ℕ) (n : Lattice) (y : ℝ) (g : ℝ→Vec) {s : ℝ} (hs : 0<s) :
    ‖integrand b k n y g s‖ ≤ s⁻¹*(N (branch b k n y s)*‖g s‖) := by
  rw [integrand,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs)]
  exact mul_le_mul_of_nonneg_left (N_vec ..) (inv_nonneg.mpr hs.le)

theorem dominated_interval {f : ℝ→Vec} {d : ℝ→ℝ} {a b : ℝ} (hab : a≤b)
    (hc : ContinuousOn f (Ioo a b)) (hi : IntervalIntegrable d volume a b)
    (hb : ∀ s ∈ Ioo a b, ‖f s‖ ≤ d s) :
    IntervalIntegrable f volume a b ∧ ‖∫ s in a..b, f s‖ ≤ ∫ s in a..b, d s := by
  have hd := (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp hi
  have hf : IntegrableOn f (Ioo a b) := hd.mono' (hc.aestronglyMeasurable measurableSet_Ioo)
    ((ae_restrict_mem measurableSet_Ioo).mono fun s hs => hb s hs)
  have h := (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr hf
  exact ⟨h,(intervalIntegral.norm_integral_le_integral_norm hab).trans
    (intervalIntegral.integral_mono_on_of_le_Ioo hab h.norm hi hb)⟩

def matrixAction (X : M24) : Vec →L[ℝ] Vec := (Matrix.toLin' X).toContinuousLinearMap.restrictScalars ℝ

theorem matrixAction_apply (X : M24) (v : Vec) : matrixAction X v=X.mulVec v := rfl

end Input3AllPeriod
