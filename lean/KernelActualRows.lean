import KernelRepresentation
import A3ConstantPrincipalRows

/-! The singular representation consumes the literal eight augmented KW
principal rows, for arbitrary compact smooth fields in all 24 components. -/
set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
namespace KWKernelActualRows
open KWTargetPerturbation KWPrincipalSymbol KWDiracKernel KWKernelCompactLimit
open KWKernelRepresentation KWA1LocalRows KWA3ConstantPrincipalRows
open KWStaticKWAlgebra
open KWStaticKWDerivatives (coordDeriv)
open KWStaticKWReconstruction (derivatives)
open MeasureTheory
open scoped ContDiff

def testFields (g : Fin 8→Fin 3→Point→ℝ) : Correction :=
  (fun p i k=>g (Fin.castAdd 4 i) k p,
   fun p i k=>g (Fin.natAdd 4 i) k p)

def principalTest (g : Fin 8→Fin 3→Point→ℝ) (p : Point) (r : Fin 8) (k : Fin 3) : ℝ :=
  ∑i:Fin 4,∑c:Fin 8,symbol i r c*coordDeriv (g c k) p i

theorem principal_test_actual (g : Fin 8→Fin 3→Point→ℝ) (p : Point)
    (r : Fin 8) (k : Fin 3) :
    principalTest g p r k =
      principal (derivatives (testFields g).1 p,derivatives (testFields g).2 p) r k := by
  fin_cases r <;>
    simp [principalTest,principal,symbol,symbolInt,Matrix.map_apply,
      Fin.sum_univ_succ,derivatives,testFields,coordDeriv] <;> ring

theorem reflected_kernel_integrable (epsilon : ℝ) (x : Point) (r c : Fin 8)
    (f : Point→ℝ) (hf : Continuous f) (hc : HasCompactSupport f) :
    Integrable (fun y:Point=>kernel epsilon (x-y) r c*f y) := by
  have h := compact_kernel_integrable epsilon r c (fun z=>f (x-z))
    (hf.comp (continuous_const.sub continuous_id))
    (hc.comp_homeomorph (Homeomorph.subLeft x))
  have ht := (integrable_comp_sub_left (fun z:Point=>kernel epsilon z r c*f (x-z)) x).2 h
  simpa only [sub_sub_cancel] using ht

theorem kernel_derivative_test_integrable (x : Point) (r a : Fin 8)
    (g : Fin 8→Fin 3→Point→ℝ)
    (hg : ∀c k,ContDiff ℝ (∞ : WithTop ℕ∞) (g c k))
    (hc : ∀c k,HasCompactSupport (g c k)) (i : Fin 4) (c : Fin 8) (k : Fin 3) :
    Integrable (fun y:Point=>kernel 0 (x-y) r a*
      (symbol i a c*coordDeriv (g c k) y i)) := by
  apply reflected_kernel_integrable
  · exact continuous_const.mul (KWA3CoreIBP.D_smooth (g c k) (hg c k) i).continuous
  · apply (KWA3CoreIBP.D_compact (g c k) (hg c k) (hc c k) i).mono
    intro y hy hz
    change coordDeriv (g c k) y i=0 at hz
    exact hy (by simp [hz])

theorem representation_with_principal_rows (x : Point) (r : Fin 8)
    (g : Fin 8→Fin 3→Point→ℝ)
    (hg : ∀c k,ContDiff ℝ (∞ : WithTop ℕ∞) (g c k))
    (hc : ∀c k,HasCompactSupport (g c k)) (k : Fin 3) :
    g r k x=(∑a:Fin 8,∫y:Point,kernel 0 (x-y) r a*principalTest g y a k)/kernelMass := by
  rw [normalized_singular_representation x r g hg hc k]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp only [principalTest,Finset.mul_sum]
  rw [integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro i _
    exact (integral_finset_sum _ (fun c _=>kernel_derivative_test_integrable x r a g hg hc i c k)).symm
  · intro i _
    exact integrable_finset_sum _ (fun c _=>kernel_derivative_test_integrable x r a g hg hc i c k)

theorem physical_linear_zero_principal (g : Fin 8→Fin 3→Point→ℝ) (p : Point)
    (r : Fin 8) (k : Fin 3) :
    KWA1Operator.physicalLinear 0 (testFields g) p r k=principalTest g p r k := by
  change rowsMap 0 (correctionValue (testFields g) p,
    (derivatives (testFields g).1 p,derivatives (testFields g).2 p)) r k=_
  rw [rows_constant_principal,principal_test_actual]
  simp

theorem actual_kw_singular_representation (x : Point) (r : Fin 8)
    (g : Fin 8→Fin 3→Point→ℝ)
    (hg : ∀c k,ContDiff ℝ (∞ : WithTop ℕ∞) (g c k))
    (hc : ∀c k,HasCompactSupport (g c k)) (k : Fin 3) :
    g r k x=(∑a:Fin 8,∫y:Point,kernel 0 (x-y) r a*
      KWA1Operator.physicalLinear 0 (testFields g) y a k)/kernelMass := by
  simp_rw [physical_linear_zero_principal]
  exact representation_with_principal_rows x r g hg hc k

end KWKernelActualRows
