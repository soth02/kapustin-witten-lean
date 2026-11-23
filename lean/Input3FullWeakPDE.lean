import Input3WeakSymbolIntegration

open MeasureTheory Set
open scoped Matrix Interval
open GmOffDiagSym159 Input3SeparatedKernel Input3InfiniteGreen Input3ModeJump
noncomputable section
namespace Input3FullWeak

/-- Each column is the original physical row zero integrated against the actual derivative
    of the infinite Fourier test in the output height or one of the three spatial directions. -/
def heightIntegral (φ : Lattice → ℝ → ℂ) (a s b : ℝ) : M24 := fun k l =>
  ∫ y in a..b, derivativeRead φ s k l y

def tangentIntegral (φ : Lattice → ℝ → ℂ) (j : Fin 3) (a s b : ℝ) : M24 := fun k l =>
  ∫ y in a..b, tangentRead φ j s k l y

theorem integrated_tangent {a s b : ℝ} (ha : 0 < a) (has : a < s) (hsb : s < b) (hb : b < 4)
    {φ : Lattice → ℝ → ℂ} {A : Lattice → ℝ} (T : Test a b φ A) (j : Fin 3) :
    (∀ k l, IntervalIntegrable (tangentRead φ j s k l) volume a b) ∧
    integrated j.succ.castSucc φ a s b = -tangentIntegral φ j a s b := by
  have ht (k l : Fin 24) : tangentRead φ j s k l =ᵐ[volume.restrict (Ι a b)]
      (fun y => -(weighted j.succ.castSucc φ s y k l)) := by
    filter_upwards [regular_heights has hsb] with y hy
    exact (tangent_slice T (mem_Icc_of_Ioo hy.1) (ha.trans hy.1.1) (hy.1.2.trans hb) (ha.trans has)
      (hsb.trans hb) hy.2 j k l).2
  refine ⟨fun k l => (weighted_integrable ha has hsb hb T _ k l).neg.congr (ht k l).symm, ?_⟩
  ext k l
  simp only [integrated, Matrix.neg_apply, tangentIntegral, intervalIntegral.integral_congr_ae_restrict (ht k l),
    intervalIntegral.integral_neg, neg_neg]

/-- The normalized first-order operator acts on the original physical value row.
    Its source is the identity times the test at horizontal zero and the prescribed source height. -/
theorem full_green {a s b : ℝ} (ha : 0 < a) (has : a < s) (hsb : s < b) (hb : b < 4)
    {φ : Lattice → ℝ → ℂ} {A : Lattice → ℝ} (T : Test a b φ A) :
    -heightIntegral φ a s b - (∑ j : Fin 3, Jc j * tangentIntegral φ j a s b) -
      Ac * integrated 0 φ a s b = horizontal (fun n => φ n s) 0 • (1 : M24) := by
  have h : -heightIntegral φ a s b - integrated 4 φ a s b = horizontal (fun n => φ n s) 0 • (1 : M24) := by
    exact tested_eq ha has hsb hb T
  rw [← h, integrated_residual ha has hsb hb T, Fin.sum_univ_three]
  have h0 := (integrated_tangent ha has hsb hb T 0).2
  have h1 := (integrated_tangent ha has hsb hb T 1).2
  have h2 := (integrated_tangent ha has hsb hb T 2).2
  change integrated 1 φ a s b = _ at h0
  change integrated 2 φ a s b = _ at h1
  change integrated 3 φ a s b = _ at h2
  rw [h0,h1,h2, mul_neg, mul_neg, mul_neg]
  abel

theorem full_integrability {a s b : ℝ} (ha : 0 < a) (has : a < s) (hsb : s < b) (hb : b < 4)
    {φ : Lattice → ℝ → ℂ} {A : Lattice → ℝ} (T : Test a b φ A) (k l : Fin 24) :
    IntervalIntegrable (derivativeRead φ s k l) volume a b ∧
    (∀ j, IntervalIntegrable (tangentRead φ j s k l) volume a b) ∧
    IntervalIntegrable (fun y => weighted 0 φ s y k l) volume a b :=
  ⟨(green ha has hsb hb T k l).1, fun j => (integrated_tangent ha has hsb hb T j).1 k l,
    weighted_integrable ha has hsb hb T 0 k l⟩

/-- Return the full normalized operator to the original 920 forcing coordinates. -/
theorem full_packed_green {a s b : ℝ} (ha : 0 < a) (has : a < s) (hsb : s < b) (hb : b < 4)
    {φ : Lattice → ℝ → ℂ} {A : Lattice → ℝ} (T : Test a b φ A) (v : KWFmu370.St) :
    cR (KWXprimeU0.M 3) *ᵥ ((-heightIntegral φ a s b - (∑ j : Fin 3, Jc j * tangentIntegral φ j a s b) -
      Ac * integrated 0 φ a s b) *ᵥ complexFlat (MWLitCpackElaboration1201.Cpack1201 v)) =
      horizontal (fun n => φ n s) 0 • complexFlat v := by
  rw [full_green ha has hsb hb T, ← tested_eq ha has hsb hb T]
  exact packed_green ha has hsb hb T v

end Input3FullWeak
