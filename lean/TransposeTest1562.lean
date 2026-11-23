import RegularDistribution1545
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Data.Matrix.Basic
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set Filter Topology
open Classical
open scoped ContDiff BigOperators
namespace TransposeTest1562
open RegularDistribution1545
noncomputable def basis (j : Fin 2) : E := EuclideanSpace.single j 1
noncomputable def partialDeriv (j : Fin 2) (f : E → ℂ) : E → ℂ :=
  fun x => fderiv ℝ f x (basis j)
-- Port: suppress executable matcher code, preserving the literal six equations.
set_option bootstrap.genMatcherCode false in
noncomputable def word : Fin 6 → List (Fin 2)
  | 0 => []
  | 1 => [0]
  | 2 => [1]
  | 3 => [0, 0]
  | 4 => [0, 1]
  | 5 => [1, 1]
noncomputable def derivative : List (Fin 2) → (E → ℂ) → (E → ℂ)
  | [], f => f
  | j :: js, f => partialDeriv j (derivative js f)
abbrev Coefficients := Fin 6 → E → Matrix I I ℂ
noncomputable def SmoothCoefficients (a : Coefficients) : Prop :=
  ∀ k i j, ContDiffOn ℝ ∞ (fun x => a k x i j) B
noncomputable def transposeTest (a : Coefficients) (i j : I) (ψ : E → ℂ) : E → ℂ :=
  fun x => if x ∈ B then
    ∑ k, ((-1 : ℂ) ^ (word k).length) *
      derivative (word k) (fun y => a k y i j * ψ y) x
    else 0

theorem B_open : IsOpen B := isOpen_lt continuous_norm continuous_const

theorem product_smooth (c : E → ℂ) (hc : ContDiffOn ℝ ∞ c B)
    (ψ : E → ℂ) (hψ : IsTest ψ) : ContDiff ℝ ∞ (fun x => c x * ψ x) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ tsupport ψ
  · exact (hc.contDiffAt (B_open.mem_nhds (hψ.2.2 hx))).mul hψ.1.contDiffAt
  · apply (contDiff_const : ContDiff ℝ ∞ (fun _ : E => (0 : ℂ))).contDiffAt.congr_of_eventuallyEq
    have hz := (not_mem_tsupport_iff_eventuallyEq.mp hx)
    filter_upwards [hz] with y hy
    simp only [Pi.zero_apply] at hy
    simp [hy]

theorem partial_support (j : Fin 2) (f : E → ℂ) :
    tsupport (partialDeriv j f) ⊆ tsupport f := by
  apply closure_minimal _ isClosed_closure
  intro x hx
  by_contra hn
  have hz := fderiv_of_not_mem_tsupport (𝕜 := ℝ) hn
  exact hx (by simp [partialDeriv, hz])

theorem derivative_support (w : List (Fin 2)) (f : E → ℂ) :
    tsupport (derivative w f) ⊆ tsupport f := by
  induction w with
  | nil => exact Subset.refl _
  | cons j js ih => exact (partial_support j _).trans ih

theorem derivative_smooth (w : List (Fin 2)) (f : E → ℂ)
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (derivative w f) := by
  induction w with
  | nil => exact hf
  | cons j js ih =>
    exact (ih.fderiv_right (by simp)).clm_apply contDiff_const

theorem term_support (a : Coefficients) (i j : I) (ψ : E → ℂ) (k : Fin 6) :
    tsupport (fun x => ((-1 : ℂ) ^ (word k).length) *
      derivative (word k) (fun y => a k y i j * ψ y) x) ⊆ tsupport ψ :=
  tsupport_mul_subset_right.trans ((derivative_support _ _).trans tsupport_mul_subset_right)

theorem sum_support (a : Coefficients) (i j : I) (ψ : E → ℂ) :
    tsupport (fun x => ∑ k, ((-1 : ℂ) ^ (word k).length) *
      derivative (word k) (fun y => a k y i j * ψ y) x) ⊆ tsupport ψ := by
  apply closure_minimal _ isClosed_closure
  intro x hx
  by_contra hn
  apply hx
  apply Finset.sum_eq_zero
  intro k _
  exact image_eq_zero_of_nmem_tsupport
    (f := fun y => ((-1 : ℂ) ^ (word k).length) *
      derivative (word k) (fun z => a k z i j * ψ z) y)
    (fun ht => hn (term_support a i j ψ k ht))

theorem transpose_eq_sum (a : Coefficients) (i j : I) (ψ : E → ℂ)
    (hψ : IsTest ψ) : transposeTest a i j ψ = fun x =>
      ∑ k, ((-1 : ℂ) ^ (word k).length) *
        derivative (word k) (fun y => a k y i j * ψ y) x := by
  funext x
  by_cases hx : x ∈ B
  · simp [transposeTest, hx]
  · rw [transposeTest, if_neg hx]
    symm
    exact image_eq_zero_of_nmem_tsupport
      (f := fun y => ∑ k, ((-1 : ℂ) ^ (word k).length) *
        derivative (word k) (fun z => a k z i j * ψ z) y)
      (fun ht => hx (hψ.2.2 (sum_support a i j ψ ht)))

theorem transposeTest_isTest (a : Coefficients) (ha : SmoothCoefficients a)
    (i j : I) (ψ : E → ℂ) (hψ : IsTest ψ) : IsTest (transposeTest a i j ψ) := by
  rw [transpose_eq_sum a i j ψ hψ]
  have hs := sum_support a i j ψ
  refine ⟨?_, ?_, hs.trans hψ.2.2⟩
  · exact ContDiff.sum (fun k _ => contDiff_const.mul
      (derivative_smooth _ _ (product_smooth _ (ha k i j) ψ hψ)))
  · exact hψ.2.1.of_isClosed_subset isClosed_closure hs
end TransposeTest1562
