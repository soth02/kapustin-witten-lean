import A3ConstantPrincipalRows
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv

noncomputable section
namespace KWDiracKernel
open KWTargetPerturbation KWPrincipalSymbol
open KWStaticKWDerivatives (coordDeriv slice)
open scoped BigOperators

abbrev KernelMatrix := Matrix (Fin 8) (Fin 8) ℝ

/-- Euclidean squared radius, expressed in the literal four coordinates. -/
def denominator (epsilon : ℝ) (x : Point) : ℝ :=
  epsilon^2 + ∑ i : Fin 4, (x i)^2

/-- The transpose of the actual eight-row principal symbol at x. -/
def numerator (x : Point) : KernelMatrix :=
  fun r c => ∑ i : Fin 4, x i * symbol i c r

/-- Unnormalized regularized fundamental kernel for the actual Dirac rows.
The sign is positive: D*=-sum S_i^T partial_i differentiates the positive
Newton potential. Normalization by the mass of its divergence comes later. -/
def kernel (epsilon : ℝ) (x : Point) : KernelMatrix :=
  fun r c => numerator x r c / (denominator epsilon x)^2

def diracKernel (epsilon : ℝ) (x : Point) : KernelMatrix :=
  fun r c => ∑ i : Fin 4, ∑ a : Fin 8,
    symbol i r a * coordDeriv (fun z => kernel epsilon z a c) x i

theorem denominator_pos (epsilon : ℝ) (he : epsilon ≠ 0) (x : Point) :
    0 < denominator epsilon x := by
  have hs : 0 ≤ ∑ i : Fin 4, (x i)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have he2 : 0 < epsilon^2 := sq_pos_of_ne_zero he
  unfold denominator
  linarith

theorem coordinate_slice_derivative (x : Point) (i j : Fin 4) :
    HasDerivAt (fun t : ℝ => Function.update x i t j)
      (if j=i then 1 else 0) (x i) := by
  by_cases hj : j=i
  · subst j
    simpa only [Function.update_self,ite_true] using hasDerivAt_id (x i)
  · simpa only [Function.update_of_ne hj,if_neg hj] using hasDerivAt_const (x i) (x j)

theorem denominator_slice_derivative (epsilon : ℝ) (x : Point) (i : Fin 4) :
    HasDerivAt (slice (denominator epsilon) x i) (2*x i) (x i) := by
  have h := (hasDerivAt_const (x i) (epsilon^2)).add
    (HasDerivAt.sum (u:=Finset.univ) (fun j _ => (coordinate_slice_derivative x i j).pow 2))
  convert h using 1
  simp [mul_ite,ite_mul]

theorem numerator_slice_derivative (x : Point) (i : Fin 4) (r c : Fin 8) :
    HasDerivAt (slice (fun z => numerator z r c) x i) (symbol i c r) (x i) := by
  have h := HasDerivAt.sum (u:=Finset.univ)
    (fun j _ => (coordinate_slice_derivative x i j).mul_const (symbol j c r))
  simpa [slice,numerator,ite_mul,Finset.sum_ite_eq'] using h

/-- Actual canonical coordinate derivative, with both chain factors retained. -/
theorem kernel_partial (epsilon : ℝ) (x : Point) (hq : denominator epsilon x ≠ 0)
    (i : Fin 4) (r c : Fin 8) :
    coordDeriv (fun z => kernel epsilon z r c) x i =
      symbol i c r / (denominator epsilon x)^2 -
        4*x i*numerator x r c / (denominator epsilon x)^3 := by
  have hn := numerator_slice_derivative x i r c
  have hd := (denominator_slice_derivative epsilon x i).pow 2
  have h := hn.div hd (by simpa [slice] using pow_ne_zero 2 hq)
  change deriv (slice (fun z => kernel epsilon z r c) x i) (x i)=_
  have heq : slice (fun z => kernel epsilon z r c) x i =
      fun t => slice (fun z => numerator z r c) x i t /
        (slice (denominator epsilon) x i t)^2 := rfl
  rw [heq,h.deriv]
  simp only [slice,Function.update_self]
  field_simp
  ring

end KWDiracKernel
