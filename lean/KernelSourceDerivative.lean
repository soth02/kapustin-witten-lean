import KernelSourceDerivativeLocal
import KernelRepresentation
import KernelL8Potential
import KernelDerivativeBounds

/-! Source-side differentiation of the actual singular potential. The
reflection is an exact change of variables; no minus sign appears when
the derivative is transferred to the translated source. -/
noncomputable section
set_option autoImplicit false
namespace KWKernelSourceDerivative
open KWTargetPerturbation KWDiracKernel KWKernelRepresentation KWKernelL8Potential
open KWKernelDerivativeBounds MeasureTheory Set Filter
open KWStaticKWDerivatives (coordDeriv)
open scoped ContDiff Convolution

def scalarProduct : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ

theorem potential_eq_convolution (epsilon : ℝ) (r c : Fin 8) (g : Point → ℝ) :
    potential epsilon r c g =
      (fun z => kernel epsilon z r c) ⋆[scalarProduct,volume] g := by
  funext x
  rw [potential, reflected_kernel_integral]
  rfl

def sourceDerivative (epsilon : ℝ) (r c : Fin 8) (g : Point → ℝ) (x : Point) : Point →L[ℝ] ℝ :=
  ((fun z => kernel epsilon z r c) ⋆[scalarProduct.precompR Point,volume] fderiv ℝ g) x

theorem potential_hasFDerivAt_source (epsilon : ℝ) (r c : Fin 8) (g : Point → ℝ)
    (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (x : Point) :
    HasFDerivAt (potential epsilon r c g) (sourceDerivative epsilon r c g x) x := by
  rw [potential_eq_convolution]
  exact hc.hasFDerivAt_convolution_right scalarProduct
    (actual_kernel_locallyIntegrable epsilon r c) hg x

theorem sourceDerivative_coordinate (epsilon : ℝ) (r c : Fin 8) (g : Point → ℝ)
    (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (x : Point) (i : Fin 4) :
    sourceDerivative epsilon r c g x (coordinateVector i) =
      potential epsilon r c (fun p => fderiv ℝ g p (coordinateVector i)) x := by
  rw [sourceDerivative, convolution_precompR_apply scalarProduct
    (actual_kernel_locallyIntegrable epsilon r c) (hc.fderiv ℝ) (hg.continuous_fderiv le_rfl),
    potential_eq_convolution]

/-- This is the reusable directional-jet convention of the bootstrap:
the derivative is the actual Fréchet derivative evaluated on the fixed
coordinate basis vector, with the original Point norm and volume. -/
theorem potential_fderiv_coordinate_source (epsilon : ℝ) (r c : Fin 8) (g : Point → ℝ)
    (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (x : Point) (i : Fin 4) :
    fderiv ℝ (potential epsilon r c g) x (coordinateVector i) =
      potential epsilon r c (fun p => fderiv ℝ g p (coordinateVector i)) x := by
  rw [(potential_hasFDerivAt_source epsilon r c g hg hc x).fderiv]
  exact sourceDerivative_coordinate epsilon r c g hg hc x i

theorem potential_coordDeriv_source (epsilon : ℝ) (r c : Fin 8) (g : Point → ℝ)
    (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (x : Point) (i : Fin 4) :
    coordDeriv (potential epsilon r c g) x i =
      potential epsilon r c (fun p => coordDeriv g p i) x := by
  rw [coordinate_derivative_eq_fderiv
    (potential_hasFDerivAt_source epsilon r c g hg hc x).differentiableAt]
  change fderiv ℝ (potential epsilon r c g) x (coordinateVector i)=_
  rw [potential_fderiv_coordinate_source epsilon r c g hg hc x i]
  congr 1
  funext p
  exact (coordinate_derivative_eq_fderiv (hg.differentiable le_rfl p) i).symm

/-- Ordinary convolution preserves the finite regularity already present
in the compact source; this theorem alone asserts no extra derivative. -/
theorem potential_contDiff_of_source (n : ℕ∞) (epsilon : ℝ) (r c : Fin 8) (g : Point → ℝ)
    (hg : ContDiff ℝ n g) (hc : HasCompactSupport g) :
    ContDiff ℝ n (potential epsilon r c g) := by
  rw [potential_eq_convolution]
  exact hc.contDiff_convolution_right scalarProduct
    (actual_kernel_locallyIntegrable epsilon r c) hg

end KWKernelSourceDerivative
