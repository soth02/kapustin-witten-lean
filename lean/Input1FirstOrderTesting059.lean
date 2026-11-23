import Input1DiskSquareTransfer1579
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory
open KWKerRealSourceBindCore717 KWKerRealRadialBind718
open scoped InnerProductSpace RealInnerProductSpace
namespace Input1FirstOrderTesting059

theorem local_first_order_testing (f0 : Sphere → V) (lambda : ℝ)
    (hweak : Input1IntegralWeak1540.WeakOmega f0 lambda)
    (xi : Core) (W : Set Sphere)
    (hae : ∀ᵐ p ∂area, p ∈ W → f0 p = xi.val p)
    (eta : Core) (heta : tsupport eta.val ⊆ W) :
    (∫ p : Sphere, ⟪Omega xi p - lambda • xi.val p, eta.val p⟫_ℝ ∂area) = 0 := by
  have ho : (fun p => ⟪f0 p, Omega eta p⟫_ℝ) =ᵐ[area]
      (fun p => ⟪xi.val p, Omega eta p⟫_ℝ) := by
    filter_upwards [hae] with p hp
    by_cases hw : p ∈ W
    · rw [hp hw]
    · have hs : p ∉ tsupport eta.val := fun hs => hw (heta hs)
      rw [Input1OmegaCoreClosure1575.omega_zero_off eta p hs]
      simp
  have hc : (fun p => ⟪f0 p, eta.val p⟫_ℝ) =ᵐ[area]
      (fun p => ⟪xi.val p, eta.val p⟫_ℝ) := by
    filter_upwards [hae] with p hp
    by_cases hw : p ∈ W
    · rw [hp hw]
    · have hs : p ∉ tsupport eta.val := fun hs => hw (heta hs)
      rw [image_eq_zero_of_nmem_tsupport hs]
      simp
  have he := hweak eta
  rw [integral_congr_ae ho, integral_congr_ae hc] at he
  have hsym := (ISymmetryCore_integral_iff.mp
    Input1CoreSymmetry1538.core_symmetry) xi eta
  have hi := ((Omega_continuous xi).inner (𝕜 := ℝ)
    (core_continuous eta)).integrable_of_hasCompactSupport
      (μ := area) (HasCompactSupport.of_compactSpace _)
  have hj := ((core_continuous xi).inner (𝕜 := ℝ)
    (core_continuous eta)).integrable_of_hasCompactSupport
      (μ := area) (HasCompactSupport.of_compactSpace _)
  simp only [inner_sub_left, real_inner_smul_left]
  rw [integral_sub hi (hj.const_mul lambda), integral_const_mul, hsym, he, sub_self]

end Input1FirstOrderTesting059
