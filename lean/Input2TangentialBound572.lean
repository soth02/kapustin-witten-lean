import Input2ActualAngularPrincipal268

set_option autoImplicit false
set_option relaxedAutoImplicit false
open KWSzaHtail258 Input2PolarTensorCore946
open scoped BigOperators

namespace Input2TangentialBound572

theorem radialGamma_single (j : Fin 3) (v : CValue) :
    Input2ActualRadialClifford268.radialGamma (Pi.single j 1) v =
      KWPairPrincipal314.principal j v := by
  classical
  simp [Input2ActualRadialClifford268.radialGamma, Pi.single_apply]

theorem principal_norm (j : Fin 3) (v : CValue) :
    ‖KWPairPrincipal314.principal j v‖ = ‖v‖ := by
  have h := Input2ActualRadialClifford268.radialGamma_norm_sq (Pi.single j 1) v
  rw [radialGamma_single] at h
  have hs : (∑ k : Fin 3, ((Pi.single j 1 : Fin 3 → ℝ) k)^2) = (1 : ℝ) := by
    classical
    simp [Pi.single_apply]
  rw [hs, one_mul] at h
  nlinarith [norm_nonneg (KWPairPrincipal314.principal j v), norm_nonneg v]

theorem radialGamma_sphere_norm (omega : Sphere3) (v : CValue) :
    ‖Input2ActualRadialClifford268.radialGamma (fun i => (omega : Euc3) i) v‖ = ‖v‖ := by
  have h := Input2ActualRadialClifford268.radialGamma_norm_sq
    (fun i => (omega : Euc3) i) v
  rw [Input2ActualAngularPrincipal268.sphere3_sum_sq, one_mul] at h
  nlinarith [norm_nonneg
    (Input2ActualRadialClifford268.radialGamma (fun i => (omega : Euc3) i) v), norm_nonneg v]

theorem sphere_coord_abs_le (omega : Sphere3) (j : Fin 3) :
    |(omega : Euc3) j| ≤ 1 := by
  apply (sq_le_one_iff_abs_le_one ((omega : Euc3) j)).mp
  calc
    ((omega : Euc3) j)^2 ≤ ∑ k : Fin 3, ((omega : Euc3) k)^2 :=
      Finset.single_le_sum (fun k _ => sq_nonneg ((omega : Euc3) k)) (Finset.mem_univ j)
    _ = 1 := Input2ActualAngularPrincipal268.sphere3_sum_sq omega

theorem tangentialC_norm_le (omega : Sphere3) (j : Fin 3) (z : CValue) :
    ‖Input2ActualAngularPrincipal268.tangentialC (fun i => (omega : Euc3) i) j z‖ ≤ 2 * ‖z‖ := by
  unfold Input2ActualAngularPrincipal268.tangentialC
  calc
    _ ≤ ‖-(Input2ActualRadialClifford268.radialGamma
        (fun i => (omega : Euc3) i) (KWPairPrincipal314.principal j z))‖ +
        ‖((omega : Euc3) j : ℂ) • z‖ := norm_sub_le _ _
    _ = ‖z‖ + |(omega : Euc3) j| * ‖z‖ := by
      rw [norm_neg, radialGamma_sphere_norm, principal_norm, norm_smul,
        Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ‖z‖ + 1 * ‖z‖ :=
      add_le_add_left (mul_le_mul_of_nonneg_right (sphere_coord_abs_le omega j) (norm_nonneg z)) _
    _ = 2 * ‖z‖ := by ring

end Input2TangentialBound572
