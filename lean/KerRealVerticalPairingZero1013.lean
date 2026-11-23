import Mathlib.Analysis.Calculus.MeanValue
set_option autoImplicit false
open Filter Set
namespace KerRealVerticalPairingZero1013

/-- Two arbitrary positive heights have equal values when `T` has zero derivative on `(0, ∞)`.
Direct application of `IsOpen.is_const_of_deriv_eq_zero` on the open preconnected interval `Ioi 0`. -/
theorem vertical_pairing_const1013 (T : ℝ → ℝ)
    (hT : ∀ y : ℝ, 0 < y → HasDerivAt T 0 y)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    T x = T y :=
  isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0 : ℝ)).isPreconnected
    (fun z hz => (hT z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hT z hz).deriv) hx hy

/-- For any positive height `y`, `T` agrees with the constant `T y` on the right-neighbourhood
filter `nhdsWithin 0 (Ioi 0)`. -/
theorem vertical_pairing_eventuallyEq_const1013 (T : ℝ → ℝ)
    (hT : ∀ y : ℝ, 0 < y → HasDerivAt T 0 y)
    {y : ℝ} (hy : 0 < y) :
    T =ᶠ[nhdsWithin 0 (Ioi 0)] fun _ => T y :=
  eventuallyEq_of_mem self_mem_nhdsWithin (fun _ hx => vertical_pairing_const1013 T hT hx hy)

/-- Unchanged 908 D2 header: a differentiable scalar pairing on `(0, ∞)` with zero derivative
and zero right limit at `0` vanishes at every positive height. -/
theorem vertical_pairing_zero908 (T : ℝ → ℝ)
    (hT : ∀ y : ℝ, 0 < y → HasDerivAt T 0 y)
    (h0 : Tendsto T (nhdsWithin 0 (Ioi 0)) (nhds 0)) :
    ∀ y : ℝ, 0 < y → T y = 0 := by
  intro y hy
  have h_ev : T =ᶠ[nhdsWithin 0 (Ioi 0)] fun _ => T y :=
    vertical_pairing_eventuallyEq_const1013 T hT hy
  have h_ty : Tendsto T (nhdsWithin 0 (Ioi 0)) (nhds (T y)) :=
    tendsto_const_nhds.congr' h_ev.symm
  exact tendsto_nhds_unique h_ty h0

end KerRealVerticalPairingZero1013
