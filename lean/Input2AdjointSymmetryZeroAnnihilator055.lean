import Input2StaticOrthComplexWeakIdentity048
import Input2WeakSolutionZero024
import Density644R277
import A3ConditionalMinimumTarget

set_option autoImplicit false
open MeasureTheory
open scoped LinearPMap

namespace Input2AdjointSymmetryZeroAnnihilator055

theorem sza_of_adjoint_symm (d : KWTargetApproximation.Data)
    (hs : KWMinimumTarget.ScalarSmooth d)
    (hsym : ∀ x y : (LinearPMap.adjoint (KWHx644.T_d d hs)).domain,
      @Inner.inner ℂ (KWSzaHtail258.Carrier KWSeamm280.muX) _
        ((LinearPMap.adjoint (KWHx644.T_d d hs)) x) (y : KWSzaHtail258.Carrier KWSeamm280.muX) =
      @Inner.inner ℂ (KWSzaHtail258.Carrier KWSeamm280.muX) _
        (x : KWSzaHtail258.Carrier KWSeamm280.muX) ((LinearPMap.adjoint (KWHx644.T_d d hs)) y)) :
    KWA3ConditionalMinimumTarget.StaticZeroAnnihilator d hs := by
  intro f hf
  let g := KWSzaHtail258.repOf KWSeamm280.muX KWJPrime345.Jp f
  have hGm := Lp.aestronglyMeasurable g
  have hG2 : Integrable (fun t => ‖g t‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm hGm).mp (Lp.memLp g)
  have hz : ∀ᵐ t ∂(volume : Measure ℝ), g t = 0 :=
    Input2WeakSolutionZero024.weak_solution_eq_zero_of_adjoint_symm
      (KWHx644.T_d_dense d hs) hsym hGm hG2
      (Input2StaticOrthComplexWeakIdentity048.weak_eq_of_staticOrth d hs f hf)
  have hg : g = 0 := Lp.ext
    (Filter.EventuallyEq.trans hz (Lp.coeFn_zero (KWSzaHtail258.Carrier KWSeamm280.muX) 2
      (volume : Measure ℝ)).symm)
  exact KWSzaHtail258.tail_injective KWSeamm280.muX KWJPrime345.Jp f hg

theorem hannihilator_of_adjoint_symm (d : KWTargetApproximation.Data)
    (hADJ : ∀ _hd : KWTargetApproximation.ValidData d,
      ∀ hs : KWMinimumTarget.ScalarData d,
        ∀ x y : (LinearPMap.adjoint (KWHx644.T_d d hs.1)).domain,
          @Inner.inner ℂ (KWSzaHtail258.Carrier KWSeamm280.muX) _
            ((LinearPMap.adjoint (KWHx644.T_d d hs.1)) x) (y : KWSzaHtail258.Carrier KWSeamm280.muX) =
          @Inner.inner ℂ (KWSzaHtail258.Carrier KWSeamm280.muX) _
            (x : KWSzaHtail258.Carrier KWSeamm280.muX) ((LinearPMap.adjoint (KWHx644.T_d d hs.1)) y)) :
    ∀ _hd : KWTargetApproximation.ValidData d,
      ∀ hs : KWMinimumTarget.ScalarData d,
        KWA3ConditionalMinimumTarget.StaticZeroAnnihilator d hs.1 := by
  intro hd hsFull
  exact sza_of_adjoint_symm d hsFull.1 (hADJ hd hsFull)

end Input2AdjointSymmetryZeroAnnihilator055
