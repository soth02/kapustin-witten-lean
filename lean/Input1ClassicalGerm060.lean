import Input1ClassicalOmega059
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory
open KWKerRealSourceBindCore717 KWKerRealRadialBind718 Input1UpperGraphGeometry1547
namespace Input1ClassicalGerm060

theorem classical_eigen_germ (f0 : Sphere → V) (lambda : ℝ)
    (hweak : Input1IntegralWeak1540.WeakOmega f0 lambda)
    (H : E → V) (hae : ∀ᵐ p ∂area, f0 p = H (diskCoordinates p))
    (xi : Core) (p : Sphere) (hp : p ∈ upper)
    (hloc : xi.val =ᶠ[nhds p] (fun q => H (diskCoordinates q))) :
    Omega xi p = lambda • xi.val p := by
  obtain ⟨s, hs, hsEq⟩ := hloc.exists_mem
  obtain ⟨t, hts, ht, hpt⟩ := mem_nhds_iff.mp hs
  let W : Set Sphere := t ∩ upper
  have hW : IsOpen W := ht.inter upper_open
  have hWu : W ⊆ upper := Set.inter_subset_right
  have hpW : p ∈ W := ⟨hpt, hp⟩
  have hae' : ∀ᵐ q ∂area, q ∈ W → f0 q = xi.val q := by
    filter_upwards [hae] with q hq hqW
    exact hq.trans (hsEq (hts hqW.1)).symm
  exact Input1ClassicalOmega059.classical_first_order
    f0 lambda hweak xi W hW hWu hae' p hpW

end Input1ClassicalGerm060
