import Density644R277
import Hx554R277
import Join345R277
import Bridges171
set_option autoImplicit false
noncomputable section
namespace KWHx644
open MeasureTheory KWSzaHtail258 KWSeamm280

theorem hN_Jp (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarData d)
    (hC : KWSzaD7251.PlanVV ℂ) (h197 : KWHx554.Fourier197 d hs hC (T_d d hs.1)) :
    ∀ f, KWSzaD7251.StaticOrth d hs.1 f →
      volume (KWHx554.nullSet hC (T_d d hs.1) f) = 0 :=
  KWHx554.hN_Jp d hs hC (T_d d hs.1) h197

theorem hx_Jp (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarData d)
    (hC : KWSzaD7251.PlanVV ℂ) (h197 : KWHx554.Fourier197 d hs hC (T_d d hs.1)) :
    ∀ f, KWSzaD7251.StaticOrth d hs.1 f → ∀ xi : ℝ,
      xi ∉ KWHx554.nullSet hC (T_d d hs.1) f →
      ∃ x : (LinearPMap.adjoint (T_d d hs.1)).domain,
        (x : Carrier muX) = KWHx554.fourier hC f xi ∧
        LinearPMap.adjoint (T_d d hs.1) x = (Complex.I * (xi : ℂ)) • (x : Carrier muX) :=
  KWHx554.hx_Jp d hs hC (T_d_dense d hs.1) h197

-- C4's exact original binder skeleton, with T specialized; hT is now redundant.
theorem sza_of_Fourier197 (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarData d)
    (hC : KWSzaD7251.PlanVV ℂ)
    {H : Carrier muX →ₗ.[ℂ] Carrier muX} (hTH : T_d d hs.1 ≤ H)
    (hT : Dense ((T_d d hs.1).domain : Set (Carrier muX))) (hSA : IsSelfAdjoint H)
    (hdom : H.domain = (LinearPMap.adjoint (T_d d hs.1)).domain)
    (h197 : KWHx554.Fourier197 d hs hC (T_d d hs.1)) :
    KWA3ConditionalMinimumTarget.StaticZeroAnnihilator d hs.1 :=
  KWJPrimeSep345.sza_of_join_Jp_sep d hs hC hTH hT hSA hdom
    (KWHx554.nullSet hC (T_d d hs.1)) (hN_Jp d hs hC h197) (hx_Jp d hs hC h197)

theorem sza (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarData d)
    (hC : KWSzaD7251.PlanVV ℂ)
    {H : Carrier muX →ₗ.[ℂ] Carrier muX} (hTH : T_d d hs.1 ≤ H)
    (hSA : IsSelfAdjoint H) (hdom : H.domain = (LinearPMap.adjoint (T_d d hs.1)).domain)
    (h197 : KWHx554.Fourier197 d hs hC (T_d d hs.1)) :
    KWA3ConditionalMinimumTarget.StaticZeroAnnihilator d hs.1 :=
  sza_of_Fourier197 d hs hC hTH (T_d_dense d hs.1) hSA hdom h197

theorem hannihilator (d : KWTargetApproximation.Data) (hC : KWSzaD7251.PlanVV ℂ)
    (H : Carrier muX →ₗ.[ℂ] Carrier muX)
    (hTH : ∀ hs : KWMinimumTarget.ScalarData d, T_d d hs.1 ≤ H)
    (hSA : IsSelfAdjoint H)
    (hdom : ∀ hs : KWMinimumTarget.ScalarData d,
      H.domain = (LinearPMap.adjoint (T_d d hs.1)).domain)
    (h197 : ∀ hs : KWMinimumTarget.ScalarData d, KWHx554.Fourier197 d hs hC (T_d d hs.1)) :
    ∀ _hd : KWTargetApproximation.ValidData d, ∀ hs : KWMinimumTarget.ScalarData d,
      KWA3ConditionalMinimumTarget.StaticZeroAnnihilator d hs.1 :=
  fun _ hs => sza d hs hC (hTH hs) hSA (hdom hs) (h197 hs)
end KWHx644

set_option pp.fullNames true in
#check fun (d : KWTargetApproximation.Data) (hC : KWSzaD7251.PlanVV ℂ)
    (H : KWSzaHtail258.Carrier KWSeamm280.muX →ₗ.[ℂ] KWSzaHtail258.Carrier KWSeamm280.muX)
    (hTH : ∀ hs : KWMinimumTarget.ScalarData d, KWHx644.T_d d hs.1 ≤ H)
    (hSA : IsSelfAdjoint H)
    (hdom : ∀ hs : KWMinimumTarget.ScalarData d,
      H.domain = (LinearPMap.adjoint (KWHx644.T_d d hs.1)).domain)
    (h197 : ∀ hs : KWMinimumTarget.ScalarData d,
      KWHx554.Fourier197 d hs hC (KWHx644.T_d d hs.1)) =>
  KWCoreLowerBoundBridges171.minimum_kw_target_of_deep d
    (hannihilator := KWHx644.hannihilator d hC H hTH hSA hdom h197)
