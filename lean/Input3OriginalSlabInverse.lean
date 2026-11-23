import Input3PhysicalAgreements
import Input3EntireFarMoments
open KWTargetPerturbation KWXprimeU1 KWFprime255 KWHmu396 MWLitLprimeCLM775
open MWLitSmoothCutoffAdmissibility1197 MWLitLprimePhysicalLinearMap772
set_option autoImplicit false
noncomputable section
namespace Input3OriginalSlabInverse

/-- One bounded inverse on the entire original period-six space and both literal
composition identities. The norm estimates hold for the same operator. -/
theorem inverse : ∃ K : ℝ, 0≤K ∧ ∃ R : Fprime →L[ℝ] Xprime,
    ‖R‖ ≤ K ∧ (∀ f, ‖R f‖ ≤ K*‖f‖ ∧ hq 0 0 (R f).val ≤ K*‖f‖) ∧
    R.comp Lprime = ContinuousLinearMap.id ℝ Xprime ∧
    Lprime.comp R = ContinuousLinearMap.id ℝ Fprime ∧
    KWFred371.IsFredholmAtPin Lprime ∧ KWFred371.fredIndex Lprime=0 := by
  obtain ⟨D,_,H⟩ := Input3EntireFarMoments.moving zeta1197_admissible
  exact Input3LastFarEstimate.physical_inverse (D:=D) (by norm_num) H

/-- The actual 772 equation and 1414 norm for every original forcing. On every
subclass the same inverse agrees with every solution assignment satisfying that equation. -/
theorem physical_assembly : ∃ K : ℝ, 0≤K ∧ ∃ R : Fprime →L[ℝ] Xprime,
    (∀ f, KWXprimeCore292.Nx (R f) ≤ K*Nf f ∧ hq 0 0 (R f).val ≤ K*Nf f ∧ LphysPer (R f)=f.val) ∧
    (∀ (f : Fprime) (u : Xprime), LphysPer u=f.val → u=R f) ∧
    (∀ (Y : Set Fprime) (T : Y → Xprime), (∀ f : Y, LphysPer (T f)=f.val.val) → ∀ f : Y, T f=R f.val) := by
  obtain ⟨K,hK,R,_,hN,hL,hR,_,_⟩ := inverse
  obtain ⟨equation,unique,agree⟩ := physical_agreements hL hR
  exact ⟨K,hK,R,fun f => ⟨(hN f).1,(hN f).2,equation f⟩,unique,agree⟩

theorem uniform_finite_bound : ∃ C : ℝ, 0≤C ∧ MWLitL8CshellLeanTwin1192.L8PropShell1192 C := by
  obtain ⟨D,_,H⟩ := Input3EntireFarMoments.moving zeta1197_admissible
  exact Input3LastFarEstimate.finite_bound (D:=D) (by norm_num) H

end Input3OriginalSlabInverse
