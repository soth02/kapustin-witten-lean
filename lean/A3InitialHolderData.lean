import A3HolderCompactBounds
import A3LocalizedUniformRadius
import A3HolderSpace

noncomputable section
namespace KWA3InitialHolderData
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWTargetEnergy
open KWA3HolderCompactBounds KWA3BoundaryDecayControl KWA3LocalizedUniformRadius
open KWA3HeightForcingLp KWA3HeightWeightedForcing KWA3ConstantPrincipalRows
open KWA3HolderSpace Set

def heightWindow (K : Set BoundaryPoint) (eta : ℝ) : Set Point :=
  {p | boundaryPoint p∈K ∧ 0<p 3 ∧ p 3<eta}

theorem heightWindow_height (K : Set BoundaryPoint) (eta : ℝ) (he : eta≤1) :
    HeightPatch (heightWindow K eta) := fun _ hp => ⟨hp.2.1,hp.2.2.le.trans he⟩

/-- Actual initial data on every compact physical window. The radius is
chosen before the amplitude, exponent, correction and window. The supplied
CompactHeightControl is exactly076's C0 result, not a Hölder premise. -/
theorem small_actual_initial_ball_data (d : Data) (hd : ValidData d)
    (beta : ℝ) (hI : KWPackagedScalarImport.I0 d beta)
    (hb1 : 1<beta) (hb2 : beta<2) :
    ∃rho : ℝ,0<rho ∧ ∀s : Amplitude,amplitudeSize s<rho →
      ∀nu : ℝ,0≤nu → nu≤1 → ∀v : Correction,CompactHeightControl v nu →
      ∀K : Set BoundaryPoint,IsCompact K →
      ∃A M F eta : ℝ,0≤A ∧ 0≤M ∧ 0≤F ∧ 0<eta ∧ eta≤1 ∧
        ∀p∈heightWindow K eta,
          (∀z∈normalizedBall,‖p 3 • correctionValue v (p+(p 3) • z)‖ ≤ A*(p 3)^nu) ∧
          (∀z∈normalizedBall,
            ‖p 3 • physicalCoefficient (approximation d s) (p+(p 3) • z)‖ ≤ M) ∧
          (∀z∈normalizedBall,
            ‖rescaledForcing p (physicalForcing (approximation d s)) z‖ ≤ F*(p 3)^nu) := by
  obtain ⟨rc,hrc,hcoeff⟩ := uniform_localized_coefficient_radius d hd hI.base
  obtain ⟨F,hF,rf,hrf,hforce⟩ := small_actual_weighted_forcing d hd beta hI hb1 hb2 1 (by norm_num)
  refine ⟨min rc rf,lt_min hrc hrf,?_⟩
  intro s hs nu hnu hnu1 v hv K hK
  obtain ⟨A,hA,eta,heta,heta1,hvalues⟩ := compact_rescaled_values v nu hnu hv K hK
  obtain ⟨M,hM,hMbound⟩ := hcoeff K hK 1 (by norm_num)
  have ha : 0≤amplitudeSize s := by unfold amplitudeSize; positivity
  refine ⟨A,M,F*amplitudeSize s,eta,hA,hM,mul_nonneg hF ha,heta,heta1,?_⟩
  intro p hp
  have hh : p∈halfSpace := hp.2.1
  have hp1 : p 3≤1 := hp.2.2.le.trans heta1
  refine ⟨hvalues p hh hp.1 hp.2.2,?_,?_⟩
  · exact hMbound s (hs.trans_le (min_le_left _ _)) p hh hp.1 hp1
  · intro z hz
    exact (hforce s (hs.trans_le (min_le_right _ _)) nu hnu1 p hh hp1 z hz).trans
      (mul_le_mul_of_nonneg_left (weight_le_height_power nu _ hnu hh) (mul_nonneg hF ha))

end KWA3InitialHolderData
