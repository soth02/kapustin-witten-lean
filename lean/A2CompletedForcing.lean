import A2ForcingTransport
import PackagedScalarImport

/-! The actual aligned forcing as an element of the existing output L2 space.
The stronger scalar package is explicit and does not alter the original target. -/
noncomputable section
namespace KWA2CompletedForcing
open KWTargetApproximation KWMinimumTarget KWTargetEnergy KWRegularityImports
open KWA3OutputL2
open scoped ENNReal

/-- Constants precede all amplitudes; the closed amplitude ball is obtained
by shrinking the strict transport radius. -/
theorem completed_forcing (d:Data) (hd:ValidData d) (beta nu:ℝ)
    (hI0:KWPackagedScalarImport.I0 d beta) (hnu:0≤nu)
    (hb1:1<beta) (hb2:beta<2) (hgap:3/2+nu<beta) :
    ∃C:ℝ,0≤C ∧ ∃r:ℝ,0<r ∧ ∀s:Amplitude,amplitudeSize s≤r →
      ∃F:OutputL2,RepresentsOutput (residual d nu s 0) F ∧ ‖F‖≤C*amplitudeSize s := by
  obtain ⟨C,hC,r,hr,h⟩ := KWA2ForcingTransport.forcing_memLp_bound d hd hI0.base
    nu beta hnu hb1 hb2 hgap hI0.secondOrder
  refine ⟨C,hC,r/2,by positivity,?_⟩
  intro s hs
  obtain ⟨hm,hb⟩ := h s (by linarith)
  let F := toOutputL2 (residual d nu s 0) hm
  have hF : RepresentsOutput (residual d nu s 0) F := toOutputL2_represents _ hm
  refine ⟨F,hF,?_⟩
  have he : ‖F‖ₑ≤ENNReal.ofReal (C*amplitudeSize s) := by
    rw [representative_enorm _ _ hF]
    exact hb
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
  have hn : 0≤C*amplitudeSize s := mul_nonneg hC (by unfold amplitudeSize; positivity)
  simpa only [ENNReal.toReal_ofReal hn,toReal_enorm] using ht

end KWA2CompletedForcing
