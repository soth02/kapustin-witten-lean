import A3WeakExistence

/-! Conditional passage from the actual weak existence theorem to the
existing ContractionConclusion and Good specifications. REG_int and REG_bd
remain explicit imports. No uniqueness or MinimumKWTarget is asserted. -/
noncomputable section
namespace KWA3RegularityConsumer
open KWTargetApproximation KWTargetPerturbation KWMinimumTarget KWRegularityImports
open KWA3WeakExistence KWA3InverseInterface

/-- The actual weak solution supplies the formerly hypothetical contraction
conclusion, conditional only on the displayed scalar and inverse inputs. -/
theorem conditional_contraction_conclusion (d:Data) (hd:ValidData d)
    (beta nu Ci:ℝ) (hI:KWPackagedScalarImport.I0 d beta) (hnu:0≤nu)
    (hb1:1<beta) (hb2:beta<2) (hgap:3/2+nu<beta)
    (hINV:INV d hI.base.smooth nu Ci) :
    ∃C:ℝ,0≤C ∧ ∃rho:ℝ,0<rho ∧ ∀s:Amplitude,amplitudeSize s≤rho →
      ContractionConclusion d nu C s := by
  obtain ⟨M,hM,rho,hrho,hweak⟩:=
    conditional_weak_solution d hd beta nu Ci hI hnu hb1 hb2 hgap hINV
  refine ⟨(2+nu)*M,by positivity,rho,hrho,?_⟩
  intro s hsmall
  obtain ⟨hg,X,hw,hx⟩:=hweak s hsmall
  refine ⟨hnu,hg,X,hw,?_⟩
  change ‖X.val‖≤M*amplitudeSize s at hx
  calc
    (2+nu)*‖X.val‖≤(2+nu)*(M*amplitudeSize s):=
      mul_le_mul_of_nonneg_left hx (by linarith)
    _=((2+nu)*M)*amplitudeSize s:=by ring

/-- Constants are fixed before amplitudes and before the two per-amplitude
regularity assumptions. The conclusion is the exact existing Good predicate,
including both core clauses, physical equations/gauge and all five limits. -/
theorem conditional_good (d:Data) (hd:ValidData d)
    (beta nu Ci:ℝ) (hI:KWPackagedScalarImport.I0 d beta) (hnu:0≤nu)
    (hb1:1<beta) (hb2:beta<2) (hgap:3/2+nu<beta)
    (hINV:INV d hI.base.smooth nu Ci) :
    ∃C:ℝ,0≤C ∧ ∃rho:ℝ,0<rho ∧ ∀s:Amplitude,amplitudeSize s≤rho →
      REG_int d nu s → REG_bd d nu s → ∃v:Correction,Good d nu C s v := by
  obtain ⟨C,hC,rho,hrho,hc⟩:=
    conditional_contraction_conclusion d hd beta nu Ci hI hnu hb1 hb2 hgap hINV
  refine ⟨C,hC,rho,hrho,?_⟩
  intro s hsmall hi hb
  exact contraction_and_regularity_implies_Good d nu C s (hc s hsmall) hi hb

end KWA3RegularityConsumer
