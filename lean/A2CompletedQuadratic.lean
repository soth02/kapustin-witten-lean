import A2QuadraticCoefficients
import A2QuadraticContinuity

/-! The actual aligned eight-row KW quadratic term on the original completed
energy space. Its core identity retains the moved evaluation point and all
form transports. Only valid geometry is needed, not scalar I0 or INV. -/
noncomputable section
namespace KWA2CompletedQuadratic
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWTargetEnergy
open KWRegularityImports KWA3EnergyCarrier KWA3OutputL2 KWA2CoreSobolev
open KWA2AlignedQuadratic KWA2QuadraticCoefficients KWA2EnergyBilinear
open KWA2QuadraticContinuity KWWeightedAugmentedSource MeasureTheory Set Filter
open scoped Topology

def CoreRestriction (d:Data) (s:Amplitude) (nu:ℝ)
    (B:EnergyCarrier nu→L[ℝ]EnergyCarrier nu→L[ℝ]OutputL2) : Prop :=
  ∀u:Correction,∀hu:Core u,RepresentsOutput
    (weightedOutput nu (alignedQuadratic d s u))
    (B (coreElement nu u hu) (coreElement nu u hu))

/-- One radius and one quadratic constant precede every bend, nonnegative
weight exponent and correction. The only input is actual ValidData. -/
theorem completed_quadratic (d:Data) (hd:ValidData d) :
    ∃K:ℝ,0≤K ∧ ∃rho:ℝ,0<rho ∧ ∀s:Amplitude,amplitudeSize s≤rho →
      ∀nu:ℝ,0≤nu → ∃B:EnergyCarrier nu→L[ℝ]EnergyCarrier nu→L[ℝ]OutputL2,
        ‖B‖≤K ∧ CoreRestriction d s nu B ∧
        ∀X Y:EnergyCarrier nu,‖B X X-B Y Y‖≤K*(‖X‖+‖Y‖)*‖X-Y‖ := by
  obtain ⟨C,hC,rc,hrc,hcoeff⟩:=small_weighted_coefficient_package d hd
  obtain ⟨rg,hrg,hgeom⟩:=KWTargetSmallBendGeometry.small_bend_geometry d hd
  let r:=min rc rg/2
  have hr:0<r:=div_pos (lt_min hrc hrg) (by norm_num)
  refine ⟨5*C*(sobolevConstant:ℝ)^2,by positivity,r,hr,?_⟩
  intro s hs nu hnu
  have hs':amplitudeSize s<min rc rg:=lt_of_le_of_lt hs (by dsimp [r]; linarith [lt_min hrc hrg])
  obtain ⟨hA,hb⟩:=hcoeff s (hs'.trans_le (min_le_left _ _)) nu hnu
  have hg:ValidGeometry d s:=(hgeom s (hs'.trans_le (min_le_right _ _))).1
  have hH:MeasurableSet (halfSpace:Set Point):=
    (isOpen_lt continuous_const (continuous_apply 3)).measurableSet
  have hb':∀ᵐ p ∂halfSpaceMeasure,‖weightedCoefficient d s nu p‖≤C:=by
    filter_upwards [ae_restrict_mem hH] with p hp
    exact hb p hp
  let B:=energyBilinear (weightedCoefficient d s nu) hA C hC hb' nu
  have hB:‖B‖≤5*C*(sobolevConstant:ℝ)^2:=energyBilinear_norm _ _ _ _ _ _
  refine ⟨B,hB,?_,diagonal_difference_bound B _ hB⟩
  intro u hu
  filter_upwards [energyBilinear_represents (weightedCoefficient d s nu) hA C hC hb' nu
    u u hu hu,ae_restrict_mem hH] with p hp hpH
  exact hp.trans (congrArg pack (weighted_coefficient_core d s nu u hg p hpH).symm)

theorem core_quadratics_converge (d:Data) (s:Amplitude) (nu:ℝ)
    (B:EnergyCarrier nu→L[ℝ]EnergyCarrier nu→L[ℝ]OutputL2)
    (hB:CoreRestriction d s nu B) (X:EnergyCarrier nu)
    (u:ℕ→Correction) (hu:∀n,Core (u n))
    (hlim:Tendsto (fun n=>coreElement nu (u n) (hu n)) atTop (𝓝 X)) :
    (∀n,RepresentsOutput (weightedOutput nu (alignedQuadratic d s (u n)))
      (B (coreElement nu (u n) (hu n)) (coreElement nu (u n) (hu n)))) ∧
    Tendsto (fun n=>B (coreElement nu (u n) (hu n)) (coreElement nu (u n) (hu n)))
      atTop (𝓝 (B X X)) :=
  ⟨fun n=>hB (u n) (hu n),diagonal_tendsto B _ X hlim⟩

end KWA2CompletedQuadratic
