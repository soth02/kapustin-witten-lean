import A3PhysicalEnergyJets
import A3PhysicalEnergyGeometry

set_option autoImplicit false
noncomputable section
namespace KWA3PhysicalEnergyBound
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWTargetEnergy
open KWRegularityImports KWA1PullbackJets KWAlignedAugmentedSource KWA1Operator
open KWA3NormIntegrals KWA3PhysicalEnergyJets KWA3PhysicalEnergyGeometry
open KWA3WeakCoordinateMeasure KWA3UniformGeometryMeasure KWA3PhysicalRoundtrip
open KWA3WeightedDomainEntry MeasureTheory Set
open scoped ContDiff ENNReal
local instance : NormedAddCommGroup (Matrix (Fin 4) (Fin 4) ℝ) := Matrix.normedAddCommGroup
local instance : NormedSpace ℝ (Matrix (Fin 4) (Fin 4) ℝ) := Matrix.normedSpace

theorem inverse_density_bound (d : Data) (s : Amplitude) (hg : ValidGeometry d s)
    (u : Correction) (hu : SmoothCorrection u) (p : Point) (hp : p∈halfSpace)
    (hK : ‖jacobian (Function.invFun (alignment d s)) p‖≤2)
    (hD : ‖p 3 • jacobianJet (Function.invFun (alignment d s)) p‖≤1) :
    KWTargetEnergy.density (inverseCorrection d s u) p ≤
      554880*KWTargetEnergy.density u (Function.invFun (alignment d s) p) := by
  have ho : IsOpen halfSpace := isOpen_lt continuous_const (continuous_apply 3)
  have hq := inverse_maps_halfSpace d s hg hp
  have hu' := (hu.contDiffAt (ho.mem_nhds hq)).differentiableAt (by simp)
  have he := energyJet_pullback (Function.invFun (alignment d s)) hg.2.2.2.2.2.1
    u p hp (inverse_alignment_height d s hg.2.1.surjective p) hu'
  have hb := pullJet_norm_sq_bound _ _ hK hD
    (energyJet 0 u (Function.invFun (alignment d s) p))
  rw [←he] at hb
  simpa only [energyJet_norm_sq,weightedCorrection_zero,inverseCorrection] using hb

theorem inverse_energySquared_bound (d : Data) (s : Amplitude) (hg : ValidGeometry d s)
    (D : ℝ)
    (hb : ∀p∈halfSpace,
      ‖jacobian (Function.invFun (alignment d s)) p‖≤2 ∧
      ‖p 3 • jacobianJet (Function.invFun (alignment d s)) p‖≤1 ∧
      |(fderiv ℝ (alignment d s) p).det|≤D)
    (u : Correction) (hu : SmoothCorrection u) :
    energySquared (inverseCorrection d s u) ≤ ENNReal.ofReal (554880*D)*energySquared u := by
  have ho : IsOpen halfSpace := isOpen_lt continuous_const (continuous_apply 3)
  calc
    _ ≤ ∫⁻p,ENNReal.ofReal (554880*KWTargetEnergy.density u
        (Function.invFun (alignment d s) p)) ∂halfSpaceMeasure := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem ho.measurableSet] with p hp
      exact ENNReal.ofReal_le_ofReal
        (inverse_density_bound d s hg u hu p hp (hb p hp).1 (hb p hp).2.1)
    _ = ENNReal.ofReal 554880 * ∫⁻p,ENNReal.ofReal (KWTargetEnergy.density u
        (Function.invFun (alignment d s) p)) ∂halfSpaceMeasure := by
      simp_rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤554880)]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal 554880*(ENNReal.ofReal D*energySquared u) := by
      exact mul_le_mul_left' (inverse_integral_bound d s hg D (fun p hp=>(hb p hp).2.2)
        (fun p=>ENNReal.ofReal (KWTargetEnergy.density u p))) _
    _ = _ := by rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤554880),mul_assoc]

/-- One bound before all amplitudes and smooth corrections, on the literal
physical energy. No PDE, compact support or completion hypothesis occurs. -/
theorem small_physical_energy_bound (d : Data) (hd : ValidData d) :
    ∃C : ℝ,0≤C ∧ ∃rho : ℝ,0<rho ∧ ∀s : Amplitude,amplitudeSize s<rho →
      ∀v : Correction,SmoothCorrection v →
        energySquared v≤ENNReal.ofReal C*energySquared (alignedCorrection d s v) := by
  obtain ⟨D,hD,rho,hrho,hb⟩ := small_inverse_energy_coefficients d hd
  refine ⟨554880*D,mul_nonneg (by norm_num) hD,rho,hrho,?_⟩
  intro s hs v hv
  obtain ⟨hg,hh⟩ := hb s hs
  have ha := KWA3AlignedPullbackSmooth.aligned_smooth d s hg v hv
  have he := inverse_energySquared_bound d s hg D hh (alignedCorrection d s v) ha
  simpa only [inverse_after_aligned d s hg v] using he

/-- The physical finite-energy input needed by084 follows from the target's
aligned finite energy, with one geometry radius chosen first. -/
theorem small_physical_finiteEnergy (d : Data) (hd : ValidData d) :
    ∃rho : ℝ,0<rho ∧ ∀s : Amplitude,amplitudeSize s<rho →
      ∀v : Correction,SmoothCorrection v → FiniteEnergy (alignedCorrection d s v) →
        FiniteEnergy v := by
  obtain ⟨C,_,rho,hrho,hb⟩ := small_physical_energy_bound d hd
  refine ⟨rho,hrho,?_⟩
  intro s hs v hv hE
  have he : energySquared v<⊤ :=
    (hb s hs v hv).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (energySquared_finite _ hE))
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) he.ne

end KWA3PhysicalEnergyBound
