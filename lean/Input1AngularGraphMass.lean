import Input1ConeWeakLift
import Input1SquaredMass
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter KWKerRealSourceBindCore717 KWKerRealRadialBind718
open KWISpecSourceCompletion735
open scoped ENNReal Topology
namespace Input1AngularGraphMass

private theorem core_ae (u : Core) : (fun p : Sphere => coreL2 u p) =ᵐ[area] u.val :=
  ((core_continuous u).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).coeFn_toLp

private theorem omega_ae (u : Core) : (fun p : Sphere => omegaL2 u p) =ᵐ[area] Omega u :=
  ((Omega_continuous u).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).coeFn_toLp

theorem representative_norm (u : Core) (f0 : Sphere → V) (hf : MemLp f0 2 area) :
    eLpNorm (fun p => u.val p - f0 p) 2 area = ‖coreL2 u - hf.toLp f0‖ₑ := by
  rw [Lp.enorm_def]
  apply eLpNorm_congr_ae
  filter_upwards [core_ae u, hf.coeFn_toLp, Lp.coeFn_sub (coreL2 u) (hf.toLp f0)] with p hu hf0 hp
  rw [hp]
  change _ = coreL2 u p - hf.toLp f0 p
  rw [hu,hf0]

theorem residual_norm (lambda : ℝ) (u : Core) :
    eLpNorm (fun p => Omega u p - lambda • u.val p) 2 area = ‖omegaL2 u - lambda • coreL2 u‖ₑ := by
  rw [Lp.enorm_def]
  apply eLpNorm_congr_ae
  filter_upwards [core_ae u, omega_ae u, Lp.coeFn_smul lambda (coreL2 u),
    Lp.coeFn_sub (omegaL2 u) (lambda • coreL2 u)] with p hu ho hsm hp
  rw [hp]
  change _ = omegaL2 u p - (lambda • coreL2 u) p
  rw [ho,hsm]
  change _ = Omega u p - lambda • coreL2 u p
  rw [hu]

/-- The same approximating sequence controls both the representative and the actual Xi₂ residual. -/
theorem graph_norms (lambda : ℝ) (z : SourceHS735)
    (he : sourceOmega735 z = lambda • sourceInclusion735 z)
    (f0 : Sphere → V) (hf : MemLp f0 2 area) (hc : hf.toLp f0 = sourceInclusion735 z) :
    ∃ u : ℕ → Core,
      Tendsto (fun n => eLpNorm (fun p => (u n).val p - f0 p) 2 area) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (fun p => Omega (u n) p - lambda • (u n).val p) 2 area) atTop (𝓝 0) := by
  obtain ⟨u,hu,hr⟩ := Input1ConeWeakLift.graph_approximation lambda z he
  refine ⟨u,?_,?_⟩
  · simp_rw [representative_norm _ f0 hf, hc]
    have h := hu.sub (tendsto_const_nhds (x := sourceInclusion735 z))
    simpa using h.enorm
  · simp_rw [residual_norm]
    simpa using hr.enorm

theorem graph_masses (lambda : ℝ) (z : SourceHS735)
    (he : sourceOmega735 z = lambda • sourceInclusion735 z)
    (f0 : Sphere → V) (hf : MemLp f0 2 area) (hc : hf.toLp f0 = sourceInclusion735 z) :
    ∃ u : ℕ → Core,
      Tendsto (fun n => ∫⁻ p, ‖(u n).val p - f0 p‖ₑ^2 ∂area) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫⁻ p, ‖Omega (u n) p - lambda • (u n).val p‖ₑ^2 ∂area) atTop (𝓝 0) := by
  obtain ⟨u,hu,hr⟩ := graph_norms lambda z he f0 hf hc
  exact ⟨u,(Input1SquaredMass.tendsto_iff _).mp hu,(Input1SquaredMass.tendsto_iff _).mp hr⟩

end Input1AngularGraphMass
