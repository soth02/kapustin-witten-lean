import CoreEnergyFinite

/-! Actual L2 jets of smooth finite-energy fields on the open half-space.
No compact-support, core-approximation or graph-membership premise is used.
Conversely this file makes no assertion that the representative is already
in the closure of the compact core. -/
noncomputable section
namespace KWA3SmoothEnergyRepresentative
open KWTargetPerturbation KWTargetEnergy KWRegularityImports KWCoreEnergyFinite
open KWStaticKWAlgebra MeasureTheory Set Filter
open KWStaticKWDerivatives (coordDeriv)
open scoped ContDiff ENNReal Topology

private theorem halfSpace_open : IsOpen (halfSpace:Set Point) :=
  isOpen_lt continuous_const (continuous_apply 3)

private theorem coefficient_smooth (v:Correction) (hv:SmoothCorrection v) (i:Slot) :
    ContDiffOn ℝ (∞:WithTop ℕ∞) (fun p=>coefficient v p i) halfSpace := by
  by_cases hi:i.1=0
  · simpa [coefficient,hi] using (contDiffOn_pi.mp ((contDiffOn_pi.mp hv.fst) i.2.1)) i.2.2
  · simpa [coefficient,hi] using (contDiffOn_pi.mp ((contDiffOn_pi.mp hv.snd) i.2.1)) i.2.2

private theorem coord_eq_fderiv (f:Point→ℝ) (p:Point) (axis:Fin 4)
    (hf:DifferentiableAt ℝ f p) : coordDeriv f p axis=fderiv ℝ f p (coordinateVector axis) := by
  have hl:HasDerivAt (fun t:ℝ=>Function.update p axis t) (coordinateVector axis) (p axis) := by
    apply hasDerivAt_pi.mpr
    intro j
    by_cases hj:j=axis
    · subst j; simpa [coordinateVector] using hasDerivAt_id (p axis)
    · simpa [coordinateVector,Function.update_of_ne hj,Pi.single_eq_of_ne hj] using
        hasDerivAt_const (p axis) (p j)
  exact (hf.hasFDerivAt.comp_hasDerivAt_of_eq (p axis) hl (by simp)).deriv

private theorem derivative_continuousOn (f:Point→ℝ)
    (hf:ContDiffOn ℝ (∞:WithTop ℕ∞) f halfSpace) (axis:Fin 4) :
    ContinuousOn (fun p=>coordDeriv f p axis) halfSpace := by
  have h:ContinuousOn (fun p=>fderiv ℝ f p (coordinateVector axis)) halfSpace :=
    (hf.continuousOn_fderiv_of_isOpen halfSpace_open (by simp)).clm_apply continuousOn_const
  apply h.congr
  intro p hp
  exact coord_eq_fderiv f p axis
    ((hf.differentiableOn (by simp) p hp).differentiableAt (halfSpace_open.mem_nhds hp))

theorem energyJet_continuousOn (nu:ℝ) (v:Correction) (hv:SmoothCorrection v) :
    ContinuousOn (energyJet nu v) halfSpace := by
  have hw:=weighted_smooth nu v hv
  apply (PiLp.continuous_equiv_symm 2 _).comp_continuousOn
  apply continuousOn_pi.mpr
  intro i
  have hf:=coefficient_smooth _ hw i.2
  by_cases hi:i.1.val=0
  · simpa [energyJet,hi] using hf.continuousOn.div (continuous_apply 3).continuousOn
      (fun p hp=>ne_of_gt hp)
  · simpa [energyJet,hi] using derivative_continuousOn _ hf ⟨i.1.val-1,by omega⟩

theorem energyJet_aestronglyMeasurable (nu:ℝ) (v:Correction) (hv:SmoothCorrection v) :
    AEStronglyMeasurable (energyJet nu v) halfSpaceMeasure :=
  (energyJet_continuousOn nu v hv).aestronglyMeasurable halfSpace_open.measurableSet

/-- Finiteness is the literal weighted target energy, and the jets are the
actual canonical derivatives; no independent integrability premise is added. -/
theorem energyJet_memLp (nu:ℝ) (v:Correction) (hv:SmoothCorrection v)
    (hfinite:weightedEnergy nu v<⊤) : MemLp (energyJet nu v) 2 halfSpaceMeasure := by
  refine ⟨energyJet_aestronglyMeasurable nu v hv,?_⟩
  rwa [energyJet_L2_energy]

theorem unweighted_energyJet_memLp (v:Correction) (hv:SmoothCorrection v)
    (hfinite:FiniteEnergy v) : MemLp (energyJet 0 v) 2 halfSpaceMeasure := by
  apply energyJet_memLp 0 v hv
  have hz:weightedCorrection 0 v=v := by
    ext p i k <;> simp [weightedCorrection,weight]
  simpa only [weightedEnergy,hz,FiniteEnergy] using hfinite

def representative (nu:ℝ) (v:Correction) (hv:SmoothCorrection v)
    (hfinite:weightedEnergy nu v<⊤) : JetL2 :=
  (energyJet_memLp nu v hv hfinite).toLp (energyJet nu v)

theorem representative_represents (nu:ℝ) (v:Correction) (hv:SmoothCorrection v)
    (hfinite:weightedEnergy nu v<⊤) : Represents nu v (representative nu v hv hfinite) :=
  (energyJet_memLp nu v hv hfinite).coeFn_toLp

theorem representative_enorm (nu:ℝ) (v:Correction) (hv:SmoothCorrection v)
    (hfinite:weightedEnergy nu v<⊤) :
    ‖representative nu v hv hfinite‖ₑ=weightedEnergy nu v := by
  rw [representative,Lp.enorm_toLp,energyJet_L2_energy]

theorem representative_norm (nu:ℝ) (v:Correction) (hv:SmoothCorrection v)
    (hfinite:weightedEnergy nu v<⊤) :
    ‖representative nu v hv hfinite‖=(weightedEnergy nu v).toReal := by
  rw [←representative_enorm nu v hv hfinite]
  exact Lp.norm_def _

end KWA3SmoothEnergyRepresentative
