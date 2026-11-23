import A2WeightedCore
import RegularityImports
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! Finiteness and actual120-slot L2 representatives for the literal compact
interior coefficient core. No integrability assumption is supplied. -/
noncomputable section
namespace KWCoreEnergyFinite
open KWTargetPerturbation KWTargetEnergy KWA2CoreSobolev KWA2WeightedCore
open KWRegularityImports KWStaticKWAlgebra MeasureTheory Set Filter
open KWStaticKWDerivatives (coordDeriv)
open scoped ContDiff ENNReal Topology

private theorem coefficient_core (v:Correction) (hv:Core v) (i:Slot) :
    ContDiff ℝ (∞:WithTop ℕ∞) (fun p=>coefficient v p i) ∧
    HasCompactSupport (fun p=>coefficient v p i) ∧
    tsupport (fun p=>coefficient v p i)⊆halfSpace := by
  have ht:tsupport (fun p=>coefficient v p i)⊆tsupport (correctionValue v) := by
    apply closure_mono
    intro p hp hz
    have ha:=congrArg (fun z:Fields×Fields=>z.1 i.2.1 i.2.2) hz
    have hb:=congrArg (fun z:Fields×Fields=>z.2 i.2.1 i.2.2) hz
    exact hp (by simpa [coefficient,correctionValue,ha,hb] using
      (show (if i.1=0 then v.1 p i.2.1 i.2.2 else v.2 p i.2.1 i.2.2)=0 from by
        split <;> assumption))
  refine ⟨?_,hv.2.1.of_isClosed_subset (isClosed_tsupport _) ht,ht.trans hv.2.2⟩
  by_cases hi:i.1=0
  · simpa [coefficient,hi] using (contDiff_pi.mp ((contDiff_pi.mp hv.1.fst) i.2.1)) i.2.2
  · simpa [coefficient,hi] using (contDiff_pi.mp ((contDiff_pi.mp hv.1.snd) i.2.1)) i.2.2

private theorem coord_eq_fderiv (f:Point→ℝ) (hf:ContDiff ℝ (∞:WithTop ℕ∞) f)
    (axis:Fin 4) :
    (fun p=>coordDeriv f p axis)=fun p=>fderiv ℝ f p (coordinateVector axis) := by
  funext p
  have hl:HasDerivAt (fun t:ℝ=>Function.update p axis t) (coordinateVector axis) (p axis) := by
    apply hasDerivAt_pi.mpr
    intro j
    by_cases hj:j=axis
    · subst j; simpa [coordinateVector] using hasDerivAt_id (p axis)
    · simpa [coordinateVector,Function.update_of_ne hj,Pi.single_eq_of_ne hj] using
        hasDerivAt_const (p axis) (p j)
  exact ((hf.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq
    (p axis) hl (by simp)).deriv

private theorem scalar_slots (f:Point→ℝ)
    (hf:ContDiff ℝ (∞:WithTop ℕ∞) f) (hc:HasCompactSupport f)
    (hH:tsupport f⊆halfSpace) :
    (Continuous (fun p=>f p/p 3) ∧ HasCompactSupport (fun p=>f p/p 3)) ∧
    ∀axis:Fin 4, Continuous (fun p=>coordDeriv f p axis) ∧
      HasCompactSupport (fun p=>coordDeriv f p axis) := by
  constructor
  · constructor
    · apply continuous_iff_continuousAt.mpr
      intro p
      by_cases hp:p∈tsupport f
      · exact hf.continuous.continuousAt.div (continuous_apply 3).continuousAt
          (ne_of_gt (hH hp))
      · have he:f=ᶠ[𝓝 p] 0:=not_mem_tsupport_iff_eventuallyEq.mp hp
        apply (continuousAt_const (y:=(0:ℝ))).congr_of_eventuallyEq
        filter_upwards [he] with q hq
        simp [hq]
    · exact hc.mono (by intro p hp hz; exact hp (by simp [hz]))
  · intro axis
    rw [coord_eq_fderiv f hf axis]
    exact ⟨(hf.continuous_fderiv (by simp)).clm_apply continuous_const,
      hc.fderiv_apply ℝ (coordinateVector axis)⟩

private theorem jet_continuous (nu:ℝ) (v:Correction) (hv:Core v) :
    Continuous (energyJet nu v) := by
  have hw:=core_weighted nu v hv
  apply (PiLp.continuous_equiv_symm 2 _).comp
  apply continuous_pi
  intro i
  obtain ⟨hf,hc,hH⟩:=coefficient_core _ hw i.2
  have hs:=scalar_slots _ hf hc hH
  by_cases hi:i.1.val=0
  · simpa [energyJet,hi] using hs.1.1
  · simpa [energyJet,hi] using (hs.2 ⟨i.1.val-1,by omega⟩).1

private theorem jet_compact (nu:ℝ) (v:Correction) (hv:Core v) :
    HasCompactSupport (energyJet nu v) := by
  have hw:=core_weighted nu v hv
  apply HasCompactSupport.intro' hw.2.1 (isClosed_tsupport _)
  intro p hp
  have he:correctionValue (weightedCorrection nu v)=ᶠ[𝓝 p] 0 :=
    not_mem_tsupport_iff_eventuallyEq.mp hp
  ext i
  obtain ⟨hf,hc,hH⟩:=coefficient_core _ hw i.2
  have hz:(fun q=>coefficient (weightedCorrection nu v) q i.2)=ᶠ[𝓝 p] 0 := by
    filter_upwards [he] with q hq
    have ha:=congrArg (fun z:Fields×Fields=>z.1 i.2.2.1 i.2.2.2) hq
    have hb:=congrArg (fun z:Fields×Fields=>z.2 i.2.2.1 i.2.2.2) hq
    simp only [coefficient]
    split <;> assumption
  have hz0:=hz.self_of_nhds
  change coefficient (weightedCorrection nu v) p i.2=0 at hz0
  change (if h:i.1.val=0 then coefficient (weightedCorrection nu v) p i.2/p 3
    else coordDeriv (fun q=>coefficient (weightedCorrection nu v) q i.2) p
      ⟨i.1.val-1,by omega⟩)=0
  by_cases hi:i.1.val=0
  · rw [dif_pos hi,hz0]; simp
  · have hd:=fderiv_of_not_mem_tsupport ℝ
      (not_mem_tsupport_iff_eventuallyEq.mpr hz)
    rw [dif_neg hi]
    rw [congrFun (coord_eq_fderiv _ hf ⟨i.1.val-1,by omega⟩) p,hd]
    rfl

/-- The literal120 weighted Hardy/derivative slots belong to L2; no
integrability premise is required on the compact interior core. -/
theorem energyJet_memLp (nu:ℝ) (v:Correction) (hv:Core v) :
    MemLp (energyJet nu v) 2 halfSpaceMeasure := by
  have h:MemLp (energyJet nu v) 2 volume:=
    (jet_continuous nu v hv).memLp_of_hasCompactSupport (jet_compact nu v hv)
  exact h.mono_measure Measure.restrict_le_self

theorem energyJet_L2_energy (nu:ℝ) (v:Correction) :
    eLpNorm (energyJet nu v) 2 halfSpaceMeasure=weightedEnergy nu v := by
  calc
    _=eLpNorm (fun p=>Real.sqrt (KWTargetEnergy.density (weightedCorrection nu v) p))
        2 halfSpaceMeasure := by
      apply eLpNorm_congr_norm_ae
      exact Filter.Eventually.of_forall (fun p=>by
        rw [Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
          ←energyJet_norm_sq,Real.sqrt_sq (norm_nonneg _)])
    _=weightedEnergy nu v := density_sqrt_L2 _

theorem weightedEnergy_finite (nu:ℝ) (v:Correction) (hv:Core v) :
    weightedEnergy nu v<⊤ := by
  rw [←energyJet_L2_energy]
  exact (energyJet_memLp nu v hv).2

theorem energy_finite (v:Correction) (hv:Core v) : energy v<⊤ := by
  have hw:weightedCorrection 0 v=v:=by
    ext p i k <;> simp [weightedCorrection,weight]
  simpa only [weightedEnergy,hw] using weightedEnergy_finite 0 v hv

/-- An actual L2 representative, rather than an existential membership flag. -/
def coreRepresentative (nu:ℝ) (v:Correction) (hv:Core v) : JetL2 :=
  (energyJet_memLp nu v hv).toLp (energyJet nu v)

theorem coreRepresentative_represents (nu:ℝ) (v:Correction) (hv:Core v) :
    Represents nu v (coreRepresentative nu v hv) :=
  (energyJet_memLp nu v hv).coeFn_toLp

theorem coreRepresentative_norm (nu:ℝ) (v:Correction) (hv:Core v) :
    ‖coreRepresentative nu v hv‖ₑ=weightedEnergy nu v := by
  rw [coreRepresentative,Lp.enorm_toLp,energyJet_L2_energy]

theorem coreRepresentative_mem_carrier (nu:ℝ) (v:Correction) (hv:Core v) :
    coreRepresentative nu v hv∈EnergyCarrier nu :=
  subset_closure ⟨v,hv,coreRepresentative_represents nu v hv⟩

end KWCoreEnergyFinite
