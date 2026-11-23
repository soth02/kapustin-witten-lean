import CoreEnergyFinite
import A1PullbackJets
import Mathlib.Topology.Algebra.Module.Basic
noncomputable section
set_option maxHeartbeats 800000
namespace KWA3CoreLinear
open KWTargetPerturbation KWTargetEnergy KWA2CoreSobolev KWA2WeightedCore
open KWRegularityImports KWCoreEnergyFinite KWStaticKWAlgebra MeasureTheory Set Filter
open KWStaticKWDerivatives (coordDeriv)
open scoped ContDiff ENNReal Topology

theorem core_add (v w : Correction) (hv : Core v) (hw : Core w) : Core (v+w) := by
  have he : correctionValue (v+w)=correctionValue v+correctionValue w := rfl
  unfold Core
  rw [he]
  have ht : tsupport (correctionValue v+correctionValue w) ⊆
      tsupport (correctionValue v) ∪ tsupport (correctionValue w) := tsupport_add
  refine ⟨hv.1.add hw.1,?_,ht.trans (union_subset hv.2.2 hw.2.2)⟩
  exact (hv.2.1.union hw.2.1).of_isClosed_subset (isClosed_tsupport _) ht

theorem core_smul (c : ℝ) (v : Correction) (hv : Core v) : Core (c • v) := by
  have he : correctionValue (c • v)=c • correctionValue v := rfl
  unfold Core
  rw [he]
  have ht : tsupport (c • correctionValue v) ⊆ tsupport (correctionValue v) := by
    apply closure_mono
    intro p hp hz
    apply hp
    change c • correctionValue v p=0
    rw [hz,smul_zero]
  exact ⟨hv.1.const_smul c,hv.2.1.of_isClosed_subset (isClosed_tsupport _) ht,ht.trans hv.2.2⟩

private theorem coefficient_smooth (v : Correction) (hv : Core v) (i : Slot) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun p=>coefficient v p i) := by
  by_cases hi : i.1=0
  · simpa [coefficient,hi] using (contDiff_pi.mp ((contDiff_pi.mp hv.1.fst) i.2.1)) i.2.2
  · simpa [coefficient,hi] using (contDiff_pi.mp ((contDiff_pi.mp hv.1.snd) i.2.1)) i.2.2

private theorem coord_eq_fderiv (f : Point→ℝ) (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (p : Point) (axis : Fin 4) : coordDeriv f p axis=fderiv ℝ f p (coordinateVector axis) := by
  have hl : HasDerivAt (fun t : ℝ=>Function.update p axis t) (coordinateVector axis) (p axis) := by
    simpa [coordinateVector] using hasDerivAt_update p axis (p axis)
  exact ((hf.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq
    (p axis) hl (by simp)).deriv

private theorem weighted_add (nu : ℝ) (v w : Correction) :
    weightedCorrection nu (v+w)=weightedCorrection nu v+weightedCorrection nu w := by
  ext p i k <;> simp [weightedCorrection,mul_add]
private theorem weighted_smul (nu c : ℝ) (v : Correction) :
    weightedCorrection nu (c • v)=c • weightedCorrection nu v := by
  ext p i k <;> simp [weightedCorrection,mul_left_comm]
private theorem coefficient_add (v w : Correction) (p : Point) (i : Slot) :
    coefficient (v+w) p i=coefficient v p i+coefficient w p i := by
  simp only [coefficient]; split <;> rfl
private theorem coefficient_smul (c : ℝ) (v : Correction) (p : Point) (i : Slot) :
    coefficient (c • v) p i=c*coefficient v p i := by
  simp only [coefficient]; split <;> rfl

theorem energyJet_add (nu : ℝ) (v w : Correction) (hv : Core v) (hw : Core w) (p : Point) :
    energyJet nu (v+w) p=energyJet nu v p+energyJet nu w p := by
  ext idx
  rcases idx with ⟨a,i⟩
  refine Fin.cases ?_ (fun axis=>?_) a
  · change energyJet nu (v+w) p (0,i)=energyJet nu v p (0,i)+energyJet nu w p (0,i)
    simp only [energyJet_hardy,weighted_add,coefficient_add,add_div]
  · change energyJet nu (v+w) p (axis.succ,i)=energyJet nu v p (axis.succ,i)+energyJet nu w p (axis.succ,i)
    rw [energyJet_derivative,energyJet_derivative,energyJet_derivative]
    have ha := coefficient_smooth _ (core_weighted nu v hv) i
    have hb := coefficient_smooth _ (core_weighted nu w hw) i
    have hab := coefficient_smooth _ (core_weighted nu (v+w) (core_add v w hv hw)) i
    rw [coord_eq_fderiv _ hab,coord_eq_fderiv _ ha,coord_eq_fderiv _ hb]
    have he : (fun q=>coefficient (weightedCorrection nu (v+w)) q i)=
      (fun q=>coefficient (weightedCorrection nu v) q i)+
      (fun q=>coefficient (weightedCorrection nu w) q i) := by
      funext q; simp [weighted_add,coefficient_add]
    rw [he]
    have hd := ((ha.differentiable (by simp) p).hasFDerivAt.add
      (hb.differentiable (by simp) p).hasFDerivAt).fderiv
    change fderiv ℝ ((fun q=>coefficient (weightedCorrection nu v) q i)+
      (fun q=>coefficient (weightedCorrection nu w) q i)) p = _ at hd
    rw [hd]
    rfl

theorem energyJet_smul (nu c : ℝ) (v : Correction) (hv : Core v) (p : Point) :
    energyJet nu (c • v) p=c • energyJet nu v p := by
  ext idx
  rcases idx with ⟨a,i⟩
  refine Fin.cases ?_ (fun axis=>?_) a
  · change energyJet nu (c • v) p (0,i)=c*energyJet nu v p (0,i)
    simp only [energyJet_hardy,weighted_smul,coefficient_smul,mul_div_assoc]
  · change energyJet nu (c • v) p (axis.succ,i)=c*energyJet nu v p (axis.succ,i)
    rw [energyJet_derivative,energyJet_derivative]
    have ha := coefficient_smooth _ (core_weighted nu v hv) i
    have hab := coefficient_smooth _ (core_weighted nu (c • v) (core_smul c v hv)) i
    rw [coord_eq_fderiv _ hab,coord_eq_fderiv _ ha]
    have he : (fun q=>coefficient (weightedCorrection nu (c • v)) q i)=
      c • (fun q=>coefficient (weightedCorrection nu v) q i) := by
      funext q; simp [weighted_smul,coefficient_smul]
    rw [he]
    have hd := ((ha.differentiable (by simp) p).hasFDerivAt.const_smul c).fderiv
    change fderiv ℝ (c • (fun q=>coefficient (weightedCorrection nu v) q i)) p = _ at hd
    rw [hd]
    rfl


theorem representative_unique (nu : ℝ) (v : Correction) (hv : Core v) (X : JetL2)
    (hX : Represents nu v X) : X=coreRepresentative nu v hv := by
  apply Lp.ext
  exact hX.trans (coreRepresentative_represents nu v hv).symm

theorem representative_add (nu : ℝ) (v w : Correction) (hv : Core v) (hw : Core w) :
    coreRepresentative nu (v+w) (core_add v w hv hw)=
      coreRepresentative nu v hv+coreRepresentative nu w hw := by
  apply Lp.ext
  filter_upwards [coreRepresentative_represents nu (v+w) (core_add v w hv hw),
    coreRepresentative_represents nu v hv,coreRepresentative_represents nu w hw,
    Lp.coeFn_add (coreRepresentative nu v hv) (coreRepresentative nu w hw)] with p hab ha hb he
  rw [hab,he,Pi.add_apply,ha,hb,energyJet_add nu v w hv hw p]

theorem representative_smul (nu c : ℝ) (v : Correction) (hv : Core v) :
    coreRepresentative nu (c • v) (core_smul c v hv)=c • coreRepresentative nu v hv := by
  apply Lp.ext
  filter_upwards [coreRepresentative_represents nu (c • v) (core_smul c v hv),
    coreRepresentative_represents nu v hv,Lp.coeFn_smul c (coreRepresentative nu v hv)] with p hab ha he
  rw [hab,he,Pi.smul_apply,ha,energyJet_smul nu c v hv p]

end KWA3CoreLinear
