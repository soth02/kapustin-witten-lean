import A3SmoothEnergyRepresentative
import A3EnergyCarrier
import A3NormIntegrals

noncomputable section
namespace KWA3SmoothCoreTools
open KWTargetPerturbation KWTargetEnergy KWRegularityImports KWA2CoreSobolev
open KWStaticKWAlgebra KWA3NormIntegrals MeasureTheory Set Filter
open KWStaticKWDerivatives (coordDeriv)
open scoped ContDiff Topology

theorem halfSpace_open : IsOpen (halfSpace : Set Point) :=
  isOpen_lt continuous_const (continuous_apply 3)

theorem coefficient_smooth (u : Correction) (hu : SmoothCorrection u) (a : Slot) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun p => coefficient u p a) halfSpace := by
  by_cases ha : a.1=0
  · simpa [coefficient,ha] using (contDiffOn_pi.mp ((contDiffOn_pi.mp hu.fst) a.2.1)) a.2.2
  · simpa [coefficient,ha] using (contDiffOn_pi.mp ((contDiffOn_pi.mp hu.snd) a.2.1)) a.2.2

theorem smooth_sub (u v : Correction) (hu : SmoothCorrection u) (hv : SmoothCorrection v) :
    SmoothCorrection (u-v) := hu.sub hv

theorem coefficient_sub (u v : Correction) (p : Point) (a : Slot) :
    coefficient (u-v) p a=coefficient u p a-coefficient v p a := by
  simp only [coefficient]
  split <;> rfl

theorem coordDeriv_eq_fderiv_at (f : Point → ℝ) (p : Point) (i : Fin 4)
    (hf : DifferentiableAt ℝ f p) :
    coordDeriv f p i=fderiv ℝ f p (coordinateVector i) := by
  have hl : HasDerivAt (fun t : ℝ => Function.update p i t) (coordinateVector i) (p i) := by
    apply hasDerivAt_pi.mpr
    intro j
    by_cases hj : j=i
    · subst j; simpa [coordinateVector] using hasDerivAt_id (p i)
    · simpa [coordinateVector,Function.update_of_ne hj,Pi.single_eq_of_ne hj] using
        hasDerivAt_const (p i) (p j)
  exact (hf.hasFDerivAt.comp_hasDerivAt_of_eq (p i) hl (by simp)).deriv

/-- Actual unweighted jet subtraction needs only smoothness on the physical
open half-space, not global smoothness or compact support. -/
theorem energyJet_sub_on (u v : Correction) (hu : SmoothCorrection u)
    (hv : SmoothCorrection v) (p : Point) (hp : p ∈ halfSpace) :
    energyJet 0 (u-v) p=energyJet 0 u p-energyJet 0 v p := by
  ext idx
  rcases idx with ⟨axis,a⟩
  refine Fin.cases ?_ (fun i => ?_) axis
  · change energyJet 0 (u-v) p (0,a)=energyJet 0 u p (0,a)-energyJet 0 v p (0,a)
    simp only [energyJet_hardy,weightedCorrection_zero,coefficient_sub,sub_div]
  · change energyJet 0 (u-v) p (i.succ,a)=energyJet 0 u p (i.succ,a)-energyJet 0 v p (i.succ,a)
    simp only [energyJet_derivative,weightedCorrection_zero]
    have hf := ((coefficient_smooth u hu a).differentiableOn (by simp) p hp).differentiableAt
      (halfSpace_open.mem_nhds hp)
    have hg := ((coefficient_smooth v hv a).differentiableOn (by simp) p hp).differentiableAt
      (halfSpace_open.mem_nhds hp)
    have he : (fun q => coefficient (u-v) q a)=
        (fun q => coefficient u q a)-(fun q => coefficient v q a) :=
      funext (fun q => coefficient_sub u v q a)
    rw [he]
    change coordDeriv (fun q => coefficient u q a-coefficient v q a) p i= _
    rw [coordDeriv_eq_fderiv_at _ p i (hf.sub hg),
      coordDeriv_eq_fderiv_at _ p i hf,coordDeriv_eq_fderiv_at _ p i hg,fderiv_sub hf hg]
    rfl

/-- Multiplication by a genuine smooth compact interior scalar cutoff
produces a globally smooth actual core field, even if the original total
field is smooth only on H. The cutoff is zero near every point outside H. -/
theorem scalar_cutoff_core (c : Point → ℝ) (u : Correction)
    (hc : ContDiff ℝ (∞ : WithTop ℕ∞) c) (hcompact : HasCompactSupport c)
    (hH : tsupport c ⊆ halfSpace) (hu : SmoothCorrection u) :
    Core ((fun p => c p • u.1 p),(fun p => c p • u.2 p)) := by
  have he : correctionValue ((fun p => c p • u.1 p),(fun p => c p • u.2 p))=
      (fun p => c p • correctionValue u p) := rfl
  have ht := tsupport_smul_subset_left c (correctionValue u)
  unfold Core
  rw [he]
  refine ⟨?_,hcompact.of_isClosed_subset (isClosed_tsupport _) ht,ht.trans hH⟩
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases hp : p ∈ tsupport c
  · exact hc.contDiffAt.smul ((hu p (hH hp)).contDiffAt (halfSpace_open.mem_nhds (hH hp)))
  · apply contDiffAt_const.congr_of_eventuallyEq
    filter_upwards [not_mem_tsupport_iff_eventuallyEq.mp hp] with q hq
    change c q = 0 at hq
    change c q • correctionValue u q = 0
    rw [hq,zero_smul]

end KWA3SmoothCoreTools
