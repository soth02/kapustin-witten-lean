import Input3PeriodSlotBounds
import Input3AllPeriodPhysicalOperator
open Set KWTargetPerturbation KWMW268 KWMW272 KWGraph545 KWFmu370 KWL0321
open Input3Period
open Input3AllPeriodRealization (raw T_raw lift_raw)
open Input3FiniteForcing (fieldSlots)
open MWLitLprimePhysicalLinearMap772 (lphysSlab)
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Input3WeightedRawDescent

def normalizedSlot (μ : ℝ) (U : Point→St) (i : Fin 5) (p : Point) := (p 3)^(-μ) • fieldSlots U i p

def Bounds (k : ℕ) (μ : ℝ) (U : Point→St) : Prop :=
  ∀ i : Fin 5, ∃ C : ℝ, 0≤C ∧ RhoBound k C (normalizedSlot μ U i)

theorem common {k : ℕ} {μ : ℝ} {U : Point→St} (h : Bounds k μ U) :
    ∃ M : ℝ, 0≤M ∧ ∀ i, RhoBound k M (normalizedSlot μ U i) := by
  choose C hc H using h
  exact ⟨∑ i,C i,Finset.sum_nonneg (fun i _ => hc i),fun i => Input3PeriodCompact.rho_mono
    (Finset.single_le_sum (fun j _ => hc j) (Finset.mem_univ i)) (H i)⟩

def mask (k : ℕ) (f : Point→St) (m : MPt k) : KWAlignedAugmentedSource.Value :=
  if chart k m∈Q0box k then unpack (f (chart k m)) else 0

theorem raw_operator (k : ℕ) (U : Point→St) (h : ContDiffOn ℝ 1 U Slab) :
    PhysLm0 k (raw k U)=mask k (lphysSlab U) := by
  have hd := (h.differentiableOn le_rfl).mono (show Q0box k ⊆ Slab from fun _ hp => hp.2)
  have hD : raw k U∈DomT k := hd.congr (T_raw k U)
  funext m
  change PhysLm pstdLin k (raw k U) m=_
  rw [PhysLm_eq pstdLin k hD]
  change (if chart k m∈Q0box k then Pstd (corrOf (T268 k (raw k U))) (chart k m) else 0)=_
  unfold mask
  split_ifs with hm
  · have he := Input3AllPeriodSeparation.cartesian_congr (T_raw k U) hm
    exact (Input3RawSymbol.physical_eq _ ((hD _ hm).differentiableAt ((Q0box_open k).mem_nhds hm))).trans
      (congrArg unpack he)
  · rfl

end Input3WeightedRawDescent
