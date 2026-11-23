import Input3WeightedRawDerivative
import Input3OneSidedFieldBounds
open Set KWTargetPerturbation KWMW268 KWMW272 KWGraph545 KWFmu370 KWOneSided419 KWCut443
open Input3AllPeriodRealization (raw lift_raw)
open Input3OneSidedCut (weighted covered cut_sum scalar_product coeff_laws cut_guard)
open Input3NormTransport (CutHeightBound)
set_option autoImplicit false
noncomputable section
namespace Input3WeightedRawDescent

theorem cut {k : ℕ} {μ : ℝ} {U : Point→St} (hc : ContDiffOn ℝ 1 U Slab) (hp : PeriodicInterior k U)
    (h : Bounds k μ U) : raw k U∈HmuS1cut k μ := by
  obtain ⟨M,hM,HH⟩ := common h
  have H (i : Fin 5) : CutHeightBound k M (normalizedSlot μ U i) :=
    ⟨fun p hp _ => (HH i).1 p hp, fun p hp _ q hq _ hd => (HH i).2 p hp q hq hd⟩
  obtain ⟨A,hA,eA,dA⟩ := coeff_laws (fun y _ => smooth_value μ y)
  obtain ⟨B,hB,eB,dB⟩ := coeff_laws (fun y _ => smooth_grad μ y)
  choose D hD eD dD using fun i : Fin 4 => coeff_laws (fun y h4 => smooth_lower μ i y h4)
  let S := ∑ i : Fin 4, D i
  have hS : 0≤S := Finset.sum_nonneg (fun i _ => hD i)
  have hsi (i : Fin 4) : D i≤S := Finset.single_le_sum (fun j _ => hD j) (Finset.mem_univ i)
  let C := 4*(A+B+S)*M
  have hC : 0≤C := by dsimp [C];positivity
  refine ⟨(hc.differentiableOn le_rfl).congr (lift_raw U hp),
    fun p hh => (derivative μ U hc hh).1.differentiableWithinAt,C,hC,?_,?_⟩
  · apply cut_guard hC
    apply covered (scalar_product hA hM eA dA (H 0)) _ (fun p hh => (weighted_eq hh.1).symm)
    dsimp only [C];nlinarith only [mul_nonneg (add_nonneg hB hS) hM]
  · intro i
    apply cut_guard hC
    have hd := scalar_product hB hM eB dB (H i.succ)
    have hv := scalar_product (hD i) hM (eD i) (dD i) (H 0)
    apply covered (cut_sum hd hv) _ (fun p hh => ((derivative μ U hc hh.1).2 i).symm)
    dsimp only [C];nlinarith only [mul_nonneg hA hM,mul_le_mul_of_nonneg_right (hsi i) hM]

end Input3WeightedRawDescent
