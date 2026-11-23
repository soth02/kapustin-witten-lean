import Input3ZeroDimg920
import MWLitFiniteRangeApplication914

open MeasureTheory Set Filter KWTargetPerturbation KWXprimeU1 Input3PhysicalKernel
open Input3SourceCutoffs Input3ImageData MWLitLprimeCLM775 MWLitLprimePhysicalLinearMap772
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Input3FiniteDimg

theorem ae_cell : ∀ᵐ p ∂sourceMeasure, p ∈ KWMW268.Q0box 0 := by
  apply (withDensity_absolutelyContinuous (volume.restrict sourceCell) _).ae_le
  have hm (j : Fin 3) : ∀ᵐ p : Point ∂volume, p j.castSucc ≠ (-3:ℝ) := by
    rw [volume_pi]
    exact Measure.ae_eval_ne (fun _ : Fin 4 => (volume : Measure ℝ)) j.castSucc (-3)
  filter_upwards [ae_restrict_mem Input3SourceBand.cell_meas,ae_restrict_of_ae (ae_all_iff.mpr hm)] with q hq hn
  refine ⟨fun j => ?_,hq.2⟩
  rw [show KWMW268.a 0 = 3 by norm_num [KWMW268.a]]
  exact ⟨lt_of_le_of_ne (hq.1 j).1 (hn j).symm,(hq.1 j).2⟩

/-- Linearity of the genuine subtracted kernel integral and the original
mass on data that agree only in the open evaluation cell. -/
theorem action_sum {ι : Type*} (S : Finset ι) (h : ι → Point → KWFmu370.St)
    {F : Point → KWFmu370.St} (he : EqOn F (fun q => ∑ n ∈ S, h n q) (KWMW268.Q0box 0))
    {p : Point} (hp : p ∈ KWMW268.Q0box 0) (i : Fin 5)
    (hint : ∀ n ∈ S, Integrable (psi i (h n) p) sourceMeasure) :
    action i F p = ∑ n ∈ S, action i (h n) p := by
  classical
  have eq : psi i F p =ᵐ[sourceMeasure] fun q => ∑ n ∈ S, psi i (h n) p q := by
    filter_upwards [ae_cell] with q hq
    simp only [psi,he hq,he hp,← Finset.sum_sub_distrib,map_sum]
  simp only [action,he hp,map_sum,integral_congr_ae eq, integral_finset_sum S hint,Finset.sum_add_distrib]

def representative (u : Xprime) : Point → KWFmu370.St := Classical.choose (LprimeLin u).property

theorem representative_spec (u : Xprime) :
    ContinuousOn (representative u) KWMW272.Slab ∧ KWGraph545.PeriodicInterior 0 (representative u) ∧
      ImageEq (representative u) u :=
  ⟨(Classical.choose_spec (LprimeLin u).property).1,
   (Classical.choose_spec (LprimeLin u).property).2.1,(Classical.choose_spec (LprimeLin u).property).2.2.1⟩

theorem raw_sum {ι : Type*} (S : Finset ι) (u : ι → Xprime) (p : Point) :
    KWFmu387.TVq 0 KWFmu370.St (1/3) 0 (LprimeLin (∑ n ∈ S, u n)).val.val p =
      ∑ n ∈ S, KWFmu387.TVq 0 KWFmu370.St (1/3) 0 (LprimeLin (u n)).val.val p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [KWFprime255.Fprime_zero_val]
  | insert j S hj ih =>
    rw [Finset.sum_insert hj,Finset.sum_insert hj,map_add,KWFprime255.Fprime_add_val,Submodule.coe_add,
      map_add,Pi.add_apply,ih]

theorem rho_sum {ι : Type*} (S : Finset ι) (u : ι → Xprime) (j : Fin 4)
    {p : Point} (hp : p ∈ KWMW268.Q0box 0) :
    RhoD (chart (∑ n ∈ S, u n)) j p = ∑ n ∈ S, RhoD (chart (u n)) j p := by
  rw [RhoD]
  have e : chart (∑ n ∈ S, u n) = fun q => ∑ n ∈ S, chart (u n) q :=
    funext (MWLitFiniteRangeApplication914.chart_sum_apply S u)
  have hd := HasFDerivAt.sum (fun n (_ : n ∈ S) => (diff_chart (u n) hp).hasFDerivAt)
  rw [e,hd.fderiv,ContinuousLinearMap.sum_apply,Finset.smul_sum]
  rfl

def RowImage (u : Xprime) (F : Point → KWFmu370.St) (p : Point) : Prop :=
  action 0 (weighted F) p = chart u p ∧ ∀ j : Fin 4, action j.succ (weighted F) p = RhoD (chart u) j p

theorem finite_sum {ι : Type*} (S : Finset ι) (u : ι → Xprime)
    (F : Point → KWFmu370.St) (he : ImageEq F (∑ n ∈ S, u n))
    {p : Point} (hp : p ∈ KWMW268.Q0box 0)
    (single : ∀ n ∈ S, RowImage (u n) (representative (u n)) p) :
    RowImage (∑ n ∈ S, u n) F p := by
  have e : EqOn (weighted F) (fun q => ∑ n ∈ S, weighted (representative (u n)) q) (KWMW268.Q0box 0) := by
    intro q hq
    rw [weighted,he hq,raw_sum]
    simp only [weighted,Finset.smul_sum,map_sum]
    exact Finset.sum_congr rfl (fun n _ => by rw [(representative_spec (u n)).2.2 hq])
  have hi (i : Fin 5) (n : ι) : Integrable (psi i (weighted (representative (u n))) p) sourceMeasure := by
    obtain ⟨hc,hp',he'⟩ := representative_spec (u n)
    obtain ⟨hc,hp',C,hC,hR⟩ := weighted_admissible hc hp' he'
    exact Input3GlobalSource.psi_integrable i _ hc hp' hC hR hp
  constructor
  · rw [action_sum S _ e hp 0 (fun n _ => hi 0 n),chart,MWLitFiniteRangeApplication914.chart_sum_apply]
    exact Finset.sum_congr rfl (fun n hn => (single n hn).1)
  · intro j
    rw [action_sum S _ e hp j.succ (fun n _ => hi j.succ n),rho_sum S u j hp]
    exact Finset.sum_congr rfl (fun n hn => (single n hn).2 j)

end Input3FiniteDimg
