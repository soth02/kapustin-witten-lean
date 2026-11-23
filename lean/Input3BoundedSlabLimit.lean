import Input3SlabSlotSelection
import Input3OriginalSlotBounds
import Input3LocalDerivativeSlots
import Input3LocalTrace

open Set Filter KWTargetPerturbation KWXprimeU1 KWFmu370
open Input3OriginalProjectors (Q)
open MWLitXprimeUniformSlotLimit755 (slots)
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Input3FiniteForcing

def extendSlot (b : C(Slab,Fin 5 → St)) (j : Fin 5) (p : Point) : St := by
  classical
  exact if hp : p∈Slab then b ⟨p,hp⟩ j else 0

theorem extended_at (b : C(Slab,Fin 5 → St)) (j : Fin 5) (p : Slab) : extendSlot b j p = b p j := by
  simp only [extendSlot,dif_pos p.property]

theorem slot_local {a : ℕ → Fin 5 → Point → St} {b : C(Slab,Fin 5 → St)}
    (hh : TendstoLocallyUniformly (fun n (p:Slab) j => a n j p) b atTop) (j : Fin 5) :
    TendstoLocallyUniformlyOn (fun n p => a n j p) (extendSlot b j) atTop Slab := by
  rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
  apply Metric.tendstoLocallyUniformly_iff.mpr
  intro ε hε p
  obtain ⟨T,hT,h⟩ := Metric.tendstoLocallyUniformly_iff.mp hh ε hε p
  refine ⟨T,hT,?_⟩
  filter_upwards [h] with n hn x hx
  change dist (extendSlot b j x) (a n j x) < ε
  rw [extended_at]
  exact (dist_le_pi_dist (b x) (fun i => a n i x) j).trans_lt (hn x hx)

theorem periodic_of_limit {u : ℕ → Point → St} {U : Point → St}
    (hp : ∀ n, KWGraph545.PeriodicInterior 0 (u n))
    (h : ∀ p∈Slab,Tendsto (fun n => u n p) atTop (𝓝 (U p))) : KWGraph545.PeriodicInterior 0 U := by
  intro p hps j
  let v : Point := Pi.single j.castSucc (2*KWMW268.a 0)
  have h3 : v 3=0 := Pi.single_eq_of_ne (Fin.castSucc_ne_last j).symm _
  have hv : p+v∈Slab := by
    change 0<(p+v) 3 ∧ (p+v) 3<4
    simpa only [Pi.add_apply,h3,add_zero] using hps
  exact tendsto_nhds_unique (h _ hv) ((h p hps).congr (fun n => (hp n p hps j).symm))

theorem slab_limit (q : ℕ → Xprime) (M : ℝ) (hN : ∀ n, ‖q n‖≤M) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ U : Point → St, ContDiffOn ℝ 1 U Slab ∧
      KWGraph545.PeriodicInterior 0 U ∧ TraceBC U ∧
      ∀ j p, p∈Q → Tendsto (fun n => slots (q (σ n)) j p) atTop (𝓝 (fieldSlots U j p)) := by
  choose u hc hp he ht h using fun n => witness_data (q n) M (hN n)
  have hM := (norm_nonneg (q 0)).trans (hN 0)
  obtain ⟨b,σ,hσ,hh⟩ := slot_selection (fun n => fieldSlots (u n)) M hM
    (fun n j => (h n j).1) (fun n j => (h n j).2.1) (fun n j => (h n j).2.2)
  let U := extendSlot b 0
  let g (i : Fin 4) := extendSlot b i.succ
  have hv : ∀ p∈Slab, Tendsto (fun n => u (σ n) p) atTop (𝓝 (U p)) := by
    intro p hps
    simpa only [fieldSlots,Fin.cons_zero] using (slot_local hh 0).tendsto_at hps
  have hd (i : Fin 4) : TendstoLocallyUniformlyOn (fun n => RhoD (u (σ n)) i) (g i) atTop Slab := by
    simpa only [g,fieldSlots,Fin.cons_succ] using slot_local hh i.succ
  have hreg := slab_contDiffOn_limit (fun n => hc (σ n)) hv hd
  have hder := slab_RhoD_eqOn (fun n => hc (σ n)) hv hd
  have htr := trace_of_pointwise hM (fun n => (hc (σ n)).continuousOn) (fun n => hp (σ n))
    (fun n => by simpa only [fieldSlots,Fin.cons_zero] using (h (σ n) 0).2.2) (fun n => ht (σ n)) hv
  refine ⟨σ,hσ,U,hreg,periodic_of_limit (fun n => hp (σ n)) hv,htr,?_⟩
  intro j p hps
  have hx := Q_sub_slab hps
  have hL : fieldSlots U j p=extendSlot b j p := by
    refine Fin.cases ?_ (fun i => ?_) j
    · rfl
    · exact hder i hx
  rw [hL]
  exact ((slot_local hh j).tendsto_at hx).congr (fun n => fieldSlots_chart _ (he (σ n)) j hps)

end Input3FiniteForcing
