import Input3RawBaseSolution
import Input3SlabSlotSelection
open KWTargetPerturbation KWXprimeU1 KWFmu370 KWOneSided419 KWFprime255
open Input3PhysicalKernel Input3Shell Input3OneSidedAction Input3FiniteForcing MeasureTheory Set Filter
open Input3OriginalProjectors (Q)
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Input3OneSidedRaw

theorem continuous_weight (μ : ℝ) : ContinuousOn (weight μ) KWMW272.Slab := by
  intro p hp
  have he : ContinuousAt (fun y : ℝ => y^μ) (rS1 (p 3)) :=
    (Real.hasDerivAt_rpow_const (p:=μ) (Or.inl (rS1_pos hp.1).ne')).continuousAt
  exact (he.comp (f:=fun p : Point => rS1 (p 3)) ((rS1_contDiff (n:=1)).continuous.comp (continuous_apply 3)).continuousAt).continuousWithinAt

theorem normalize_locally {μ : ℝ} {u : ℕ → Point → St} {b : Point → St}
    (h : TendstoLocallyUniformlyOn (fun n p => (weight μ p)⁻¹ • u n p) b atTop KWMW272.Slab) :
    TendstoLocallyUniformlyOn u (fun p => weight μ p • b p) atTop KWMW272.Slab := by
  rw [Metric.tendstoLocallyUniformlyOn_iff] at h ⊢
  intro ε hε x hx
  let K := weight μ x+1
  have hK : 0<K := by dsimp [K]; linarith [weight_pos μ hx]
  obtain ⟨V,hV,hv⟩ := h (ε/K) (div_pos hε hK) x hx
  have hW : ∀ᶠ p in nhdsWithin x KWMW272.Slab, weight μ p<K :=
    ((continuous_weight μ x hx).tendsto).eventually (eventually_lt_nhds (by dsimp [K];linarith))
  refine ⟨V∩{p | weight μ p<K}∩KWMW272.Slab,inter_mem (inter_mem hV hW) self_mem_nhdsWithin,?_⟩
  filter_upwards [hv] with n hn p hp
  obtain ⟨⟨hV',hc⟩,hsl⟩ := hp
  have he := hn p hV'
  rw [dist_eq_norm] at he ⊢
  have hpos := weight_pos μ hsl
  rw [show weight μ p • b p-u n p=weight μ p • (b p-(weight μ p)⁻¹ • u n p) by rw [smul_sub,smul_inv_smul₀ hpos.ne'],
    norm_smul,Real.norm_eq_abs,abs_of_pos hpos]
  exact ((mul_le_mul_of_nonneg_right (le_of_lt hc) (norm_nonneg _)).trans_lt (mul_lt_mul_of_pos_left he hK)).trans_eq (by field_simp)

theorem norm_field_periodic (μ : ℝ) {u : Point → St} (h : KWGraph545.PeriodicInterior 0 u) :
    KWGraph545.PeriodicInterior 0 (fun p => (weight μ p)⁻¹ • u p) := by
  intro p hp j
  have hn : (3:Fin 4) ≠ j.castSucc := Ne.symm (Fin.castSucc_ne_last j)
  simp only [weight,Pi.add_apply,Pi.single_eq_of_ne hn,add_zero,h p hp j]

theorem weight_trace_iff (μ : ℝ) (u : Point → St) :
    TraceBC (fun p => weight μ p • u p) ↔ TraceBC u := by
  have he (x : Fin 3 → ℝ) : (fun y => KWXprimeU0.PiPlus (weight μ (KWXprimeU1.atHeight x y) • u (KWXprimeU1.atHeight x y))) =ᶠ[nhdsWithin 4 (Ioo 0 4)]
      (fun y => KWXprimeU0.PiPlus (u (KWXprimeU1.atHeight x y))) := by
    filter_upwards [nhdsWithin_le_nhds (eventually_gt_nhds (by norm_num : (2:ℝ)<4))] with y hy
    have h3 : KWXprimeU1.atHeight x y 3=y := by rw [←Input3PairedImage.atHeight_eq,pt_height]
    rw [weight,h3,rS1_hi hy.le,Real.one_rpow,one_smul]
  constructor
  · intro h x;exact (h x).congr' (he x)
  · intro h x;exact (h x).congr' (he x).symm

theorem slab_weighted_limit (μ : ℝ) (u : ℕ → Point → St) (M : ℝ) (hM : 0≤M)
    (hC : ∀ n, ContDiffOn ℝ 1 (u n) KWMW272.Slab) (hP : ∀ n, KWGraph545.PeriodicInterior 0 (u n))
    (hT : ∀ n,TraceBC (u n))
    (hb : ∀ n i, RhoBound M (fun p => (weight μ p)⁻¹ • fieldSlots (u n) i p)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ U : Point → St, ContDiffOn ℝ 1 U KWMW272.Slab ∧
      KWGraph545.PeriodicInterior 0 U ∧ TraceBC U ∧ ∀ i p, p∈KWMW272.Slab →
      Tendsto (fun n => fieldSlots (u (σ n)) i p) atTop (nhds (fieldSlots U i p)) := by
  let w := fun n i (p : Point) => (weight μ p)⁻¹ • fieldSlots (u n) i p
  have hc (n : ℕ) (i : Fin 5) : ContinuousOn (w n i) KWMW272.Slab := by
    apply ((continuous_weight μ).inv₀ (fun p hp => (weight_pos μ hp).ne')).smul
    refine Fin.cases (hC n).continuousOn (fun j => ?_) i
    exact MWLitXprimeSlabUniformCauchy763.RhoD_continuousOn (hC n) j
  have hp (n : ℕ) (i : Fin 5) : KWGraph545.PeriodicInterior 0 (w n i) :=
    norm_field_periodic μ (Fin.cases (hP n) (fun j => MWLitXprimeSlabUniformCauchy763.periodicInterior_RhoD (hP n) j) i)
  obtain ⟨b,σ,hσ,H⟩ := slot_selection w M hM hc hp hb
  let Z := fun (i : Fin 5) p => weight μ p • extendSlot b i p
  let U := Z 0
  have hall (i : Fin 5) : TendstoLocallyUniformlyOn (fun n => fieldSlots (u (σ n)) i) (Z i) atTop KWMW272.Slab :=
    normalize_locally (slot_local H i)
  have hval : ∀ p∈KWMW272.Slab, Tendsto (fun n => u (σ n) p) atTop (nhds (U p)) :=
    fun p hp => (hall 0).tendsto_at hp
  have hgrad := fun j : Fin 4 => hall j.succ
  have hd := slab_contDiffOn_limit (fun n => hC (σ n)) hval hgrad
  have he := slab_RhoD_eqOn (fun n => hC (σ n)) hval hgrad
  have htr (n : ℕ) : TraceBC (w (σ n) 0) := by
    intro x
    apply (hT (σ n) x).congr'
    filter_upwards [nhdsWithin_le_nhds (eventually_gt_nhds (by norm_num : (2:ℝ)<4))] with y hy
    have h3 : KWXprimeU1.atHeight x y 3=y := by rw [←Input3PairedImage.atHeight_eq,pt_height]
    simp only [w,weight,h3,rS1_hi hy.le,Real.one_rpow,inv_one,one_smul,fieldSlots,Fin.cons_zero]
  have hlim (p : Point) (hp : p∈KWMW272.Slab) : Tendsto (fun n => w (σ n) 0 p) atTop (nhds (extendSlot b 0 p)) :=
    (slot_local H 0).tendsto_at hp
  have ht := trace_of_pointwise hM (fun n => hc (σ n) 0) (fun n => hp (σ n) 0) (fun n => hb (σ n) 0) htr hlim
  refine ⟨σ,hσ,U,hd,periodic_of_limit (fun n => hP (σ n)) hval,(weight_trace_iff μ _).mpr ht,?_⟩
  intro i p hsl
  have ez : fieldSlots U i p=Z i p := Fin.cases (motive:=fun j => fieldSlots U j p=Z j p)
    rfl (fun j => he j hsl) i
  rw [ez];exact (hall i).tendsto_at hsl

end Input3OneSidedRaw