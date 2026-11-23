import Input3PeriodForcingTransport
import Input3BoundedSlabLimit
import Input3PeriodPhysicalClass
open Set Filter KWTargetPerturbation KWMW268 KWFmu370 KWGraph545
open Input3Period Input3PeriodApprox
open KWXprimeU1 (RhoD TraceBC)
open Input3FiniteForcing (fieldSlots)
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Input3PeriodCompact

theorem slots_eq {k : ℕ} {u v : Point → St} (h : EqOn u v (Q0box k)) (j : Fin 5) :
    EqOn (fieldSlots u j) (fieldSlots v j) (Q0box k) := by
  refine Fin.cases h (fun i => ?_) j
  intro p hp
  have eq := eventuallyEq_of_mem ((KWL0321.Q0box_open k).mem_nhds hp) h
  change p 3 • fderiv ℝ u p _=p 3 • fderiv ℝ v p _
  rw [eq.fderiv_eq]

theorem rho_mono {k : ℕ} {A B : ℝ} {u : Point→St} (h : A≤B) (ha : RhoBound k A u) : RhoBound k B u :=
  ⟨fun p hp => (ha.1 p hp).trans h, fun p hp q hq hd => (ha.2 p hp q hq hd).trans
    (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (div_nonneg dist_nonneg hp.2.1.le) _))⟩

theorem slots_bound {k : ℕ} (x : X k) {M : ℝ} (hm : Nx k x≤M) (j : Fin 5) :
    RhoBound k M (fieldSlots (xRep x) j) := by
  obtain ⟨C,hC,hU,hD⟩ := chart_bounds k x
  obtain ⟨_,_,he,_⟩ := xRep_spec x
  have hs (i : Fin 5) : RhoBound k C (fieldSlots (Xchart k x) i) := Fin.cases hU hD i
  have hn (i : Fin 5) := (NN_dominates hC (hs i)).1
  have heq : (∑ i : Fin 5, NN k (fieldSlots (Xchart k x) i))=Nx k x := by
    rw [Fin.sum_univ_succ];rfl
  have hb := (Finset.single_le_sum (f:=fun i => NN k (fieldSlots (Xchart k x) i)) (fun i _ => hn i)
    (Finset.mem_univ j)).trans (heq.le.trans hm)
  exact RhoBound_congr (slots_eq he j).symm (rho_mono hb (rho_NN hC (hs j)))

theorem slots_periodic {k : ℕ} {u : Point→St} (h : PeriodicInterior k u) (j : Fin 5) :
    PeriodicInterior k (fieldSlots u j) := by
  refine Fin.cases h (fun i => ?_) j
  intro p hp e
  let v : Point := Pi.single e.castSucc (2*a k)
  have ht : v 3=0 := Pi.single_eq_of_ne (Fin.castSucc_ne_last e).symm _
  have hd := MWLitLprimePhysicalLinearMap772.fderiv_translate_slab (v:=v) (fun z hz => h z hz e) hp
  change (p+v) 3 • fderiv ℝ u (p+v) _=p 3 • fderiv ℝ u p _
  rw [hd,Pi.add_apply,ht,add_zero]

theorem slots_cont {u : Point→St} (h : ContDiffOn ℝ 1 u KWMW272.Slab) (i : Fin 5) :
    ContinuousOn (fieldSlots u i) KWMW272.Slab :=
  Fin.cases h.continuousOn (fun j => MWLitXprimeSlabUniformCauchy763.RhoD_continuousOn h j) i

theorem trace_dilate {k l : ℕ} {u : Point→St} (h : TraceBC u) : TraceBC (u ∘ dilate k l) := by
  intro x
  have eq (y : ℝ) : dilate k l (KWXprimeU1.atHeight x y)=KWXprimeU1.atHeight (ratio k l • x) y := by
    simp only [←Input3PairedImage.atHeight_eq,Input3PeriodApprox.dilation_pt]
  simpa only [Function.comp_apply,eq] using h (ratio k l • x)

end Input3PeriodCompact
