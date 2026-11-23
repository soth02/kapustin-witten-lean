import Input3CutCompressedData
import Input3WeightedPhysicalPreimage
import Input3WeightedSectionCompatibility
open Set Filter KWTargetPerturbation KWMW268 KWMW272 KWOneSided419 KWCut443 KWL0321 KWFmu370 KWGraph545
open MWLitLprimePhysicalLinearMap772 (lphysSlab lphysSlab_continuousOn)
open Input3WeightedDilation (scale scale_slab scale_periodic rescaled_slot)
open Input3AllPeriodRealization (raw T_raw)
open Input3AllPeriodSeparation (profile Label)
open Input3AllPeriod (generator)
open Input3OriginalProjectors (band)
open Input3WeightedUniqueness (unique_physical_solution)
open scoped Topology ContDiff
set_option autoImplicit false
noncomputable section
namespace Input3CutEnergy

/-- The cut seminorms read both arguments only up to height three. The ambient
derivatives at the closed top of that region agree by equality on an open collar. -/
theorem transfer_cut {k : ℕ} {μ lam : ℝ} {u v : MState k}
    (h : u∈XlamS1 k lam) (hv : v∈HmuS1cut k μ)
    (he : EqOn (T268 k u) (T268 k v) (Q0box k ∩ {p : Point | p 3<25/8})) :
    u∈HmuS1cut k μ := by
  let F (w : MState k) (p : Point) := rS1 (p 3)^(-μ) • T268 k w p
  have ho : IsOpen (Q0box k ∩ {p : Point | p 3<25/8}) :=
    (KWMW268Seam.Q0box_open k).inter (isOpen_lt (continuous_apply 3) continuous_const)
  have eq (p : Point) (hp : p∈Qcut k) : F u =ᶠ[𝓝 p] F v :=
    Filter.eventuallyEq_of_mem (ho.mem_nhds ⟨hp.1,show p 3<25/8 by linarith [show p 3≤3 from hp.2]⟩) fun q hq =>
      congrArg (_ • ·) (he hq)
  obtain ⟨_,_,C,hC,hf,hder⟩ := hv
  have cv {f g : Point→St} (hg : C0BoundCut rS1 k (1/3) C g)
      (e : EqOn f g (Qcut k)) : C0BoundCut rS1 k (1/3) C f :=
    ⟨fun p hp => e hp ▸ hg.1 p hp,fun p hp q hq hd => by rw [e hp,e hq];exact hg.2 p hp q hq hd⟩
  refine ⟨h.1,?_,C,hC,cv (f:=F u) (g:=F v) hf (fun p hp => (eq p hp).self_of_nhds),?_⟩
  · intro p hp
    have hr := ((rS1_contDiff (n:=1)).comp (contDiff_apply ℝ ℝ (3:Fin 4))).differentiable le_rfl p
    have hw := (Real.hasDerivAt_rpow_const (p:=-μ) (Or.inl (rS1_pos hp.2.1).ne')).hasFDerivAt.comp p hr.hasFDerivAt
    exact hw.differentiableAt.differentiableWithinAt.smul (h.2.1 p hp)
  · intro i
    apply cv (f:=fun p : Point => rS1 (p 3) • fderiv ℝ (F u) p (Pi.single i 1))
      (g:=fun p : Point => rS1 (p 3) • fderiv ℝ (F v) p (Pi.single i 1)) (hder i)
    exact fun p hp => congrArg (fun D : Point →L[ℝ] St => rS1 (p 3) • D (Pi.single i 1)) (eq p hp).fderiv_eq

/-- A smooth true torus energy kernel field with its original modal equation
gains every cut Hölder weight strictly between -1 and +1. -/
theorem cut_of_modes {k : ℕ} {lam μ : ℝ} (hl : -1≤lam) (hm : -1<μ) (hm1 : μ<1)
    {u : MState k} (hu : u∈KsetS1 k (PhysLm0 k) lam) (hs : ContDiffOn ℝ ∞ (lift k u) Slab)
    (hd : ∀ n s, s∈band → HasDerivAt (fun t => profile k (lift k u) t n)
      ((generator k n s).mulVec (profile k (lift k u) s n)) s) : u∈HmuS1cut k μ := by
  let U := lift k u
  have hU : ContDiffOn ℝ 1 U Slab := hs.of_le (by simp)
  have hP := Input3Period.lift_per k u
  have he : EqOn (lphysSlab U) 0 Slab := Input3Period.rep_unique (lphysSlab_continuousOn hU) continuousOn_const
    (Input3Period.slab_periodic hP) (fun _ _ _ => rfl) (true_operator hu)
  let W := base k U
  have hW : ContDiffOn ℝ 1 W Slab := fun _ hp => ((base_smooth hs hp.1).of_le (by simp)).contDiffWithinAt
  have hPer := base_periodic hP
  obtain ⟨C,hC,cf⟩ := floor_value_of_ode hl hu.1 hd
  have hG := base_growth (k:=k) hs hC cf
  obtain ⟨_,_,solve⟩ := unique_physical_solution hm hm1
  obtain ⟨V,hV,hPV,_,_,rows,uq⟩ := solve (lphysSlab W) (lphysSlab_continuousOn hW)
    (Input3Period.slab_periodic hPer) (compressed_forcing hs he μ)
  have eW : EqOn W V Slab := uq 0 (by norm_num) W hW hPer (base_trace k U) hG (fun _ _ => rfl)
  let Z := fun p : Point => V (scale k • p)
  have hZ : ContDiffOn ℝ 1 Z Slab := hV.comp (contDiff_const.smul contDiff_id).contDiffOn (scale_slab k)
  have hPZ := scale_periodic k hPV
  have hb : Input3WeightedRawDescent.Bounds k μ Z := fun i => rescaled_slot hV i (rows i).2.1
  apply transfer_cut hu.1 (Input3WeightedRawDescent.cut hZ hPZ hb)
  intro p hp
  rw [T_raw k Z hp.1,←KWC388.lift_eq_T268 k u hp.1]
  change U p=V (scale k • p)
  rw [←eW (scale_slab k hp.1.2)]
  change U p=cut U (dil k • (scale k • p))
  rw [undil,cut_one U hp.2.le]

/-- Any independent interior smoothness proof for this same true kernel field
supplies the entire cut regularity conclusion. The modal equation follows from its
classical Cartesian operator; no interior-regularity proposition is an input. -/
theorem cut_of_smooth {k : ℕ} {lam μ : ℝ} (hl : -1≤lam) (hm : -1<μ) (hm1 : μ<1)
    {u : MState k} (hu : u∈KsetS1 k (PhysLm0 k) lam) (hs : ContDiffOn ℝ ∞ (lift k u) Slab) :
    u∈HmuS1cut k μ :=
  cut_of_modes hl hm hm1 hu hs (fun n _ hy => Input3AllPeriodSeparation.homogeneous_ode k _
    (hs.of_le (by simp)) (Input3Period.lift_per k u) (true_operator hu) hy n)

/-- Exact station 443 regularity on the actual energy kernel for all admissible
exponents. Only the explicit interior elliptic regularity proposition is retained. -/
theorem cutReg (hIR : ImpCutRegStatements773.InteriorRegularity4) (k : ℕ) {lam : ℝ}
    (hl : -1≤lam) (hh : lam<1) : KWCut443.CutReg k lam := by
  intro μ hm hm1 u hu
  exact cut_of_smooth hl (lt_of_le_of_lt hl hm) hm1 hu (HordSmoothLiftClosure852.u4Telescope hIR k lam hh u hu)

end Input3CutEnergy
