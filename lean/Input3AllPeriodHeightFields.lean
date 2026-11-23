import Input3AllPeriodStateRealization
import Input3OriginalModeBijection

open KWTargetPerturbation KWMW268 KWFmu370 Set Filter
open Input3PhysicalKernel (pt pt_height)
open Input3OriginalProjectors (band dist_same ProfileBound)
open KWXprimeU1 (RhoD TraceBC atHeight atHeight_y)
open MWLitLprimePhysicalLinearMap772 (lphysSlab)
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Input3AllPeriodRealization

def HeightOnly (U : Point → St) : Prop := ∀ p q : Point, p 3=q 3 → U p=U q

theorem center_in (k : ℕ) {s : ℝ} (hs : s ∈ band) : pt 0 s ∈ Q0box k :=
  Input3AllPeriodSeparation.inside k (fun _ => ⟨by simpa using a_pos k,by simpa using a_pos k⟩) hs

theorem rho_profile {k : ℕ} {C : ℝ} {U : Point → St} (h : Input3Period.RhoBound k C U) :
    ProfileBound C (fun s => U (pt 0 s)) := by
  refine ⟨fun s hs => h.1 _ (center_in k hs),?_⟩
  intro s hs t ht hd
  have he := h.2 _ (center_in k hs) _ (center_in k ht) (by simpa only [dist_same,pt_height] using hd)
  simpa only [dist_same,pt_height] using he

theorem rho_lift (k : ℕ) {C : ℝ} (hC : 0≤C) {U : Point → St} (hu : HeightOnly U)
    (h : ProfileBound C (fun s => U (pt 0 s))) : Input3Period.RhoBound k C U := by
  have e (p : Point) := hu p (pt 0 (p 3)) (pt_height ..).symm
  refine ⟨fun p hp => (e p).symm ▸ h.1 _ hp.2,?_⟩
  intro p hp q hq hd
  have d : |p 3-q 3|≤dist p q := by simpa only [Real.dist_eq] using dist_le_pi_dist p q 3
  rw [e p,e q]
  exact (h.2 _ hp.2 _ hq.2 (d.trans hd)).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (div_nonneg (abs_nonneg _) hp.2.1.le) (div_le_div_of_nonneg_right d hp.2.1.le) (by norm_num)) hC)

theorem derivative_same_height {U : Point → St} (h : HeightOnly U) {p q : Point} (hy : p 3=q 3) :
    fderiv ℝ U p = fderiv ℝ U q := by
  let a := q-p
  have e : (fun x => U (x+a)) = U := by
    funext x
    apply h
    change x 3+(q 3-p 3)=x 3
    rw [hy,sub_self,add_zero]
  have hd := fderiv_comp_add_right (𝕜:=ℝ) (f:=U) (x:=p) a
  rw [e,show p+a=q by dsimp [a];abel] at hd
  exact hd

theorem rhoD_height {U : Point → St} (h : HeightOnly U) (i : Fin 4) : HeightOnly (RhoD U i) := by
  intro p q hp
  rw [RhoD,RhoD,hp,derivative_same_height h hp]

theorem physics_height {U : Point → St} (h : HeightOnly U) : HeightOnly (lphysSlab U) := by
  intro p q hp
  rw [lphysSlab,lphysSlab,hp,derivative_same_height h hp,h p q hp]

theorem same_periodic {U : Point → St} (h : HeightOnly U) (k : ℕ) : KWGraph545.PeriodicInterior k U := by
  intro p _ j
  apply h
  change p 3 + (Pi.single j.castSucc (2*a k) : Point) 3 = p 3
  rw [Pi.single_eq_of_ne (show (3:Fin 4) ≠ j.castSucc from (Fin.castSucc_ne_last j).symm),add_zero]

/-- A height-only corrected state on one periodic cell gives a corrected state
on every periodic cell, without changing the Cartesian representative or its jets. -/
theorem transport_height_state (k m : ℕ) (u : Input3Period.X m) (U : Point → St)
    (hU : HeightOnly U) (he : EqOn (Input3Period.Xchart m u) U (Q0box m)) :
    ∃ v : Input3Period.X k, EqOn (Input3Period.Xchart k v) U (Q0box k) := by
  obtain ⟨R,hR,_,hraw,⟨C,hC,bR,dR⟩,tR⟩ := u.property
  have hru := hraw.trans he
  let cp := fun p : Point => pt 0 (p 3)
  have cpH (p : Point) : cp p 3=p 3 := pt_height ..
  have e (p : Point) (hp : p ∈ KWMW272.Slab) : U p = R (cp p) :=
    (hU p (cp p) (cpH p).symm).trans (hru (center_in m hp)).symm
  have hc : ContDiff ℝ 1 cp := by
    apply contDiff_pi.mpr
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact contDiff_apply ℝ ℝ 3
    · simpa only [cp,pt,Fin.snoc_castSucc, Pi.zero_apply] using
        (contDiff_const (𝕜:=ℝ) (E:=Point) (c:=(0:ℝ)) (n:=1))
  have reg : ContDiffOn ℝ 1 U KWMW272.Slab :=
    (hR.comp hc.contDiffOn (fun p hp => by simpa only [KWMW272.Slab,Set.mem_setOf_eq,cpH] using hp)).congr e
  have ht : TraceBC U := by
    intro x
    apply (tR 0).congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    apply congrArg KWXprimeU0.PiPlus
    have hpt : atHeight 0 s = pt 0 s := by
      funext i
      refine Fin.lastCases ((atHeight_y ..).trans (pt_height ..).symm) (fun j => ?_) i
      simp [pt,Fin.snoc_castSucc,KWXprimeU1.atHeight_tangential]
    rw [hpt]
    exact (hru (center_in m hs)).trans (hU _ _ ((pt_height ..).trans (atHeight_y ..).symm))
  apply state U reg (same_periodic hU k) ht
  refine ⟨C,hC,rho_lift k hC hU (rho_profile (Input3Period.RhoBound_congr hru bR)),fun i => ?_⟩
  apply rho_lift k hC (rhoD_height hU i)
  apply rho_profile (k:=m)
  apply Input3Period.RhoBound_congr _ (dR i)
  intro p hp
  have h := Filter.eventuallyEq_of_mem ((KWMW268Open286.Q0box_open m).mem_nhds hp) hru
  rw [RhoD,RhoD,h.fderiv_eq]

end Input3AllPeriodRealization
