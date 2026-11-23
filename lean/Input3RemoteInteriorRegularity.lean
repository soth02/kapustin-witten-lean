import Input3RemotePhysicalGerm
open Set MeasureTheory KWTargetPerturbation KWMW268 KWMW272 KWOneSided419 KWL0321
open HordRouteAU4b1aSymbolTransport826 HordR444CoordinateOperator785 HordCompactLocalIntegrability843
open HordLiteralWeakSystem846 MWLitLprimePhysicalLinearMap772
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace Input3RemoteFlag

theorem strong_local {k : ℕ} {lam : ℝ} {u : MState k} (hu : u∈XlamS1 k lam)
    {p : Point} (hp : p∈Slab) (he : lphysSlab (lift k u) p=0) :
    (∑ j : Fin 4, A24 j (fderiv ℝ (fun w => e24 (lift k u w)) p (Pi.single j 1)))+
      V24 p (e24 (lift k u p))=0 := by
  have hd := hu.1.differentiableAt (Slab_open.mem_nhds hp)
  have hc : Lcoord785 M444 B1444 (lift k u) p=0 := by
    apply toCoord.injective
    rw [map_zero]
    funext idx
    rw [←rowIdx_idxRow_idxCol idx,←pstd_corrOf_eq_lcoord785 (lift k u) p hd,Input3RawSymbol.physical_eq _ hd,he,map_zero]
    rfl
  have hh := congrArg e24 hc
  simp only [Lcoord785,map_add,map_sum,map_smul,map_zero] at hh
  simp only [a24_fderiv_e24_lift,v24_e24_lift]
  exact hh

/-- Every energy state solving the true homogeneous physical PDE on an open
part of the slab is smooth there, under the original InteriorRegularity4 import. -/
theorem smooth_local (hIR : ImpCutRegStatements773.InteriorRegularity4)
    {k : ℕ} {lam : ℝ} {u : MState k} (hu : u∈XlamS1 k lam) {W : Set Point}
    (ho : IsOpen W) (hWS : W⊆Slab) (hEq : EqOn (lphysSlab (lift k u)) 0 W) :
    ContDiffOn ℝ ∞ (lift k u) W := by
  let F := fun p : Point => e24 (lift k u p)
  have hD : DifferentiableOn ℝ F W := e24.differentiable.comp_differentiableOn (hu.1.mono hWS)
  have hL (K : Set Point) (hK : IsCompact K) (hs : K⊆W) : MemLp F 2 (volume.restrict K) :=
    memLp_two_of_lintegral_sq_lt_top ((hD.continuousOn.mono hs).aestronglyMeasurable hK.isClosed.measurableSet)
      (lintegral_norm_e24_lift_sq_lt_top k lam u hu hK (hs.trans hWS))
  have hI (K : Set Point) (hK : IsCompact K) (hs : K⊆W) :
      IntegrableOn F K volume ∧ ∀ j : Fin 4, IntegrableOn (fun z => fderiv ℝ F z (Pi.single j 1)) K volume :=
    ⟨integrableOn_of_memLp_two hK (hL K hK hs),fun j => integrableOn_of_memLp_two hK
      (memLp_two_fderiv_e24_lift k lam u hu K hK (hs.trans hWS) j)⟩
  suffices sm : ∃ g : Point → E24, ContDiffOn ℝ ∞ g W ∧ F=ᵐ[volume.restrict W]g by
    obtain ⟨g,hg,ha⟩ := sm
    exact (HordSmoothLiftClosure852.contDiffOn_of_smooth_ae_rep_e24_on_open ho
      (hu.1.continuousOn.mono hWS) hg ha).2
  apply hIR 24 W ho A24 a24_symbol_bijective V24 (v24_contDiffOn.mono hWS) F hL
  intro φ hφ hcomp hsup
  let m := volume.restrict W
  let dφ := fun (j : Fin 4) (p : Point) => fderiv ℝ φ p (Pi.single j 1)
  let row := fun (j : Fin 4) (p : Point) => A24 j (φ p • fderiv ℝ F p (Pi.single j 1))
  let test := fun (j : Fin 4) (p : Point) => dφ j p • A24 j (F p)
  have ibp := ImpCutRegH3FTC773.h3ftc_holds E24 W ho F hD hI φ hφ hcomp hsup
  have te (j : Fin 4) : test j = fun p => A24 j (dφ j p • F p) := funext fun p => ((A24 j).map_smul _ _).symm
  have hr (j : Fin 4) : Integrable (row j) m := (A24 j).integrable_comp (ibp j).2.1
  have ht (j : Fin 4) : Integrable (test j) m := (te j).symm ▸ ((A24 j).integrable_comp (ibp j).1)
  have hi (j : Fin 4) : (∫ p, test j p ∂m) = -(∫ p, row j p ∂m) := by
    rw [te,(A24 j).integral_comp_comm (ibp j).1,(ibp j).2.2,map_neg]
    exact congrArg Neg.neg ((A24 j).integral_comp_comm (ibp j).2.1).symm
  have hs (p : Point) (hp : p∈W) : -(∑ j : Fin 4, row j p)=φ p • V24 p (F p) := by
    have eq := neg_eq_iff_add_eq_zero.mpr (strong_local hu (hWS hp) (hEq hp))
    simp only [row,map_smul,←Finset.smul_sum,←smul_neg]
    exact congrArg (φ p • ·) eq
  have hae : (fun p => -(∑ j : Fin 4, row j p)) =ᵐ[m] (fun p => φ p • V24 p (F p)) := by
    filter_upwards [ae_restrict_mem ho.measurableSet] with p hp
    exact hs p hp
  have ir := integrable_finset_sum Finset.univ (fun j _ => hr j)
  refine ⟨ht,ir.neg.congr hae,?_⟩
  change (∑ j : Fin 4, ∫ p, test j p ∂m) = _
  simp_rw [hi]
  rw [Finset.sum_neg_distrib,←integral_finset_sum Finset.univ (fun j _ => hr j),←integral_neg]
  exact integral_congr_ae hae

end Input3RemoteFlag
