import A3OrdinaryCalculusImport
import A3PhysicalEnergyDomain
import A3ActualOrdinarySuppliers
import A3TransportedOrdinaryIteration
import A3NormalizedCollarGrowth
import A3ApproximationSmooth

/-! Actual ordinary trace on the supplied solution. All finite windows,
cutoffs, localized domains, source bounds and normalization recovery are
constructed. The fixed linear ordinary calculus remains a named import.
No improved trace or REG_bd is a premise. -/
set_option autoImplicit false
noncomputable section
namespace KWA3OrdinaryTraceAssembly
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary KWTargetEnergy KWMinimumTarget
open KWAlignedAugmentedSource KWA3HolderSpace KWA3InitialHolderData
open KWA3RotationPhysical KWA3GaugeActualFirstJets KWA3GrowthIteration
open KWA3OrdinaryParametrix KWA3OrdinaryStep KWA3OrdinaryIteration KWA3StaticCommutator
open KWA3OrdinaryPatchFamily KWA3OrdinaryPatchGeometry KWA3OrdinaryCalculusImport
open KWA3TransportedOrdinaryAlgebra KWA3TransportedOrdinaryIteration
open KWA3NormalizedCollarGrowth KWA3OrdinaryTraceRate Set

theorem small_initial_holder_to_ordinary_trace (d : Data) (hd : ValidData d)
    (beta nu : ℝ) (hI : KWPackagedScalarImport.I0 d beta)
    (hnu : 0<nu) (hnu4 : nu<1/4) (hb1 : 1<beta) (hb2 : beta<2)
    (hgap : 3/2+nu<beta) (hSch : KWA3ScalarSchauder.ClassicalScalarSchauder)
    (hORD : OrdinaryCalculus nu) :
    ∃rho : ℝ,0<rho ∧ ∀s : Amplitude,amplitudeSize s<rho →
      ∀v : Correction,SmoothCorrection v → FiniteEnergy (alignedCorrection d s v) →
      EqOn (augmentedSource (approximation d s) v) 0 halfSpace →
      (∀K : Set BoundaryPoint,IsCompact K → K⊆physicalOrdinary d s →
        ∃eta : ℝ,0<eta ∧ eta≤1 ∧ WeightedHolderOn (heightWindow K eta)
          (nu-1) (1/3) (correctionValue (normalizeCorrection d s v))) →
      OrdinaryHalfPowerControl d s v := by
  classical
  obtain ⟨rg,hrg,hgeom⟩ := KWTargetSmallBendGeometry.small_bend_geometry d hd
  obtain ⟨rs,hrs,hsource⟩ := KWA3ActualOrdinarySuppliers.small_actual_ordinary_suppliers
    d hd beta hI hb1 hb2 hSch
  obtain ⟨rd,hrd,hdomain⟩ := KWA3PhysicalEnergyDomain.small_localized_domain_from_aligned d hd
  obtain ⟨ri,hri,hiterate⟩ := small_actual_transported_half_order d hd
  obtain ⟨rt,hrt,htrace⟩ := small_normalized_patches_trace d hd
  obtain ⟨rb,hrb,hback⟩ := KWA3ApproximationSmooth.small_approximation_smooth d hd hI.base.smooth
  refine ⟨min rg (min rs (min rd (min ri (min rt rb)))),
    lt_min hrg (lt_min hrs (lt_min hrd (lt_min hri (lt_min hrt hrb)))),?_⟩
  intro s hs v hv hE hsolve hstart
  have hh : amplitudeSize s<rg ∧ amplitudeSize s<rs ∧ amplitudeSize s<rd ∧
      amplitudeSize s<ri ∧ amplitudeSize s<rt ∧ amplitudeSize s<rb := by
    simpa only [lt_min_iff] using hs
  rcases hh with ⟨hgs,hss,hds,his,hts,hbs⟩
  have hg := (hgeom s hgs).1
  apply htrace s hts v (1/3)
  intro K hK hKO
  obtain ⟨Q,hQ,hQO,hfamily⟩ := nested_cutoff_family K (physicalOrdinary d s)
    hK (physicalOrdinary_open d s hg) hKO (1/3) (by norm_num) (by norm_num)
  obtain ⟨es,hes,_hes1,_hesY,hS,hB⟩ := hsource s hss Q hQ hQO
  obtain ⟨ev,hev,_hev1,hV⟩ := hstart Q hQ hQO
  let cap := min es ev/2
  have hcap : 0<cap := half_pos (lt_min hes hev)
  have hce : cap<es := (half_lt_self (lt_min hes hev)).trans_le (min_le_left _ _)
  have hcv : cap<ev := (half_lt_self (lt_min hes hev)).trans_le (min_le_right _ _)
  obtain ⟨eta,heta,_hecap,he1,patch,hpatch,hnest,hcapAll,hcover,hcuts⟩ :=
    hfamily cap hcap (capIndex nu)
  let c : ∀i : Fin (capIndex nu),OrdinaryCutoff (patch i.val) (patch (i.val+1)) (1/3) :=
    fun i => Classical.choose (hcuts i.val)
  have hc (i : Fin (capIndex nu)) := Classical.choose_spec (hcuts i.val)
  obtain ⟨P⟩ := hORD hnu hnu4 Q hQ patch (capIndex nu) hpatch hnest hcuts
  have subS : patch 0⊆heightWindow Q es := by
    intro p hp
    exact ⟨(hpatch 0).2.2 p hp,((hpatch 0).1 p hp).1,(hcapAll 0 p hp).trans_lt hce⟩
  have subV : patch 0⊆heightWindow Q ev := by
    intro p hp
    exact ⟨(hpatch 0).2.2 p hp,((hpatch 0).1 p hp).1,(hcapAll 0 p hp).trans_lt hcv⟩
  have hdom (i : Fin (capIndex nu)) : OrdinaryDomainData (patch i.val) (-1+nu/2)
      (scalarMultiply (c i).chi (normalizeCorrection d s v)) := by
    exact hdomain s hds Q hQ hQO (c i).chi (hc i).1 (hc i).2.2
      v hv hE _ (c i).supported _ (by linarith)
  have hout := hiterate s his (approximation d s) v nu beta (1/3) patch hnu hb2 hgap
    (hpatch 0).2.1 (fun p hp=>hQO ((hpatch 0).2.2 p hp)) (hback s hbs) hv hsolve
    P c hdom (weightedHolder_mono hS subS) (weightedHolder_mono hB subS)
    (by simpa only [sub_eq_add_neg,add_comm] using weightedHolder_mono hV subV)
  refine ⟨patch (capIndex nu),(hpatch _).1,hout,eta,heta,he1,?_⟩
  intro q hq y hy hye
  apply hcover
  change boundaryPoint (extendPoint q y)∈K ∧ 0<extendPoint q y 3 ∧ extendPoint q y 3≤eta
  have heq : boundaryPoint (extendPoint q y)=q := by ext i; fin_cases i <;> rfl
  exact ⟨by simpa only [heq] using hq,hy,hye.le⟩

end KWA3OrdinaryTraceAssembly
