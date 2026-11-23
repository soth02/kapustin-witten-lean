import Input3ZeroActualImage
import Input3SpectralAction

open MeasureTheory Set Filter KWTargetPerturbation KWXprimeU1 MWLitLprimePhysicalLinearMap772
open MWLitCpackElaboration1201 Input3ZeroProfile Input3PhysicalKernel Input3SourceCutoffs
open Input3SourceModes Input3FiniteSourceAction CubeOrthogonality1160
open scoped Topology Interval Matrix
set_option autoImplicit false
noncomputable section
namespace Input3ImageData

/-- The actual height-weighted output representative is admissible for the physical action. -/
theorem weighted_admissible {u : Xprime} {F : Point → KWFmu370.St}
    (hF : ContinuousOn F KWMW272.Slab) (hP : KWGraph545.PeriodicInterior 0 F) (he : ImageEq F u) :
    ContinuousOn (weighted F) KWMW272.Slab ∧ KWGraph545.PeriodicInterior 0 (weighted F) ∧
    ∃ C : ℝ, 0≤C ∧ KWFprime255.RhoBound C (weighted F) := by
  refine ⟨Cpack1201.continuous.comp_continuousOn ((continuous_apply 3).continuousOn.smul hF),?_,?_⟩
  · intro p hp j
    have hn : (3:Fin 4) ≠ j.castSucc := Ne.symm (Fin.castSucc_ne_last j)
    simp only [weighted,Pi.add_apply,Pi.single_eq_of_ne hn,add_zero,hP p hp j]
  · obtain ⟨C,hC,hr⟩ := lphysWeighted_rho u
    refine ⟨linBound Cpack1201.toLinearMap * C,mul_nonneg (linBound_nonneg _) hC,?_⟩
    apply RhoBound_congr _ (RhoBound_lin Cpack1201.toLinearMap hr)
    intro p hp
    have e : F p = lphysField u p := (he hp).trans (lphys_chart u _ hp)
    simp [weighted,e,smul_lphysField_eq_weighted u hp]

private theorem pt_eta (p : Point) : pt (fun j => p j.castSucc) (p 3) = p := by
  funext i
  refine Fin.lastCases (pt_height ..) (fun j => ?_) i
  exact Fin.snoc_castSucc ..

/-- All five original 920 slots for every Xprime field whose physical chart
has only zero horizontal frequency. -/
theorem height_only {u : Xprime} (honly : HeightOnly u) {F : Point → KWFmu370.St}
    (hF : ContinuousOn F KWMW272.Slab) (hP : KWGraph545.PeriodicInterior 0 F)
    (he : ImageEq F u) {p : Point} (hp : p ∈ KWMW268.Q0box 0) (i : Fin 5) :
    action i (weighted F) p = Fin.cases (chart u p) (fun j => RhoD (chart u) j p) i := by
  obtain ⟨hc,hper,C,hC,hR⟩ := weighted_admissible hF hP he
  let x := fun j : Fin 3 => p j.castSucc
  have hp' : pt x (p 3) ∈ KWMW268.Q0box 0 := (pt_eta p).symm ▸ hp
  have hfin : ∀ᵐ s ∂volume.restrict (Ioo (0:ℝ) 4), ∀ᵐ z ∂volume.restrict Dcell,
      ∀ l, coord l (weighted F (pt z s)) = ∑ n ∈ ({0}:Finset Input3SeparatedKernel.Lattice),
        forcing F s l * phase 3 n z := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with s hs
    rw [← cube_eq_Dcell]
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Q 3)] with z hz
    intro l
    have hq : pt z s ∈ KWMW268.Q0box 0 := by
      refine ⟨fun j => ?_,?_⟩
      · simpa only [pt,Fin.snoc_castSucc,KWMW268.a,Nat.cast_zero,zero_add] using hz j
      · simpa only [pt_height] using hs
    have hh := congrFun (force_pure honly he hq) l
    simpa only [Finset.sum_singleton,phase,Pi.zero_apply,Int.cast_zero,Complex.ofReal_zero,mul_zero,zero_div,
      zero_mul,Finset.sum_const_zero,Complex.exp_zero,mul_one,pt_height] using hh
  apply KWXprimeU0.flat.injective
  funext k
  apply Complex.ofReal_injective
  have g := (spectral_action {0} (fun _ => forcing F) (weighted F) hc hper hC hR i x (p 3) hp' k hfin).2
  have e := (modal_image honly hF he hp i k).2
  have ec (s : ℝ) : modeTerm i 0 (p 3) (forcing F) k s = symbolAction i (p 3) (forcing F) s k := by
    simp only [modeTerm,symbolAction,Pi.smul_apply,Complex.real_smul,smul_eq_mul]
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤4),integral_Ioc_eq_integral_Ioo] at e
  simp only [Finset.sum_singleton,phase,Pi.zero_apply,Int.cast_zero,Complex.ofReal_zero,mul_zero,zero_div,zero_mul,
    Finset.sum_const_zero,Complex.exp_zero,one_mul,ec] at g
  change coord k (action i (weighted F) p) = _
  dsimp only [x] at g
  rw [pt_eta] at g
  exact g.trans e

/-- The zero summand of the original 895/914 data, using the projector's
open-cell chart law with the original universal quantifiers. -/
theorem dimg_zero (PiX : (Fin 3 → ℤ) → Xprime →ₗ[ℝ] Xprime)
    (hI2 : ∀ n u, EqOn (chart (PiX n u)) (MWLitSpModeContract784.modeProjFun n (chart u))
      (KWMW268.Q0box 0)) (v : Xprime) (F : Point → KWFmu370.St)
    (hF : ContinuousOn F KWMW272.Slab) (hP : KWGraph545.PeriodicInterior 0 F)
    (he : ImageEq F (PiX 0 v)) (p : Point) (hp : p ∈ KWMW268.Q0box 0) :
    action 0 (weighted F) p = chart (PiX 0 v) p ∧
    ∀ j : Fin 4, action j.succ (weighted F) p = RhoD (chart (PiX 0 v)) j p :=
  ⟨height_only (mode_zero PiX hI2 v) hF hP he hp 0,
   fun j => height_only (mode_zero PiX hI2 v) hF hP he hp j.succ⟩

end Input3ImageData
