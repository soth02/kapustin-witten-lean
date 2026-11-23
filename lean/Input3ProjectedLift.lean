import Input3ProjectedLiftBound
import MWLitSpModeOdeIffLphysSlabLean805

open KWTargetPerturbation KWXprimeU1 Set Filter
open KWFmu370 (St)
open MWLitSpModeContract784 (phase xi)
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Input3OriginalProjectors

theorem lift_smooth (n : Label) {f g : ℝ → St} (hf : ContDiffOn ℝ 1 f band) (hg : ContDiffOn ℝ 1 g band) :
    ContDiffOn ℝ 1 (lift n f g) KWMW272.Slab := by
  have hφ : ContDiff ℝ 1 (phase n) := by
    unfold phase
    simp only [Fin.sum_univ_three]
    exact (((contDiff_const.mul (contDiff_apply ℝ ℝ _)).add
      (contDiff_const.mul (contDiff_apply ℝ ℝ _))).add (contDiff_const.mul (contDiff_apply ℝ ℝ _)))
  have hY : ContDiff ℝ 1 (fun p : Point => p 3) := contDiff_apply ℝ ℝ _
  exact (hφ.cos.contDiffOn.smul (hf.comp hY.contDiffOn (fun _ hp => hp))).add
    (hφ.sin.contDiffOn.smul (hg.comp hY.contDiffOn (fun _ hp => hp)))

theorem lift_periodic (n : Label) (f g : ℝ → St) : KWGraph545.PeriodicInterior 0 (lift n f g) := by
  intro p _ j
  have hy : (3:Fin 4) ≠ j.castSucc := (Fin.castSucc_ne_last j).symm
  have e : phase n (fun k => p k + (Pi.single j.castSucc (2*KWMW268.a 0) : Point) k) =
      phase n p + (n j:ℝ)*(2*Real.pi) := by
    simp only [phase,mul_add,Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single j (fun l _ hl => by
      rw [Pi.single_eq_of_ne (Fin.castSucc_injective _ |>.ne hl),mul_zero])
      (fun h => absurd (Finset.mem_univ j) h),Pi.single_eq_same]
    simp [xi,KWMW268.a]
    ring
  simp only [lift,e,Real.cos_add_int_mul_two_pi,Real.sin_add_int_mul_two_pi,Pi.single_eq_of_ne hy,add_zero]

theorem lift_trace (n : Label) {f g : ℝ → St}
    (hf : Tendsto (fun s => KWXprimeU0.PiPlus (f s)) (𝓝[<] 4) (𝓝 0))
    (hg : Tendsto (fun s => KWXprimeU0.PiPlus (g s)) (𝓝[<] 4) (𝓝 0)) : TraceBC (lift n f g) := by
  intro x
  rw [nhdsWithin_Ioo_eq_nhdsLT (by norm_num : (0:ℝ)<4)]
  let a := ∑ j : Fin 3, xi n j * x j
  simpa only [lift,phase,atHeight_tangential,atHeight_y,map_add,map_smul,smul_zero,add_zero,a]
    using (hf.const_smul (Real.cos a)).add (hg.const_smul (Real.sin a))

theorem jet (n : Label) (f g : ℝ → St) (p : Point) {df dg : St}
    (hf : HasDerivAt f df (p 3)) (hg : HasDerivAt g dg (p 3)) (v : Point) :
    fderiv ℝ (lift n f g) p v = Real.cos (phase n p) • (v 3 • df) +
       Real.sin (phase n p) • (v 3 • dg) +
       (-(Real.sin (phase n p)) * ∑ j : Fin 3, xi n j * v j.castSucc) • f (p 3) +
       (Real.cos (phase n p) * ∑ j : Fin 3, xi n j * v j.castSucc) • g (p 3) := by
  have hφ := MWLitSpModeOdeIffLphysSlabLean805.phase_hasFDerivAt n p
  have hc := (hφ.cos.smul (hf.hasFDerivAt.comp p (hasFDerivAt_apply (𝕜 := ℝ) 3 p))).add
    (hφ.sin.smul (hg.hasFDerivAt.comp p (hasFDerivAt_apply (𝕜 := ℝ) 3 p)))
  simp only [Function.comp_apply] at hc
  rw [show lift n f g = (fun p : Point => Real.cos (phase n p) • f (p 3) +
    Real.sin (phase n p) • g (p 3)) from rfl,hc.fderiv]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.coe_smul',
    Pi.smul_apply,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.one_apply,ContinuousLinearMap.coe_sum',Finset.sum_apply,smul_eq_mul]
  module

theorem weighted_jets (n : Label) (f g df dg : ℝ → St) {p : Point} (hp : p ∈ KWMW272.Slab)
    (hf : HasDerivAt f ((p 3)⁻¹ • df (p 3)) (p 3)) (hg : HasDerivAt g ((p 3)⁻¹ • dg (p 3)) (p 3)) :
    RhoD (lift n f g) 3 p = lift n df dg p ∧
    ∀ j : Fin 3, RhoD (lift n f g) j.castSucc p = lift n
      (fun s => (s * xi n j) • g s) (fun s => (s * -(xi n j)) • f s) p := by
  constructor
  · have he : (∑ j : Fin 3, xi n j * (Pi.single (3:Fin 4) (1:ℝ) : Point) j.castSucc) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      rw [Pi.single_eq_of_ne (show j.castSucc ≠ (3:Fin 4) from Fin.castSucc_ne_last j),mul_zero]
    rw [RhoD,jet n f g p hf hg,he,Pi.single_eq_same]
    simp only [mul_zero,zero_smul,add_zero,one_smul,smul_add,lift,smul_comm (p 3) (Real.cos _),
      smul_comm (p 3) (Real.sin _),smul_inv_smul₀ hp.1.ne']
  · intro j
    have he : (∑ m : Fin 3, xi n m * (Pi.single j.castSucc (1:ℝ) : Point) m.castSucc) = xi n j := by
      simp [Pi.single_apply,mul_ite]
    rw [RhoD,jet n f g p hf hg,he,Pi.single_eq_of_ne
      (show (3:Fin 4) ≠ j.castSucc from Ne.symm (Fin.castSucc_ne_last j))]
    simp only [lift,zero_smul,smul_zero,zero_add]
    module

end Input3OriginalProjectors
