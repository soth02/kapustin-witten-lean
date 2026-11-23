import Input1Case2Embedding
import Input1Case4RecoverCone064
set_option autoImplicit false
noncomputable section
open Filter KWKerRealSourceBindCore717 KWKerRealRadialBind718 Input1StepAProjection
open Input1Case2Quotient Input1Case2Calculus Input1Case2Rows Input1Case2Embedding Input1CapExtension
open Input1UpperGraphGeometry1547 Input1StepBSectors
open scoped ContDiff Topology
namespace Input1Case2Sector

theorem hom (lambda : ℝ) (H : E → V) (c : ℝ) (hc : 0 < c) (x : Space) :
    G (Input1SameClass.cone lambda H) (c • x) =
      c ^ (-(lambda-1)) • G (Input1SameClass.cone lambda H) x := by
  have hZ : horizontal (c • x) = (c:ℂ) * horizontal x := by
    simp [horizontal,PiLp.smul_apply, smul_eq_mul]
    ring
  have hQ : modelQ (c • x) = c^2 * modelQ x := by
    simp [modelQ,PiLp.smul_apply,smul_eq_mul]
    ring
  have hF : factor (c • x) = factor x := by
    simp only [factor,hQ,hZ,mul_pow]
    push_cast
    have hn : (c:ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    by_cases hz : horizontal x = 0
    · simp [hz]
    · field_simp [hn,hz]
      ring
  unfold G quotient
  simp only [← amplitude_eq,Input1StepAConeRows.cone_scaling lambda H c hc,map_smul,hF]
  rw [← embed.map_smul]
  apply congrArg embed
  rw [show -(lambda-1) = 1+(-lambda) by ring,Real.rpow_add hc, Real.rpow_one]
  simp [PiLp.smul_apply,Complex.real_smul,smul_eq_mul]
  ring

/-- A continuous original-cone field which vanishes on the punctured domain also vanishes on its axis. -/
theorem continuous_zero_upper {Y : Type*} [TopologicalSpace Y] [T2Space Y] [Zero Y]
    (f : Space → Y) (hf : ContinuousOn f {q : Space | 0 < q 2}) (hd : ∀ x ∈ domain, f x = 0)
    (q : Space) (hq : 0 < q 2) : f q = 0 := by
  have qnz : q ≠ 0 := by rintro rfl; simp at hq
  by_cases h : 0 < q 0^2+q 1^2
  · exact hd q ⟨hq,div_pos h (sq_pos_of_pos (norm_pos_iff.mpr qnz))⟩
  have hx : q 0 = 0 := by nlinarith [sq_nonneg (q 0),sq_nonneg (q 1)]
  have hy : q 1 = 0 := by nlinarith [sq_nonneg (q 0),sq_nonneg (q 1)]
  let m := fun s : ℝ => q + s • sigma 0
  have hmc : Continuous m := continuous_const.add (continuous_id.smul continuous_const)
  have hm : Tendsto m (𝓝[>] (0:ℝ)) (𝓝 q) := by
    have hh : Tendsto m (𝓝[>] (0:ℝ)) (𝓝 (m 0)) := (hmc.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa only [m,zero_smul,add_zero] using hh
  have hF := (hf.continuousAt (Input1Case4RecoverCone064.isOpen_cone.mem_nhds hq)).tendsto.comp hm
  apply isClosed_singleton.mem_of_tendsto hF
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hp : 0 < s := hs
  obtain ⟨h0,h1,h2⟩ := Input1Case4RecoverCone064.shift_coords q hx hy s
  change m s 0 = s at h0
  change m s 1 = 0 at h1
  change m s 2 = q 2 at h2
  have htn : 0 < m s 2 := h2.symm ▸ hq
  have hn : m s ≠ 0 := by rintro h; rw [h] at htn; simp at htn
  apply hd
  refine ⟨htn,div_pos ?_ (sq_pos_of_pos (norm_pos_iff.mpr hn))⟩
  rw [h0,h1]
  positivity

theorem recover (psi : Space → V) (hs : ContDiffOn ℝ ∞ psi {x : Space | 0 < x 2})
    (hXi : ∀ x : Space, 0 < x 2 → Xi2 psi x = 0) (hP : ∀ x : Space, 0 < x 2 → P27 (psi x) = 0)
    (hG : ∀ x ∈ domain, G psi x = 0) : ∀ x : Space, 0 < x 2 → sector2 (psi x) = 0 := by
  have hu (x : Space) (hx : x ∈ domain) : quotient psi x = 0 := norm_eq_zero.mp
    (by rw [← norm_embed]; change ‖G psi x‖ = 0; rw [hG x hx,norm_zero])
  have zero_punctured (q : Space) (hq : q ∈ domain) : sector2 (psi q) = 0 := by
    have hnear : quotient psi =ᶠ[𝓝 q] fun _ => 0 := (show ∀ᶠ x in 𝓝 q, x ∈ domain from domain_near _ hq).mono hu
    have hz := nz q hq
    have hf := Input1Case2Equation.first psi q hq.1 hz
      (hs.contDiffAt (Input1Case4RecoverCone064.isOpen_cone.mem_nhds hq.1)) (hXi q hq.1) hP
    have zeroD (j : Fin 3) : D j (quotient psi) q = 0 := by simp [D,hnear.fderiv_eq]
    have hb := hf.2
    have hv := hf.1
    simp only [Dplus,zeroD,mul_zero,add_zero] at hb hv
    have ho := recover_off_axis psi q hq.1 hz
    rw [hu q hq,mul_zero] at ho
    exact Prod.ext ((mul_eq_zero.mp hb.symm).resolve_left (by norm_num)) (Prod.ext
      ((mul_eq_zero.mp hv.symm).resolve_left (by norm_num)) ho.symm)
  have cc : Continuous (fun v : V => sector2 v) := by
    change Continuous (fun v : V => (b0 v,beta0 v,(sector2 v).2.2))
    simp only [← b0_eq,← beta0_eq,← amplitude_eq]
    exact (scalar 0 1).continuous.prodMk ((scalar 6 3).continuous.prodMk amplitude.continuous)
  exact continuous_zero_upper _ (cc.comp_continuousOn hs.continuousOn) zero_punctured

end Input1Case2Sector
#print axioms Input1Case2Sector.hom
#print axioms Input1Case2Sector.recover
