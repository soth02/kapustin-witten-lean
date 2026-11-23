import Input3HorizontalPhysicalSize
import Input3PhysicalIdentification
import Input3NearActionSuppliers

open scoped Topology
open Filter Set KWTargetPerturbation Input3PhysicalKernel Input3Shell
open MWLitSmoothCutoffAdmissibility1197
set_option autoImplicit false
noncomputable section
namespace Input3NearKernelSize

theorem off_height : ∃ A : ℝ, 0<A ∧ ∀ (i : Fin 5) (p q : Point), p ∈ KWMW272.Slab →
    q ∈ KWMW272.Slab → p 3 ≠ q 3 → 0<rT p q → rT p q ≤ p 3/2 →
    ‖physical i p q‖ ≤ A*(p 3)^(-3:ℝ)*(rT p q/p 3)^(-nu i) := by
  obtain ⟨A,hA,H⟩ := horizontal
  obtain ⟨B,hB,V⟩ := Input3UniformNearSymbol.vertical_raw_size
  refine ⟨max A B,lt_of_lt_of_le hA (le_max_left ..),?_⟩
  intro i p q hp hq hne hr hR
  have hy := hp.1
  have nn : 0 ≤ (p 3)^(-3:ℝ) := Real.rpow_nonneg hy.le _
  have nt : 0 ≤ (rT p q/p 3)^(-nu i) := Real.rpow_nonneg (div_nonneg hr.le hy.le) _
  rcases le_total (2*|p 3-q 3|) (rT p q) with h|h
  · exact (H i p q hp hq hne hr hR h).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left ..) nn) nt)
  · exact (V i p q hp hq hr.ne' h (by linarith)).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) nn) nt)

theorem vertical_radius_cont (p q : Point) : Continuous (fun t : ℝ => rT p (q+Pi.single 3 t)) := by
  let D := ∑ j : Fin 3, |wrap (p j.castSucc-q j.castSucc)|^2
  have eq : (fun t : ℝ => rT p (q+Pi.single 3 t)) = fun t => Real.sqrt (D+(p 3-(q 3+t))^2) := by
    funext t
    have h (j : Fin 3) : j.castSucc ≠ (3:Fin 4) := by fin_cases j <;> decide
    simp [D,rT,wrap,Pi.single_apply,h]
  rw [eq]; fun_prop

set_option maxHeartbeats 1200000 in
/-- The full, uncut pointwise bound holds across the equal-height seam. -/
theorem raw_size : ∃ A : ℝ, 0<A ∧ ∀ (i : Fin 5) (p q : Point),
    p ∈ KWMW272.Slab → q ∈ KWMW272.Slab → 0<rT p q → rT p q < p 3/2 →
    ‖physical i p q‖ ≤ A*(p 3)^(-3:ℝ)*(rT p q/p 3)^(-nu i) := by
  obtain ⟨A,hA,H⟩ := off_height
  refine ⟨A,hA,?_⟩
  intro i p q hp hq hr hR
  by_cases hne : p 3≠q 3
  · exact H i p q hp hq hne hr hR.le
  push_neg at hne
  let v := fun t : ℝ => q+Pi.single (3:Fin 4) t
  let r := fun t : ℝ => rT p (v t)
  have v0 : v 0=q := by simp [v]
  have r0 : r 0=rT p q := by simp [r,v0]
  have v3 t : v t 3 = q 3+t := by simp [v]
  have hv : Continuous v := continuous_pi (fun k => by
    by_cases h : k=3
    · subst k; simpa only [v3] using (continuous_const.add continuous_id : Continuous (fun t : ℝ => q 3+t))
    · simpa only [v,Pi.add_apply,Pi.single_apply,h,if_false,add_zero] using (continuous_const : Continuous (fun _ : ℝ => q k)))
  have hrad : Continuous r := vertical_radius_cont p q
  have hguard : Guard p q := ⟨hp,hq,hr.ne'⟩
  have hphys := (Input3PhysicalKernel.continuousOn i).continuousAt (Input3PhysicalKernel.guard_open.mem_nhds (show (p,q) ∈ {z : Point × Point | Guard z.1 z.2} from hguard))
  have hpair : Tendsto (fun t : ℝ => (p,v t)) (𝓝 0) (𝓝 (p,q)) := by
    rw [← v0]
    exact ((continuous_const (y:=p)).prodMk hv).continuousAt.tendsto
  have hleft : Tendsto (fun t : ℝ => ‖physical i p (v t)‖) (𝓝 0) (𝓝 ‖physical i p q‖) :=
    (hphys.tendsto.comp hpair).norm
  have hy := hp.1
  have hright : Tendsto (fun t => A*(p 3)^(-3:ℝ)*(r t/p 3)^(-nu i)) (𝓝 0)
      (𝓝 (A*(p 3)^(-3:ℝ)*(rT p q/p 3)^(-nu i))) := by
    have hz : r 0/p 3 ≠ 0 := (div_pos (r0.symm ▸ hr) hy).ne'
    have hpow : ContinuousAt (fun t => (r t/p 3)^(-nu i)) 0 :=
      ((hrad.continuousAt (x:=0)).div_const (p 3)).rpow_const (Or.inl hz)
    rw [← r0]
    exact (continuousAt_const.mul hpow).tendsto
  apply le_of_tendsto_of_tendsto (hleft.mono_left (nhdsWithin_le_nhds (s:=Ioi 0)))
    (hright.mono_left nhdsWithin_le_nhds)
  have hrr : ∀ᶠ t in 𝓝 (0:ℝ), 0 < r t ∧ r t < p 3/2 :=
    hrad.continuousAt (isOpen_Ioo.mem_nhds (show r 0 ∈ Ioo (0:ℝ) (p 3/2) by simpa only [r0] using And.intro hr hR))
  have hslab : ∀ᶠ t in 𝓝 (0:ℝ), v t ∈ KWMW272.Slab := by
    have hc : Continuous (fun t => v t 3) := (continuous_apply _).comp hv
    exact hc.continuousAt (isOpen_Ioo.mem_nhds (show v 0 3 ∈ Ioo (0:ℝ) 4 by simpa only [v0] using hq))
  filter_upwards [hrr.filter_mono nhdsWithin_le_nhds,hslab.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hqt ht0
  exact H i p (v t) hp hqt (by rw [hne,v3]; change 0 < t at ht0; linarith) ht.1 ht.2.le

/-- The original N1 size half, for every admissible cutoff and all guarded pairs. -/
theorem size : ∃ A : ℝ, 0<A ∧ ∀ {ζ : ℝ → ℝ}, ZetaAdmSmooth1197 ζ → ∀ (i : Fin 5) (p q : Point),
    p ∈ KWMW272.Slab → q ∈ KWMW272.Slab → rT p q ≠ 0 →
    ‖near ζ i p q‖ ≤ A*(p 3)^(-3:ℝ)*(rT p q/p 3)^(-nu i) := by
  obtain ⟨A,hA,H⟩ := raw_size
  refine ⟨A,hA,?_⟩
  intro ζ hζ i p q hp hq hn
  have hy := hp.1
  have hr := lt_of_le_of_ne (Real.sqrt_nonneg _) hn.symm
  by_cases hz : near ζ i p q=0
  · rw [hz,norm_zero]
    exact mul_nonneg (mul_nonneg hA.le (Real.rpow_nonneg hy.le _)) (Real.rpow_nonneg (div_nonneg hr.le hy.le) _)
  have hnear := (div_lt_iff₀ hy).mp (near_support hζ i p q hz).2
  have hb := H i p q hp hq hr (by linarith)
  apply le_trans _ hb
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro u
  change ‖(ζ (rT p q/p 3)) • (physical i p q u)‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hζ.2.1 _).1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hζ.2.1 _).2).trans ((physical i p q).le_opNorm u)

end Input3NearKernelSize
