import Input3AllPeriodActionBounds
import Input3AllPeriodActionFactor
import Input3AllPeriodTop
open Set Filter MeasureTheory GmOffDiagSym159 Input3SeparatedKernel
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Input3AllPeriod

theorem action_deriv (k : ℕ) (n : Lattice) (g : ℝ→Vec) (hc : ContinuousOn g (Ioo 0 4))
    (hi : ∀ t : ℝ, 0<t → t≤4 → IntervalIntegrable (integrand true k n t g) volume 0 t ∧
      IntervalIntegrable (integrand false k n t g) volume t 4) {y : ℝ} (hy : y∈Ioo (0:ℝ) 4) :
    HasDerivAt (action k n g) (((y⁻¹:ℝ):ℂ) • g y + (generator k n y).mulVec (action k n g y)) y := by
  have hY := hi y hy.1 hy.2.le
  have hw := frozen_deriv k n hy g hc hY.1 hY.2
  have h := mulVec_deriv (fun t => propagator k n t y) (frozenAction k n y g) _ _ y (propagator_fwd k n hy.1 y) hw
  apply (h.congr_deriv ?_).congr_of_eventuallyEq
  · filter_upwards [isOpen_Ioo.mem_nhds hy] with t ht
    exact action_factor k n ht.1 hy.1 g (hi t ht.1 ht.2.le).1 (hi t ht.1 ht.2.le).2
  · dsimp only
    rw [propagator_id k n hy.1,mul_one,Matrix.one_mulVec,add_comm]
    rfl

theorem action_at_top (k : ℕ) (n : Lattice) (g : ℝ→Vec)
    (hi : IntervalIntegrable (integrand true k n 4 g) volume 0 4) :
    (cR KWXprimeU0.PiCoord).mulVec (action k n g 4)=0 := by
  rw [action,intervalIntegral.integral_same,add_zero]
  let P := matrixAction (cR KWXprimeU0.PiCoord)
  change P _=0
  rw [←P.intervalIntegral_comp_comm hi]
  have h (s : ℝ) : P (integrand true k n 4 g s)=0 := by
    rw [matrixAction_apply,integrand,Matrix.mulVec_smul,Matrix.mulVec_mulVec,projected_top,Matrix.zero_mulVec,smul_zero]
  simp only [h,intervalIntegral.integral_zero]

theorem action_top_limit (k : ℕ) (n : Lattice) (g : ℝ→Vec)
    (hi : ∀ t : ℝ, 0<t → t≤4 → IntervalIntegrable (integrand true k n t g) volume 0 t ∧
      IntervalIntegrable (integrand false k n t g) volume t 4) :
    Tendsto (fun y => (cR KWXprimeU0.PiCoord).mulVec (action k n g y)) (𝓝[<] 4) (𝓝 0) := by
  have h4 := hi 4 (by norm_num) le_rfl
  have h2 := hi 2 (by norm_num) (by norm_num)
  have hM := integrable_transfer false k n (y:=4) (r:=2) (by norm_num) (by norm_num) g h2.2
  have h1 := intervalIntegral.continuousOn_primitive_interval ((intervalIntegrable_iff').mp h4.1)
  have h2' := intervalIntegral.continuousOn_primitive_interval_left ((intervalIntegrable_iff').mp hM)
  rw [uIcc_of_le (by norm_num : (0:ℝ)≤4)] at h1
  rw [uIcc_of_le (by norm_num : (2:ℝ)≤4)] at h2'
  have t1 := (h1 4 (by constructor <;> norm_num)).tendsto.mono_left
    (show 𝓝[<] (4:ℝ) ≤ 𝓝[Icc (0:ℝ) 4] 4 from le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT (by norm_num : (0:ℝ)<4)) Ioo_subset_Icc_self)))
  have t2 := (h2' 4 (by constructor <;> norm_num)).tendsto.mono_left
    (show 𝓝[<] (4:ℝ) ≤ 𝓝[Icc (2:ℝ) 4] 4 from le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT (by norm_num : (2:ℝ)<4)) Ioo_subset_Icc_self)))
  have tw : Tendsto (frozenAction k n 4 g) (𝓝[<] 4) (𝓝 (action k n g 4)) := t1.add t2
  have ht (i j : Fin 24) := ((propagator_fwd k n (y:=4) (by norm_num) 4 i j).continuousAt.tendsto).mono_left
    (nhdsWithin_le_nhds (s:=Iio (4:ℝ)) (a:=4))
  have tu : Tendsto (fun y => (propagator k n y 4).mulVec (frozenAction k n 4 g y))
      (𝓝[<] 4) (𝓝 ((propagator k n 4 4).mulVec (action k n g 4))) := by
    apply tendsto_pi_nhds.mpr; intro i
    exact tendsto_finset_sum Finset.univ fun j _ => (ht i j).mul (tendsto_pi_nhds.mp tw j)
  rw [propagator_id k n (by norm_num : (0:ℝ)<4),Matrix.one_mulVec] at tu
  have ta : Tendsto (action k n g) (𝓝[<] 4) (𝓝 (action k n g 4)) := tu.congr' (by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0:ℝ)<4)] with y hy
    exact (action_factor k n hy.1 (by norm_num : (0:ℝ)<4) g (hi y hy.1 hy.2.le).1 (hi y hy.1 hy.2.le).2).symm)
  have t := (matrixAction (cR KWXprimeU0.PiCoord)).continuous.continuousAt.tendsto.comp ta
  simpa only [Function.comp_def,matrixAction_apply,action_at_top k n g h4.1] using t

theorem solve_nonzero (k : ℕ) (n : Lattice) (hn : n≠0) (g : ℝ→Vec) (hc : ContinuousOn g (Ioo 0 4))
    {B : ℝ} (hB : 0≤B) (hb : ∀ s ∈ Ioo (0:ℝ) 4, ‖g s‖≤B) :
    (∃ A : ℝ, 0≤A ∧ ∀ y ∈ Ioo (0:ℝ) 4, ‖action k n g y‖≤A) ∧
    (∀ y ∈ Ioo (0:ℝ) 4, HasDerivAt (action k n g)
      (((y⁻¹:ℝ):ℂ) • g y + (generator k n y).mulVec (action k n g y)) y) ∧
    Tendsto (fun y => (cR KWXprimeU0.PiCoord).mulVec (action k n g y)) (𝓝[<] 4) (𝓝 0) := by
  obtain ⟨A,hA,H⟩ := solution_bounds k n hn g hc hB hb
  have I (y : ℝ) (hy : 0<y) (h4 : y≤4) := (H y hy h4).1
  have J (y : ℝ) (hy : 0<y) (h4 : y≤4) := (H y hy h4).2.1
  exact ⟨⟨A,hA,fun y hy => (H y hy.1 hy.2.le).2.2⟩,fun y hy => action_deriv k n g hc
    (fun t ht ht' => ⟨I t ht ht',J t ht ht'⟩) hy,action_top_limit k n g (fun t ht ht' => ⟨I t ht ht',J t ht ht'⟩)⟩

end Input3AllPeriod
