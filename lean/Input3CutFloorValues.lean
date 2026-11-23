import Input3CutCollarEnvelope
import Input3AllPeriodAction
open Set KWTargetPerturbation KWMW268 KWMW272 KWOneSided419 KWL0321 KWFmu370 KWGraph545
open Input3AllPeriodSeparation (Space Label profile coefficient cube_reconstruction periodic_slice phase_norm)
open Input3AllPeriod (branch radius generator)
open Input3PhysicalKernel (pt pt_height)
open Input3OriginalProjectors (band slice_cont)
open Input3SourceModes (coord)
open CubeOrthogonality1160 (phase)
open scoped Topology ComplexConjugate
set_option autoImplicit false
noncomputable section
namespace Input3CutEnergy

theorem profile_control {k : ℕ} {lam : ℝ} (hl : -1≤lam) {u : MState k}
    (hu : u∈XlamS1 k lam)
    (hd : ∀ n s, s∈band → HasDerivAt (fun t => profile k (lift k u) t n)
      ((generator k n s).mulVec (profile k (lift k u) s n)) s) :
    ∃ H : Label → ℝ, (∀ n, 0≤H n) ∧
      (∀ m : ℕ, Summable (fun n => (1+radius k n)^m*H n)) ∧
      ∀ n {y : ℝ}, 0<y → y≤1 → ‖profile k (lift k u) y n‖ ≤ y*H n := by
  obtain ⟨s,hs,hz,hf⟩ := good_radii hl hu
  obtain ⟨B,hB,bS,bN⟩ := smoothing k
  choose C hC using modal_bound hu
  let D := (∑ i : Fin 24, |C i|)*Real.sqrt (sliceMass k u 3)
  have hD : 0≤D := mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (Real.sqrt_nonneg _)
  have h3 : (3:ℝ)∈band := ⟨by norm_num,by norm_num⟩
  have hfix (n : Label) : ‖profile k (lift k u) 3 n‖ ≤ D := by
    apply (pi_norm_le_iff_of_nonneg hD).mpr
    intro i
    apply (hC i 3 h3 n).trans
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      (Finset.single_le_sum (fun j _ => abs_nonneg (C j)) (Finset.mem_univ i))) (Real.sqrt_nonneg _)
  refine ⟨fun n => B n*D,fun n => mul_nonneg (hB n) hD,fun m => by
      simpa only [mul_assoc] using (bS m).mul_right D,?_⟩
  intro n y hy hy1
  have ey := propagate (hd n) (fun j => ⟨(hs j).1,by linarith [(hs j).2]⟩) hz (hf n)
    (show y∈band from ⟨hy,by linarith⟩) h3
  rw [ey,norm_neg]
  apply (Input3AllPeriod.N_vec _ _).trans
  exact (mul_le_mul (bN n hy hy1) (hfix n) (norm_nonneg _) (mul_nonneg hy.le (hB n))).trans_eq (by ring)

/-- Absolute synthesis on the original quotient, in the actual physical state norm. -/
theorem synth_bound {k : ℕ} {U : Point→St} (hU : ContinuousOn U Slab) (hp : PeriodicInterior k U)
    {y : ℝ} (hy : y∈band) {H : Label→ℝ} (hs : Summable H)
    (hb : ∀ n, ‖profile k U y n‖≤H n) (x : Space) : ‖U (pt x y)‖ ≤ ∑' n, H n := by
  classical
  have hn (n : Label) : 0≤H n := (norm_nonneg _).trans (hb n)
  rw [←KWXprimeU0.norm_flat]
  apply (pi_norm_le_iff_of_nonneg (tsum_nonneg hn)).mpr
  intro i
  let f := fun r => coord i (U (pt r y))
  let b := coefficient (a k) f
  have hd (n : Label) : ‖b (-n)‖ ≤ H n := (norm_le_pi_norm (profile k U y n) i).trans (hb n)
  have hs' : Summable (fun n => b (-n)) := Summable.of_norm_bounded H hs hd
  have hb' : Summable b := ((Equiv.neg Label).summable_iff (f:=b)).1 hs'
  have HR := cube_reconstruction (a_pos k) f ((coord i).continuous.comp (slice_cont U hU hy))
    (periodic_slice hp hy i) hb' x
  let T := fun n : Label => b n*(starRingEnd ℂ) (phase (a k) n x)
  have HR' : HasSum (fun n => T (-n)) (f x) := ((Equiv.neg Label).hasSum_iff (f:=T)).2 HR
  have ht (n : Label) : ‖T (-n)‖≤H n := by
    rw [show ‖T (-n)‖=‖b (-n)‖ by simp [T,norm_mul,phase_norm (a_pos k)]]
    exact hd n
  change ‖KWXprimeU0.flat (U (pt x y)) i‖≤_
  calc
    _ = ‖f x‖ := (Complex.norm_real _).symm
    _ = ‖∑' n, T (-n)‖ := congrArg norm HR'.tsum_eq.symm
    _ ≤ ∑' n, H n := (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ht hs)).trans
      ((Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ht hs).tsum_le_tsum ht hs)

/-- True full-fibre linear vanishing at the singular face on each original period. -/
theorem floor_value_of_ode {k : ℕ} {lam : ℝ} (hl : -1≤lam) {u : MState k}
    (hu : u∈XlamS1 k lam)
    (hd : ∀ n s, s∈band → HasDerivAt (fun t => profile k (lift k u) t n)
      ((generator k n s).mulVec (profile k (lift k u) s n)) s) :
    ∃ C : ℝ, 0≤C ∧ ∀ x : Space, ∀ {y : ℝ}, 0<y → y≤1 → ‖lift k u (pt x y)‖ ≤ y*C := by
  obtain ⟨H,hH,hS,hb⟩ := profile_control hl hu hd
  have hsum : Summable H := by simpa using hS 0
  refine ⟨∑' n,H n,tsum_nonneg hH,?_⟩
  intro x y hy hy1
  simpa only [tsum_mul_left] using synth_bound hu.1.continuousOn (Input3Period.lift_per k u)
    (show y∈band from ⟨hy,by linarith⟩) (hsum.mul_left y) (fun n => hb n hy hy1) x

theorem true_floor_value (hIR : ImpCutRegStatements773.InteriorRegularity4) {k : ℕ} {lam : ℝ}
    (hl : -1≤lam) (hh : lam<1) {u : MState k} (hu : u∈KsetS1 k (PhysLm0 k) lam) :
    ∃ C : ℝ, 0≤C ∧ ∀ x : Space, ∀ {y : ℝ}, 0<y → y≤1 → ‖lift k u (pt x y)‖ ≤ y*C :=
  floor_value_of_ode hl hu.1 (fun n _ hs => true_ode hIR hh hu n hs)

end Input3CutEnergy
