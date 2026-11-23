import Input3InteriorBranchEnvelope
import Input3AllPeriodForcingProfile
import Input3AllPeriodAction
open Set Filter MeasureTheory GmOffDiagSym159 GmAffineEntrySumNorm1301 Input3SeparatedKernel Input3AllPeriod
open KWTargetPerturbation KWMW268 KWMW272 KWFmu370 KWGraph545
open Input3AllPeriodSeparation (profile)
open Input3PhysicalKernel (pt)
open Input3OriginalProjectors (band slice_cont)
set_option autoImplicit false
noncomputable section
namespace Input3InteriorSmooth

def Propagates (k : ℕ) (U : Point→St) : Prop := ∀ n {y b : ℝ}, y∈band → b∈band → y<b →
  profile k U y n = -(branch false k n y b).mulVec (profile k U b n)

def Rapid (k : ℕ) (H : Lattice→ℝ) : Prop :=
  (∀ n, 0≤H n) ∧ ∀ m : ℕ, Summable (fun n => (1+radius k n)^m*H n)

theorem exp_sum (k : ℕ) (b : ℝ) (hb : 0<b) :
    Summable (fun n : Lattice => Real.exp (-b*radius k n)) := by
  obtain ⟨_,_,S⟩ := Input3UniformCollarSums.mass
  let m := min (4:ℝ) (4*b*scale k)
  have hm : 0<m := lt_min (by norm_num) (by have := scale_pos k;positivity)
  apply Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) _ (S m hm (min_le_left ..)).1
  intro n
  apply Real.exp_le_exp.mpr
  dsimp [radius]
  nlinarith only [mul_le_mul_of_nonneg_right (min_le_right (4:ℝ) (4*b*scale k)) (show 0≤lam n from Real.sqrt_nonneg _)]

theorem rapid_exp (k : ℕ) {g : ℝ} (hg : 0<g) : Rapid k (fun n => Real.exp (-g*radius k n)) := by
  refine ⟨fun _ => (Real.exp_pos _).le,?_⟩
  intro m
  let c := g/2
  have hc : 0<c := half_pos hg
  let D := (m.factorial:ℝ)/(c^m)*Real.exp c
  refine Summable.of_nonneg_of_le (fun n => by have := radius_nonneg k n;positivity) ?_ ((exp_sum k c hc).mul_left D)
  intro n
  let r := radius k n
  have hr : 0≤r := radius_nonneg .. 
  have hf := Real.pow_div_factorial_le_exp (c*(1+r)) (by positivity) m
  have hm : (1+r)^m≤ ((m.factorial:ℝ)/(c^m))*Real.exp (c*(1+r)) := by
    rw [mul_pow,div_le_iff₀ (by positivity)] at hf
    rwa [div_mul_eq_mul_div,le_div_iff₀ (pow_pos hc _),mul_comm ((1+r)^m),mul_comm (m.factorial:ℝ)]
  apply (mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le).trans_eq
  change _=D*Real.exp (-c*r)
  dsimp only [D]
  have eg : c*(1+r)+ -g*r = c+ -c*r := by dsimp [c];ring
  rw [mul_assoc,←Real.exp_add,eg,Real.exp_add,mul_assoc]

theorem slice_bound {k : ℕ} {U : Point→St} (hc : ContinuousOn U Slab) {b : ℝ} (hb : b∈band) :
    ∃ D : ℝ, 0≤D ∧ ∀ n, ‖profile k U b n‖≤D := by
  obtain ⟨B,hB⟩ := (isCompact_univ_pi (fun _ : Fin 3 => isCompact_Icc (a:= -a k) (b:=a k))).exists_bound_of_continuousOn
    (slice_cont U hc hb).continuousOn
  let C (l : Fin 24) := ‖((((2*a k)^3:ℝ)⁻¹:ℝ):ℂ)‖*(volume (CubeOrthogonality1160.Q (a k))).toReal*‖Input3SourceModes.coord l‖*|B|
  have hC (l : Fin 24) : 0≤C l := by dsimp [C];positivity
  refine ⟨∑ l,C l,Finset.sum_nonneg (fun l _ => hC l),fun n => (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg (fun l _ => hC l))).mpr (fun l => ?_)⟩
  apply LE.le.trans _ (Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ l))
  apply Input3AllPeriodRealization.coefficient_bound k l (-n)
  intro r hr
  exact (hB r (CubeOrthogonality1160.Q_subset _ hr)).trans (le_abs_self B)

theorem majorant {k : ℕ} {U : Point→St} (hc : ContinuousOn U Slab) (hP : Propagates k U)
    {a d b : ℝ} (ha : 0<a) (had : a<d) (hdb : d<b) (hb4 : b<4) :
    ∃ H, Rapid k H ∧ ∀ n y, y∈Ioo a d → ‖profile k U y n‖≤H n := by
  let c := min 1 (min a (4-b))
  have hc0 : 0<c := lt_min zero_lt_one (lt_min ha (by linarith))
  have hca : c≤a := (min_le_right ..).trans (min_le_left ..)
  have hcb : c≤4-b := (min_le_right ..).trans (min_le_right ..)
  obtain ⟨C,hC,H⟩ := high c hc0 ((min_le_left ..).trans_lt (by norm_num : (1:ℝ)<2))
  have hbb : b∈band := ⟨by linarith,hb4⟩
  obtain ⟨B,hB,hb⟩ := slice_bound (k:=k) hc hbb
  let g := (b-d)/2
  have hg : 0<g := by dsimp [g];linarith
  have hi : ∀ᶠ n : Lattice in cofinite, 1≤radius k n := by
    have h := (exp_sum k 1 zero_lt_one).tendsto_cofinite_zero.eventually_le_const (Real.exp_pos (-1))
    filter_upwards [h] with n hn
    have := Real.exp_le_exp.mp hn;linarith
  have L (n : Lattice) : ∃ A : ℝ, ∀ y∈Icc a d, N (branch false k n y b)≤A := by
    have hcont : ContinuousOn (fun y => N (branch false k n y b)) (Icc a d) := by
      unfold N
      apply continuousOn_finset_sum;intro i _
      apply continuousOn_finset_sum;intro j _
      intro y hy
      exact (branch_deriv false k n (ha.trans_le hy.1) b i j).continuousAt.norm.continuousWithinAt
    obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    exact ⟨A,fun y hy => (le_abs_self _).trans (hA y hy)⟩
  choose A hA using L
  let E (n : Lattice) := if 1≤radius k n then (C*B)*Real.exp (-g*radius k n) else max 0 (A n)*B
  have he0 (n : Lattice) : 0≤E n := by dsimp only [E];split_ifs <;> positivity
  refine ⟨E,⟨he0,?_⟩,?_⟩
  · intro m
    apply (((rapid_exp k hg).2 m).mul_left (C*B)).congr_cofinite
    filter_upwards [hi] with n hn
    simp only [E,if_pos hn];ring
  · intro n y hy
    rw [hP n ⟨by linarith [hy.1],by linarith [hy.2]⟩ hbb (hy.2.trans hdb),norm_neg]
    apply (N_vec ..).trans
    dsimp only [E]
    split_ifs with hn
    · have bound := H k n (hca.trans hy.1.le) (hy.2.trans hdb).le (by linarith) (by linarith) hn
      have he : Real.exp (-(b-y)*radius k n/2) ≤ Real.exp (-g*radius k n) := by
        apply Real.exp_le_exp.mpr;dsimp only [g];nlinarith [mul_nonneg (sub_nonneg.mpr hy.2.le) (radius_nonneg k n)]
      apply (mul_le_mul bound (hb n) (norm_nonneg _) (mul_nonneg hC.le (Real.exp_pos _).le)).trans
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hC.le) hB).trans_eq (by ring)
    · exact mul_le_mul ((hA n y ⟨hy.1.le,hy.2.le⟩).trans (le_max_right ..)) (hb n) (norm_nonneg _) (le_max_left ..)

end Input3InteriorSmooth
