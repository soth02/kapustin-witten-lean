import Input3MovingOperators
import Input3MovingMask
open MeasureTheory Set KWTargetPerturbation Input3PhysicalKernel Input3Shell Input3SourceBand Input3HolderRadial Input3SeparatedKernel CubeOrthogonality1160 Input3NearSlope
set_option autoImplicit false
noncomputable section
namespace Input3HorizontalPath

noncomputable def step (p : Point) (j : Fin 3) (a t : ℝ) : Point := p+Pi.single j.castSucc (a*t)

theorem height (p : Point) (j : Fin 3) (a t : ℝ) : step p j a t 3=p 3 := by
  have h : (3:Fin 4)≠j.castSucc := (Fin.castSucc_ne_last j).symm
  simp [step,Pi.single_eq_of_ne h]
theorem zero (p : Point) (j : Fin 3) (a : ℝ) : step p j a 0=p := by simp [step]
theorem one (p : Point) (j : Fin 3) (a : ℝ) : step p j a 1=p+Pi.single j.castSucc a := by simp [step]
theorem slab {p : Point} (hp : p∈KWMW272.Slab) (j : Fin 3) (a t : ℝ) : step p j a t∈KWMW272.Slab := by
  simpa only [KWMW272.Slab,Set.mem_setOf_eq,height] using hp
theorem continuous_step (p : Point) (j : Fin 3) (a : ℝ) : Continuous (step p j a) :=
  continuous_const.add ((ContinuousLinearMap.single ℝ (fun _ : Fin 4 => ℝ) j.castSucc).continuous.comp (continuous_const.mul continuous_id))

theorem dist_bound (p : Point) (j : Fin 3) (a t u : ℝ) : dist (step p j a t) (step p j a u) ≤ |a*(t-u)| := by
  apply (dist_pi_le_iff (abs_nonneg _)).mpr
  intro k
  by_cases hk : k=j.castSucc
  · subst k;simp only [step,Pi.add_apply,Pi.single_eq_same,Real.dist_eq];rw [show p j.castSucc+a*t-(p j.castSucc+a*u)=a*(t-u) by ring]
  · simp only [step,Pi.add_apply,Pi.single_eq_of_ne hk,dist_self];exact abs_nonneg _

theorem radius_bound (p : Point) (j : Fin 3) (a : ℝ) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    rT (step p j a 1) (step p j a t)≤2*|a| := by
  apply (Input3FarCutoff.radius_bound _ _).trans
  apply mul_le_mul_of_nonneg_left ((dist_bound p j a 1 t).trans ?_) (by norm_num)
  rw [abs_mul,abs_of_nonneg (by linarith [ht.2] : 0≤1-t)]
  exact mul_le_of_le_one_right (abs_nonneg _) (by linarith [ht.1])

theorem continuous_pair_radius : Continuous (fun p : Point × Point => rT p.1 p.2) := by
  have h : LipschitzWith 4 (fun p : Point × Point => rT p.1 p.2) := LipschitzWith.of_dist_le_mul fun p q => by
    rw [Real.dist_eq,abs_le]
    have hp := radius_triangle p.1 q.1 p.2
    have hq := radius_triangle q.1 q.2 p.2
    have ht := radius_triangle q.1 p.1 q.2
    have hs := radius_triangle p.1 p.2 q.2
    rw [radius_symm q.1 p.1] at ht
    rw [radius_symm q.2 p.2] at hq
    have hd1 := Input3FarCutoff.radius_bound p.1 q.1
    have hd2 := Input3FarCutoff.radius_bound p.2 q.2
    have h1 : dist p.1 q.1≤dist p q := le_max_left _ _
    have h2 : dist p.2 q.2≤dist p q := le_max_right _ _
    norm_num only [NNReal.coe_ofNat]
    constructor <;> linarith
  exact h.continuous

theorem freq_joint (i : Fin 5) (k j : Fin 3) {p : Point} (hp : p∈KWMW272.Slab) (a : ℝ)
    {s : ℝ} (hs : 0<s) (hs4 : s<4) (hn : p 3≠s) :
    Continuous (fun v : ℝ × Space => freqOp i k (step p j a v.1) (pt v.2 s)) := by
  let L : Matrix (Fin 24) (Fin 24) ℝ →L[ℝ] Op := LinearMap.toContinuousLinearMap GmLiftAssy269.liftL269
  have hd : Continuous (fun z : ℝ × Space => disp (step p j a z.1) (pt z.2 s)) := by
    apply continuous_pi
    intro m
    simp only [disp,pt,Fin.snoc_castSucc]
    exact (((continuous_apply m.castSucc).comp (continuous_step p j a)).comp continuous_fst).sub ((continuous_apply m).comp continuous_snd)
  unfold freqOp
  simp only [height,pt_height]
  apply L.continuous.comp
  exact continuous_pi (fun u => continuous_pi (fun v => Complex.continuous_re.comp
    ((Input3MovingEntries.freq_cont i k hp.1 hp.2 hs hs4 hn u v).comp hd)))

theorem derivative (i : Fin 5) (j : Fin 3) {p q : Point} (hp : p∈KWMW272.Slab) (hq : q∈KWMW272.Slab)
    (hn : p 3≠q 3) (a t : ℝ) :
    HasDerivAt (fun u => physical i (step p j a u) q) (a • freqOp i j (step p j a t) q) t := by
  have hd := physical_horizontal i j (slab hp j a t) hq (by simpa only [height] using hn)
  have ha : HasDerivAt (fun u : ℝ => a*(u-t)) a t := by simpa using ((hasDerivAt_id t).sub_const t).const_mul a
  have h := hd.scomp_of_eq t ha (by simp)
  have he (u : ℝ) : step p j a t+Pi.single j.castSucc (a*(u-t))=step p j a u := by
    simp only [step,add_assoc,←Pi.single_add];congr 2;ring
  simpa only [Function.comp_def,he] using h

end Input3HorizontalPath
