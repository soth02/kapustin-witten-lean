import JointApproximation
import ApproximationSupport
import BentSupport
import Mathlib.Analysis.Calculus.MeanValue

set_option maxHeartbeats 2000000
noncomputable section
namespace KWPositiveHeightSource
open KWTargetPerturbation KWTargetApproximation KWTargetSource KWMinimumTarget
open Set Filter
open scoped Topology ContDiff

private theorem coord_smooth_at
    (f : Amplitude → Point → ℝ) (z : Amplitude × Point)
    (hf : ContDiffAt ℝ (∞ : WithTop ℕ∞) (Function.uncurry f) z) (axis : Fin 4) :
    ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (fun q : Amplitude × Point => KWStaticKWDerivatives.coordDeriv (f q.1) q.2 axis) z := by
  have hup : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun q : (Amplitude × Point) × ℝ => Function.update q.1.2 axis q.2) := by
    apply contDiff_pi.mpr
    intro i
    by_cases hi : i=axis
    · subst i
      simpa using (contDiff_snd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun q : (Amplitude × Point) × ℝ => q.2))
    · simpa [Function.update_of_ne hi] using
        ((contDiff_apply ℝ ℝ i).comp contDiff_fst.snd : ContDiff ℝ (∞ : WithTop ℕ∞)
          (fun q : (Amplitude × Point) × ℝ => q.1.2 i))
  have he : (z.1,Function.update z.2 axis (z.2 axis))=z := by simp
  have hh : ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (fun q : (Amplitude × Point) × ℝ => f q.1.1 (Function.update q.1.2 axis q.2)) (z,z.2 axis) := by
    have hf' : ContDiffAt ℝ (∞ : WithTop ℕ∞) (Function.uncurry f)
        (z.1,Function.update z.2 axis (z.2 axis)) := by simpa using hf
    have h := hf'.comp (z,z.2 axis) (contDiffAt_fst.fst.prodMk hup.contDiffAt)
    simpa using h
  have hg : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun q : Amplitude × Point => q.2 axis) z :=
    (contDiff_apply ℝ ℝ axis).contDiffAt.comp z contDiffAt_snd
  change ContDiffAt ℝ (∞ : WithTop ℕ∞)
    (Function.uncurry (fun q : Amplitude × Point => fun t : ℝ => f q.1 (Function.update q.2 axis t))) (z,z.2 axis) at hh
  have hdf : ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (fun q : Amplitude × Point => fderiv ℝ (fun t : ℝ => f q.1 (Function.update q.2 axis t)) (q.2 axis)) z :=
    hh.fderiv hg (by simp)
  have hd := hdf.clm_apply (contDiffAt_const (c := (1:ℝ)))
  simpa [KWStaticKWDerivatives.coordDeriv,KWStaticKWDerivatives.slice, fderiv_deriv] using hd
private theorem source_smooth_at
    (f : Amplitude → Correction) (z : Amplitude × Point)
    (hf : ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (fun q : Amplitude × Point => correctionValue (f q.1) q.2) z) :
    ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (fun q : Amplitude × Point => source (f q.1) q.2) z := by
  have hA : ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (fun q : Amplitude × Point => (f q.1).1 q.2) z := hf.fst
  have hP : ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (fun q : Amplitude × Point => (f q.1).2 q.2) z := hf.snd
  have hAk (i : Fin 4) (k : Fin 3) := ((contDiffAt_pi.mp hA) i |> contDiffAt_pi.mp) k
  have hPk (i : Fin 4) (k : Fin 3) := ((contDiffAt_pi.mp hP) i |> contDiffAt_pi.mp) k
  have hda (axis i : Fin 4) (k : Fin 3) :=
    coord_smooth_at (fun s p => (f s).1 p i k) z (hAk i k) axis
  have hdp (axis i : Fin 4) (k : Fin 3) :=
    coord_smooth_at (fun s p => (f s).2 p i k) z (hPk i k) axis
  apply contDiffAt_pi.mpr
  intro row
  apply contDiffAt_pi.mpr
  intro k
  fin_cases row <;> fin_cases k
  all_goals
    simp [source,KWStaticKWAlgebra.kwRow,KWStaticKWAlgebra.curvature,
      KWStaticKWAlgebra.exterior,KWStaticKWAlgebra.hodge,KWStaticKWAlgebra.codivergence,
      KWStaticKWAlgebra.bracket,KWStaticKWReconstruction.derivatives,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,
      Matrix.cons_val_succ,Pi.add_apply,Pi.sub_apply,Pi.neg_apply]
    simp only [Matrix.vecHead,Matrix.vecTail,KWStaticKWReconstruction.derivatives]
    repeat' first | apply ContDiffAt.add | apply ContDiffAt.sub | apply ContDiffAt.mul | apply ContDiffAt.neg | exact hAk _ _ | exact hPk _ _ | exact hda _ _ _ | exact hdp _ _ _
private theorem compact_parameter_bound
    (f : Amplitude → Point → SourceValue) (K : Set Point) (hK : IsCompact K)
    (rho : ℝ) (hrho : 0<rho)
    (hf : ∀s:Amplitude, ‖s‖<rho → ∀p∈K,
      ContDiffAt ℝ (∞ : WithTop ℕ∞) (Function.uncurry f) (s,p))
    (hz : ∀p∈K, f 0 p=0) :
    ∃C:ℝ, 0≤C ∧ ∃r:ℝ, 0<r ∧ ∀s:Amplitude, ‖s‖<r → ∀p∈K,
      ‖f s p‖≤C*‖s‖ := by
  let r := rho/2
  have hr : 0<r := by dsimp [r]; positivity
  have hrr : r<rho := by dsimp [r]; linarith
  have hder (z : Amplitude × Point) (hs : ‖z.1‖≤r) (hp : z.2∈K) :
      ContDiffAt ℝ (∞ : WithTop ℕ∞)
        (fun z : Amplitude × Point => fderiv ℝ (fun s => f s z.2) z.1) z := by
    have hh := hf z.1 (hs.trans_lt hrr) z.2 hp
    have hc : ContDiffAt ℝ (∞ : WithTop ℕ∞)
        (fun q : (Amplitude × Point) × Amplitude => f q.2 q.1.2) (z,z.1) :=
      hh.comp (z,z.1) (contDiffAt_snd.prodMk contDiffAt_fst.snd)
    exact hc.fderiv contDiffAt_fst (by simp)
  have hc : ContinuousOn (fun z : Amplitude × Point =>
      fderiv ℝ (fun s => f s z.2) z.1) (Metric.closedBall (0:Amplitude) r ×ˢ K) := by
    intro z hz
    apply (hder z ?_ hz.2).continuousAt.continuousWithinAt
    simpa [Metric.mem_closedBall,dist_zero_right] using hz.1
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:Amplitude) r |>.prod hK).exists_bound_of_continuousOn hc
  refine ⟨max B 0,le_max_right _ _,r,hr,?_⟩
  intro s hs p hp
  have hdiff (a : Amplitude) (ha : a∈Metric.closedBall (0:Amplitude) r) :
      DifferentiableAt ℝ (fun s => f s p) a := by
    have ha' : ‖a‖≤r := by simpa [Metric.mem_closedBall,dist_zero_right] using ha
    exact ((hf a (ha'.trans_lt hrr) p hp).comp a
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by norm_num)
  have hbnd (a : Amplitude) (ha : a∈Metric.closedBall (0:Amplitude) r) :
      ‖fderiv ℝ (fun s => f s p) a‖≤max B 0 :=
    (hB (a,p) ⟨ha,hp⟩).trans (le_max_left _ _)
  have hh := (convex_closedBall (0:Amplitude) r).norm_image_sub_le_of_norm_fderiv_le
    hdiff hbnd (Metric.mem_closedBall_self hr.le)
    (show s∈Metric.closedBall (0:Amplitude) r by simpa [Metric.mem_closedBall,dist_zero_right] using hs.le)
  simpa [hz p hp] using hh

/-- Actual Cartesian source smoothness, uniformly for small amplitudes on the
positive-height half-space. No source derivative or jet is a premise. -/
theorem source_joint_smooth (d : Data) (hd : ValidData d) (hs : ScalarSmooth d) :
    ∃rho:ℝ, 0<rho ∧ ∀s:Amplitude, amplitudeSize s<rho → ∀p:Point, p∈halfSpace →
      ContDiffAt ℝ (∞ : WithTop ℕ∞)
        (fun z : Amplitude × Point => approximationSource d z.1 z.2) (s,p) := by
  obtain ⟨rho,hrho,h⟩ := KWTargetJointApproximation.small_joint_approximation d hd hs
  refine ⟨rho,hrho,?_⟩
  intro s hs p hp
  exact source_smooth_at (approximation d) (s,p) (h s hs p hp)

private theorem norm_le_amplitude (s : Amplitude) : ‖s‖≤amplitudeSize s := by
  apply (pi_norm_le_iff_of_nonneg (by unfold amplitudeSize; positivity)).mpr
  intro i
  fin_cases i <;> simp only [Real.norm_eq_abs,amplitudeSize]
  · exact le_add_of_nonneg_right (abs_nonneg _)
  · exact le_add_of_nonneg_left (abs_nonneg _)

private theorem amplitude_le_norm (s : Amplitude) : amplitudeSize s≤2*‖s‖ := by
  have h0 := norm_le_pi_norm s 0
  have h1 := norm_le_pi_norm s 1
  simp only [Real.norm_eq_abs] at h0 h1
  unfold amplitudeSize
  linarith

/-- The genuine approximation source has a linear amplitude bound on every
compact positive-height set. Constants precede all amplitudes and points;
zero source at zero bending is proved from the supplied scalar PDE. -/
theorem compact_source_bound (d : Data) (hd : ValidData d) (hs : ScalarSmooth d)
    (hS1 : S1 d) (K : Set Point) (hK : IsCompact K) (hKhalf : K⊆halfSpace) :
    ∃C:ℝ, 0≤C ∧ ∃rho:ℝ, 0<rho ∧ ∀s:Amplitude, amplitudeSize s<rho →
      ∀p∈K, ‖approximationSource d s p‖≤C*amplitudeSize s := by
  obtain ⟨r,hr,hsource⟩ := source_joint_smooth d hd hs
  have hh : ∀s:Amplitude, ‖s‖<r/2 → ∀p∈K,
      ContDiffAt ℝ (∞ : WithTop ℕ∞)
        (Function.uncurry (approximationSource d)) (s,p) := by
    intro s hs p hp
    apply hsource s _ p (hKhalf hp)
    have h := amplitude_le_norm s
    linarith
  obtain ⟨C,hC,rho,hrho,hbound⟩ := compact_parameter_bound (approximationSource d)
    K hK (r/2) (by positivity) hh
    (fun p hp => approximationSource_zero d hs hS1 p (hKhalf hp))
  refine ⟨C,hC,rho,hrho,?_⟩
  intro s hs p hp
  exact (hbound s ((norm_le_amplitude s).trans_lt hs) p hp).trans
    (mul_le_mul_of_nonneg_left (norm_le_amplitude s) hC)

end KWPositiveHeightSource