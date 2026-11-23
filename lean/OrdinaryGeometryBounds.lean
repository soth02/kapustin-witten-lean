import OrdinaryGeometryRegularity
import Mathlib.Analysis.Calculus.MeanValue
noncomputable section
namespace KWOrdinaryGeometryBounds
open KWTargetApproximation KWTargetPerturbation KWMinimumTarget KWOrdinaryGeometryRegularity
open Set
open scoped ContDiff

/-- Actual geometry coefficients together with their canonical reference
Frechet derivative. Amplitude differentiation of this pair includes the
mixed amplitude/reference derivative. -/
def geometryJet (d : Data) (s : Amplitude) (p : Point) :=
  (coefficients d s p,fderiv ℝ (coefficients d s) p)

private theorem compact_parameter_package {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Amplitude → Point → E) (K : Set Point) (hK : IsCompact K)
    (rho : ℝ) (hrho : 0<rho)
    (hf : ∀s:Amplitude, ‖s‖<rho → ∀p∈K,
      ContDiffAt ℝ (∞ : WithTop ℕ∞) (Function.uncurry f) (s,p)) :
    ∃C:ℝ, 0≤C ∧ ∃r:ℝ, 0<r ∧ ∀s:Amplitude, ‖s‖<r → ∀p∈K,
      ‖f s p‖≤C ∧ ‖fderiv ℝ (fun a=>f a p) s‖≤C ∧
        ‖f s p-f 0 p‖≤C*‖s‖ := by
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
      (f z.1 z.2,fderiv ℝ (fun s => f s z.2) z.1))
        (Metric.closedBall (0:Amplitude) r ×ˢ K) := by
    intro z hz
    have hs : ‖z.1‖≤r := by simpa [Metric.mem_closedBall,dist_zero_right] using hz.1
    exact (((hf z.1 (hs.trans_lt hrr) z.2 hz.2).continuousAt).prodMk
      (hder z hs hz.2).continuousAt).continuousWithinAt
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:Amplitude) r |>.prod hK).exists_bound_of_continuousOn hc
  have hbnd (a : Amplitude) (ha : a∈Metric.closedBall (0:Amplitude) r) (p : Point) (hp : p∈K) :
      ‖f a p‖≤max B 0 ∧ ‖fderiv ℝ (fun s=>f s p) a‖≤max B 0 := by
    exact norm_prod_le_iff.mp ((hB (a,p) ⟨ha,hp⟩).trans (le_max_left _ _))
  refine ⟨max B 0,le_max_right _ _,r,hr,?_⟩
  intro s hs p hp
  have hsm : s∈Metric.closedBall (0:Amplitude) r := by
    simpa [Metric.mem_closedBall,dist_zero_right] using hs.le
  refine ⟨(hbnd s hsm p hp).1,(hbnd s hsm p hp).2,?_⟩
  have hdiff (a : Amplitude) (ha : a∈Metric.closedBall (0:Amplitude) r) :
      DifferentiableAt ℝ (fun s => f s p) a := by
    have ha' : ‖a‖≤r := by simpa [Metric.mem_closedBall,dist_zero_right] using ha
    exact ((hf a (ha'.trans_lt hrr) p hp).comp a
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by norm_num)
  have hh := (convex_closedBall (0:Amplitude) r).norm_image_sub_le_of_norm_fderiv_le
    hdiff (fun a ha=>(hbnd a ha p hp).2) (Metric.mem_closedBall_self hr.le) hsm
  simpa using hh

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

/-- Uniform bounds and linear parameter differences for literal inverse-frame
coefficients, their reference derivatives and their first amplitude variations.
The compact set may meet y=0: there are no singular field or scalar hypotheses.
Constants are selected before all amplitudes and reference points. -/
theorem compact_geometry_package (d : Data) (hd : ValidData d)
    (K : Set Point) (hK : IsCompact K) :
    ∃C:ℝ, 0≤C ∧ ∃rho:ℝ, 0<rho ∧ ∀s:Amplitude, amplitudeSize s<rho → ∀p∈K,
      ‖geometryJet d s p‖≤C ∧
      ‖fderiv ℝ (fun a=>geometryJet d a p) s‖≤C ∧
      ‖geometryJet d s p-geometryJet d 0 p‖≤C*amplitudeSize s := by
  obtain ⟨r1,hr1,h1⟩:=small_joint_coefficients d hd
  obtain ⟨r2,hr2,h2⟩:=small_joint_reference_jets d hd
  let r:=min r1 r2/2
  have hr : 0<r := by dsimp [r]; positivity
  have hh : ∀s:Amplitude, ‖s‖<r → ∀p∈K,
      ContDiffAt ℝ (∞ : WithTop ℕ∞) (Function.uncurry (geometryJet d)) (s,p) := by
    intro s hs p _
    have ha : amplitudeSize s<min r1 r2 := by
      have hn:=amplitude_le_norm s
      dsimp [r] at hs
      linarith
    exact (h1 s (ha.trans_le (min_le_left _ _)) p).prodMk
      (h2 s (ha.trans_le (min_le_right _ _)) p)
  obtain ⟨C,hC,rho,hrho,hbound⟩:=compact_parameter_package (geometryJet d) K hK r hr hh
  refine ⟨C,hC,rho,hrho,?_⟩
  intro s hs p hp
  obtain ⟨hb,hdiff,hsub⟩:=hbound s ((norm_le_amplitude s).trans_lt hs) p hp
  exact ⟨hb,hdiff,hsub.trans (mul_le_mul_of_nonneg_left (norm_le_amplitude s) hC)⟩
end KWOrdinaryGeometryBounds
