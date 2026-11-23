import Input3AllPeriodProfileRegularity
import Input3AllPeriodZeroMode

open Set MeasureTheory CubeOrthogonality1160 KWTargetPerturbation KWFmu370 KWMW268
open Input3PhysicalKernel (pt pt_height)
open Input3OriginalProjectors (slice_cont band dist_same)
open Input3SourceModes (coord)
open Input3AllPeriodSeparation (profile chartCoefficient coefficient phase_norm finite_cell inside)
open Input3AllPeriodRegularity (Profile)
open scoped BigOperators
set_option autoImplicit false
noncomputable section
namespace Input3AllPeriodRealization

theorem coefficient_bound (k : ℕ) (l : Fin 24) (n : Input3AllPeriodSeparation.Label)
    (V : Input3AllPeriodSeparation.Space → St) {B : ℝ}
    (hb : ∀ x ∈ Q (a k), ‖V x‖ ≤ B) :
    ‖coefficient (a k) (fun x => coord l (V x)) n‖ ≤
      (‖((((2*a k)^3 : ℝ)⁻¹ : ℝ):ℂ)‖ * (volume (Q (a k))).toReal * ‖coord l‖)*B := by
  let μ := volume.restrict (Q (a k))
  haveI : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact finite_cell _⟩
  let z : ℂ := (((2*a k)^3 : ℝ)⁻¹ : ℝ)
  change ‖z*(∫ x, phase _ n x * coord l (V x) ∂μ)‖ ≤ _
  rw [norm_mul]
  have H : ‖∫ x, phase (a k) n x * coord l (V x) ∂μ‖ ≤ ∫ _ : Input3AllPeriodSeparation.Space, ‖coord l‖*B ∂μ := by
    apply norm_integral_le_of_norm_le (integrable_const _)
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Q (a k))] with x hx
    rw [norm_mul,phase_norm (a_pos k),one_mul]
    exact ((coord l).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hb _ hx) (norm_nonneg _))
  apply (mul_le_mul_of_nonneg_left H (norm_nonneg z)).trans_eq
  simp only [integral_const,Measure.real,μ,Measure.restrict_apply_univ,smul_eq_mul,z]
  ring

/-- Uniform in lattice frequency; the Hölder scale is the original height, and only the
true period cell and its original Lebesgue coefficient occur. -/
theorem extraction_regular (k : ℕ) (U : Point → St) (hc : ContinuousOn U KWMW272.Slab)
    {B : ℝ} (hB : 0≤B) (hu : Input3Period.RhoBound k B U) :
    ∃ C : ℝ, 0≤C ∧ ∀ n, Profile C (fun s => profile k U s n) := by
  let D (l : Fin 24) := ‖((((2*a k)^3 : ℝ)⁻¹ : ℝ):ℂ)‖*(volume (Q (a k))).toReal*‖coord l‖
  let D₀ := ∑ l, D l
  have dpos (l : Fin 24) : 0≤D l := by dsimp [D]; positivity
  have dh (l : Fin 24) : D l ≤ D₀ := Finset.single_le_sum (fun i _ => dpos i) (Finset.mem_univ l)
  have d₀ : 0≤D₀ := Finset.sum_nonneg (fun i _ => dpos i)
  refine ⟨D₀*B,mul_nonneg d₀ hB,fun n => ⟨?_,?_⟩⟩
  · intro s hs
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg d₀ hB)).mpr
    intro l
    exact (coefficient_bound k l (-n) _ (fun x hx => hu.1 _ (inside k hx hs))).trans (mul_le_mul_of_nonneg_right (dh l) hB)
  · intro s hs t ht hd
    let r := (|s-t|/s)^(1/3:ℝ)
    have hr : 0≤r := Real.rpow_nonneg (div_nonneg (abs_nonneg _) hs.1.le) _
    change ‖profile k U s n-profile k U t n‖ ≤ D₀*B*r
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro l
    have ci (s : ℝ) (hs : s∈band) : IntegrableOn
        (fun x => phase (a k) (-n) x * coord l (U (pt x s))) (Q (a k)) :=
      integrableOn_Q_of_continuous _ ((continuous_phase _ _).mul ((coord l).continuous.comp (slice_cont U hc hs)))
    have eq : (profile k U s n-profile k U t n) l =
        coefficient (a k) (fun x => coord l (U (pt x s)-U (pt x t))) (-n) := by
      simp only [profile,chartCoefficient,coefficient,Pi.sub_apply,map_sub,mul_sub,integral_sub (ci s hs) (ci t ht)]
    rw [eq]
    apply (coefficient_bound k l (-n) _ (B:=B*r) ?_).trans
    · exact (mul_le_mul_of_nonneg_right (dh l) (mul_nonneg hB hr)).trans_eq (mul_assoc _ _ _).symm
    · intro x hx
      have H := hu.2 _ (inside k hx hs) _ (inside k hx ht) (by simpa only [dist_same,pt_height] using hd)
      simpa only [r,dist_same,pt_height] using H

theorem forcing_regular (k : ℕ) (f : Input3Period.F k) :
    ∃ C : ℝ, 0≤C ∧ ∀ n, Profile C (fun s => s • profile k (Input3Period.Fchart k f) s n) := by
  obtain ⟨R,hR,_,eq,B,hB,hb⟩ := f.property
  let U := fun p : Point => p 3 • R p
  obtain ⟨C,hC,h⟩ := extraction_regular k U ((continuous_apply 3).continuousOn.smul hR) hB hb
  have e (s : ℝ) (hs : s∈band) (n : Input3AllPeriodSeparation.Label) :
      profile k U s n = s • profile k (Input3Period.Fchart k f) s n := by
    funext l
    have H := Input3AllPeriodSeparation.chart_coefficient_congr eq hs l (-n)
    change coefficient (a k) (fun x => coord l ((pt x s) 3 • R (pt x s))) (-n) =
      s • chartCoefficient k _ s l (-n)
    simp only [pt_height,map_smul,Complex.real_smul]
    rw [Input3AllPeriodSeparation.coefficient_mul,← H]
    rfl
  refine ⟨C,hC,fun n => ⟨?_,?_⟩⟩
  · intro s hs
    simpa only [← e s hs n] using (h n).1 s hs
  · intro s hs t ht hd
    change ‖s • profile k _ s n-t • profile k _ t n‖ ≤ _
    rw [← e s hs n,← e t ht n]
    exact (h n).2 s hs t ht hd

end Input3AllPeriodRealization
