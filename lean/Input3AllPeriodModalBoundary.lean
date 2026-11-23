import Input3AllPeriodOriginalODE
import Input3MomentLimits

open Set Filter MeasureTheory CubeOrthogonality1160 KWTargetPerturbation KWFmu370 KWMW268 KWGraph545
open Input3PhysicalKernel (pt pt_height)
open Input3OriginalProjectors (slice_cont band)
open Input3SourceModes (coord)
open KWXprimeU1 (TraceBC atHeight atHeight_y atHeight_tangential)
open GmOffDiagSym159 (cR)
open scoped BigOperators Matrix Topology
set_option autoImplicit false
noncomputable section
namespace Input3AllPeriodSeparation

theorem finite_cell (a : ℝ) : volume (Q a)<⊤ :=
  lt_of_le_of_lt (measure_mono (Q_subset a)) (isCompact_univ_pi (fun _ : Fin 3 => isCompact_Icc)).measure_lt_top

theorem phase_norm {a : ℝ} (ha : 0<a) (n : Label) (x : Space) : ‖phase a n x‖=1 := by
  let b := a/3
  have hb : b ≠ 0 := (div_pos ha (by norm_num)).ne'
  have he := phase_scaled ha n (b⁻¹ • x)
  change phase a n (b • b⁻¹ • x) = _ at he
  rw [smul_inv_smul₀ hb] at he
  rw [he,Input3SmoothPeriodicTests.phase_norm]

theorem inside (k : ℕ) {x : Space} (hx : x ∈ Q (a k)) {s : ℝ} (hs : s ∈ band) :
    pt x s ∈ Q0box k := ⟨by simpa only [pt,Fin.snoc_castSucc] using hx,by simpa only [pt_height] using hs⟩

/-- Uniform in source height and lattice mode, on the original unscaled fibre. -/
theorem profile_bounded (k : ℕ) (U : Point → St) {B : ℝ}
    (hB : ∀ p ∈ Q0box k, ‖U p‖ ≤ B) (l : Fin 24) :
    ∃ C : ℝ, ∀ s ∈ band, ∀ n, ‖profile k U s n l‖ ≤ C := by
  let A := a k
  let μ := volume.restrict (Q A)
  haveI : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact finite_cell _⟩
  let z : ℂ := (((2*A)^3 : ℝ)⁻¹ : ℝ)
  refine ⟨‖z‖*(∫ _ : Space, ‖coord l‖*B ∂μ),?_⟩
  intro s hs n
  change ‖z*(∫ x, phase A (-n) x * coord l (U (pt x s)) ∂μ)‖ ≤ _
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply norm_integral_le_of_norm_le (integrable_const _)
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Q A)] with x hx
  rw [norm_mul,phase_norm (a_pos k),one_mul]
  exact ((coord l).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hB _ (inside k hx hs)) (norm_nonneg _))

/-- Read the actual pointwise projected trace in Fourier coordinates. Only the original
state bound on the open chart is used as the dominated-convergence majorant. -/
theorem profile_top (k : ℕ) (U : Point → St) (hc : ContinuousOn U KWMW272.Slab)
    {B : ℝ} (hB : ∀ p ∈ Q0box k, ‖U p‖ ≤ B) (hT : TraceBC U) (n : Label) :
    Tendsto (fun s => (cR KWXprimeU0.PiCoord).mulVec (profile k U s n)) (𝓝[<] 4) (𝓝 0) := by
  let P := KWXprimeU0.PiPlus.toContinuousLinearMap
  let Z := fun p => P (U p)
  let A := a k
  let μ := volume.restrict (Q A)
  haveI : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact finite_cell _⟩
  have cZ : ContinuousOn Z KWMW272.Slab := P.continuous.comp_continuousOn hc
  have eq (s : ℝ) (hs : s ∈ band) :
      profile k Z s n = (cR KWXprimeU0.PiCoord).mulVec (profile k U s n) := by
    refine profile_matrix k KWXprimeU0.PiCoord KWXprimeU0.PiPlus (fun v => ?_) U hc hs n
    change KWXprimeU0.flat (KWXprimeU0.flat.symm _) = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  have hband : ∀ᶠ s : ℝ in 𝓝[<] 4, s ∈ band := Ioo_mem_nhdsLT (by norm_num)
  apply tendsto_pi_nhds.mpr
  intro l
  let F (s : ℝ) (x : Space) := phase A (-n) x * coord l (Z (pt x s))
  have ct (s : ℝ) (hs : s ∈ band) : Continuous (F s) :=
    (continuous_phase _ _).mul ((coord l).continuous.comp (slice_cont _ cZ hs))
  have H := tendsto_integral_filter_of_dominated_convergence (μ := μ) (F := F) (f := fun _ => (0:ℂ))
    (fun _ => ‖coord l‖*(‖P‖*B)) (hband.mono fun s hs => (ct s hs).aestronglyMeasurable)
    (hband.mono (fun s hs => ?_)) (integrable_const _) ?_
  · simp only [integral_zero] at H
    have HH := H.const_mul (((((2*A)^3:ℝ)⁻¹ : ℝ)):ℂ)
    rw [mul_zero] at HH
    apply HH.congr'
    filter_upwards [hband] with s hs using congrFun (eq s hs) l
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Q A)] with x hx
    change ‖phase A (-n) x * coord l (Z (pt x s))‖ ≤ _
    rw [norm_mul,phase_norm (a := A) (a_pos k),one_mul]
    apply ((coord l).le_opNorm _).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hB _ (inside k hx hs)) (norm_nonneg _))
  · apply Eventually.of_forall
    intro x
    have e (t : ℝ) : pt x t = atHeight x t := by
      funext i
      refine Fin.lastCases ((pt_height ..).trans (atHeight_y ..).symm) (fun j => ?_) i
      simp [pt,Fin.snoc_castSucc,atHeight_tangential]
    have ht := hT x
    rw [nhdsWithin_Ioo_eq_nhdsLT (by norm_num : (0:ℝ)<4)] at ht
    have h := ((coord l).continuous.tendsto 0).comp ht
    simpa only [F,Z,P,e,Function.comp_def,map_zero,mul_zero,LinearMap.coe_toContinuousLinearMap'] using h.const_mul (phase A (-n) x)

end Input3AllPeriodSeparation
