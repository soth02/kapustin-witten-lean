import Input3OriginalFiniteInverse
import Input3SourceCentering

open MeasureTheory Set KWTargetPerturbation KWXprimeU1 KWFmu370 Input3PhysicalKernel
open Input3FiniteChart (Space angle)
open Input3SourceModes (coord)
open Input3OriginalProjectors Input3ImageData Input3FiniteDimg
open CubeOrthogonality1160 (phase)
open MWLitLprimeCLM775
open scoped BigOperators
set_option autoImplicit false
noncomputable section
namespace Input3FourierSeparation

theorem character_samples {n : Label} (hn : n ≠ 0) {t : Space} (ht : angle n t = Real.pi/2) (z : Space) :
    phase 3 n z = ((weight n 0 z : ℝ):ℂ)/2 + Complex.I*((weight n t z : ℝ):ℂ)/2 := by
  have h (x : Space) : weight n x z = 2*Real.cos (angle n x-angle n z) := by
    simp only [weight,MWLitSpModeContract784.modeKernel,if_neg hn,angle,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
  rw [Input3PairedImage.phase_trig n z 0,Input3FiniteChart.phase_pt,h,h,ht,
    show angle n 0 = 0 by simp [angle],zero_sub,Real.cos_neg,Real.cos_sub,Real.cos_pi_div_two,Real.sin_pi_div_two]
  push_cast
  ring

theorem zero_coeff (n : Label) (U : Point → St) (hc : ContinuousOn U KWMW272.Slab) {s : ℝ} (hs : s ∈ band)
    (hzero : ∀ r ∈ cell, moment n r U s = 0) (l : Fin 24) :
    Input3SmoothPeriodicTests.coefficient (fun z => coord l (U (pt z s))) n = 0 := by
  let f := fun z => coord l (U (pt z s))
  let w := fun x z : Space => weight n x z • f z
  have hi (x : Space) : IntegrableOn (w x) cell :=
    CubeOrthogonality1160.integrableOn_Q_of_continuous _ ((weight_cont n x).smul
      ((coord l).continuous.comp (slice_cont U hc hs)))
  have hw (r : Space) (hr : r ∈ cell) : ∫ z in cell, w r z = 0 := by
    have e := hzero r hr
    change (1/216:ℝ) • _ = 0 at e
    have v := (smul_eq_zero.mp e).resolve_left (by norm_num)
    have c := congrArg (coord l) v
    rw [map_zero,← (coord l).integral_comp_comm (slice_int n r U hc hs)] at c
    simpa only [w,f,map_smul] using c
  have h0 := hw 0 (fun _ => by norm_num)
  by_cases hn : n=0
  · subst n
    simpa [Input3SmoothPeriodicTests.coefficient,phase,weight,MWLitSpModeContract784.modeKernel,cell,w,f] using
      (congrArg (fun a : ℂ => (1/216:ℂ)*a) h0)
  · obtain ⟨t,htc,ht⟩ := Input3FiniteChart.interior_quarter n hn
    have he : (fun z => phase 3 n z * f z) = fun z => (1/2:ℂ)*w 0 z+(Complex.I/2)*w t z := by
      funext z
      rw [character_samples hn ht z]
      simp only [w,Complex.real_smul,smul_eq_mul]
      ring
    change (1/216:ℂ) * (∫ z in cell, phase 3 n z * f z) = 0
    rw [he,integral_add ((hi 0).const_mul _) ((hi t).const_mul _),integral_const_mul,integral_const_mul,h0,hw t htc]
    ring

/-- The paired real Fourier projections separate arbitrary original Xprime fields. -/
theorem all_modes_zero (P : Label → Xprime →ₗ[ℝ] Xprime) (hP : ProjectionChart P)
    (u : Xprime) (hu : ∀ n, P n u = 0) : u = 0 := by
  obtain ⟨U,hUC,hper,heu,_,_⟩ := u.property
  apply MWLitInputChartDetermination891.xprime_eq_of_chart
  intro p hp
  let s := p 3
  have hs : s ∈ band := hp.2
  let x : Space := fun j => p j.castSucc
  have ep : pt x s = p := by
    funext i
    refine Fin.lastCases (pt_height ..) (fun j => ?_) i
    exact Fin.snoc_castSucc ..
  have h0 (n : Label) (r : Space) (hr : r ∈ cell) : moment n r U s = 0 := by
    rw [← projected_sample n U u heu r hs,← hP n u (Input3FiniteChart.chart_pt hs hr),hu n]
    change KWHmu396.Tq 0 0 0 (pt r s) = 0
    simp
  have hc := hUC.continuousOn
  rw [← heu hp,← ep]
  apply KWXprimeU0.flat.injective
  funext l
  apply Complex.ofReal_injective
  let f := fun z : Space => coord l (U (pt z s))
  have hf : Continuous f := (coord l).continuous.comp (slice_cont U hc hs)
  have hfper (r : Space) (j : Fin 3) : f (r+Pi.single j (6:ℝ)) = f r := by
    dsimp only [f]
    rw [Input3SourceBand.pt_add]
    have h := hper (pt r s) ((pt_slab r s).2 hs) j
    simpa only [show 2*KWMW268.a 0 = 6 by norm_num [KWMW268.a]] using congrArg (coord l) h
  have hz : Input3SmoothPeriodicTests.coefficient f = 0 := funext (fun n => zero_coeff n U hc hs (h0 n) l)
  have h := Input3CubeTorus.cube_reconstruction f hf hfper (hz ▸ summable_zero) x
  rw [hz] at h
  have hx : f x = 0 := by
    simp only [Pi.zero_apply,zero_mul] at h
    exact h.unique hasSum_zero
  change f x = coord l (chart 0 (pt x s))
  change f x = coord l (KWHmu396.Tq 0 0 0 (pt x s))
  simpa using hx

/-- Any physical operator whose zero kernel is preserved by the actual horizontal
projections is injective once it is injective on finite modes. -/
theorem injective_of_projection_kernel (P : Label → Xprime →ₗ[ℝ] Xprime) (hP : ProjectionChart P)
    (hcomm : ∀ n (u : Xprime), Lprime u = 0 → Lprime (P n u) = 0) : Function.Injective Lprime := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  apply all_modes_zero P hP u
  intro n
  have hf : MWLitFiniteRangeApplication914.IsFinX (P n u) := by
    simpa using MWLitFiniteRangeApplication914.isFinX_of_ranges P hP {n} (fun _ => u)
  have hz : MWLitFiniteRangeApplication914.IsFinX (0:Xprime) := by
    simpa using MWLitFiniteRangeApplication914.isFinX_of_ranges P hP ∅ (fun _ => u)
  exact Input3OriginalFiniteInverse.injective_on_finite hf hz ((hcomm n u hu).trans (map_zero Lprime).symm)

end Input3FourierSeparation
