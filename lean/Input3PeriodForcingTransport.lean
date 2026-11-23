import Input3PeriodRhoTransport
import Input3AllPeriodModalReadout
open Set KWTargetPerturbation KWMW268 KWMW272 KWFmu370 KWGraph545
open Input3Period
open Input3AllPeriodSeparation (Space Label profile coefficient)
open Input3PhysicalKernel (pt pt_height)
open Input3SourceModes (coord)
open Input3OriginalProjectors (band)
set_option autoImplicit false
noncomputable section
namespace Input3PeriodApprox

theorem forcing_norm {l : ℕ} (f : F l) :
    0≤Nf l f ∧ RhoBound l (Nf l f) (fun p => p 3 • Fchart l f p) := by
  obtain ⟨U,_,_,eq,C,hC,hU⟩ := f.property
  have h := RhoBound_congr (fun p hp => congrArg (fun v : St => p 3 • v) (eq hp)) hU
  exact ⟨(NN_dominates hC h).1,rho_NN hC h⟩

theorem transport (k l : ℕ) (f : F l) :
    ∃ q : F k, EqOn (Fchart k q) (Fchart l f ∘ dilate k l) (Q0box k) ∧ Nf k q≤2*cost k l*Nf l f := by
  obtain ⟨U,hc,hp,he,_⟩ := f.property
  obtain ⟨hn,H⟩ := forcing_norm f
  have hU := RhoBound_congr (fun p hp => congrArg (fun v : St => p 3 • v) (he hp).symm) H
  have hρ := rho_dilate k hn hU
  obtain ⟨q,eq,_⟩ := forcing_of_field (U ∘ dilate k l) (hc.comp (continuous_dilate k l).continuousOn (slab_map k l))
    (periodic hp) (mul_nonneg (cost_pos k l).le hn) hρ
  refine ⟨q,fun p hp => (eq hp).trans (he (cell_map k l hp)),?_⟩
  have hq : RhoBound k (cost k l*Nf l f) (fun p => p 3 • Fchart k q p) :=
    RhoBound_congr (fun p hp => congrArg (fun v : St => p 3 • v) (eq hp).symm) hρ
  exact (NN_bound (mul_nonneg (cost_pos k l).le hn) hq).trans_eq (by ring)

theorem dilation_pt (k l : ℕ) (x : Space) (s : ℝ) : dilate k l (pt x s)=pt (ratio k l • x) s := by
  ext j
  refine Fin.lastCases rfl (fun i => ?_) j
  simp only [front,pt,Fin.snoc_castSucc,Pi.smul_apply,smul_eq_mul]

theorem profile_up {k : ℕ} (V U : Point→St) (he : EqOn V (U ∘ dilate k 0) (Q0box k))
    {s : ℝ} (hs : s∈band) (n : Label) : profile k V s n = profile 0 U s n := by
  funext l
  have ev (x : Space) (hx : x∈CubeOrthogonality1160.Q 3) :
      coord l (V (pt ((a k/3) • x) s)) = coord l (U (pt x s)) := by
    have hQ : pt x s∈Q0box 0 := ⟨by simpa [pt,a] using hx, by simpa only [pt_height] using hs⟩
    have R : ratio 0 k=a k/3 := by norm_num [ratio,a]
    have h := he (cell_map 0 k hQ)
    rw [Function.comp_apply,reverse,dilation_pt,R] at h
    rw [h]
  have hscale := Input3AllPeriodSeparation.coefficient_scaled (a_pos k) (fun x => coord l (V (pt x s))) (-n)
  change coefficient (a k) _ (-n) = coefficient (a 0) _ (-n)
  rw [←hscale,show a 0=3 by norm_num [a]]
  unfold Input3SmoothPeriodicTests.coefficient coefficient
  have hI : (∫ x in CubeOrthogonality1160.Q 3, CubeOrthogonality1160.phase 3 (-n) x * coord l (V (pt ((a k/3) • x) s))) =
    ∫ x in CubeOrthogonality1160.Q 3, CubeOrthogonality1160.phase 3 (-n) x * coord l (U (pt x s)) :=
    MeasureTheory.setIntegral_congr_fun (CubeOrthogonality1160.measurableSet_Q 3) (fun x hx => congrArg (fun c => CubeOrthogonality1160.phase 3 (-n) x*c) (ev x hx))
  rw [hI]
  norm_num

end Input3PeriodApprox
