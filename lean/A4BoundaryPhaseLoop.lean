import A4BoundaryPhaseDerivative

noncomputable section
namespace KWA4BoundaryPhase
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary Set

/-- The derivative is WITHIN the full closed segment, including its endpoints.
The rate is the literal phase covector on the actual segment velocity. -/
theorem loop_phase_derivatives (d : Data) (gamma : OrdinaryLoop d) (j : ℕ)
    (hj : j < gamma.count) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt (fun u => phaseC d (gamma.segment j u))
      (-localPhaseRate d gamma j t * phaseS d (gamma.segment j t)) (Icc 0 1) t ∧
    HasDerivWithinAt (fun u => phaseS d (gamma.segment j u))
      (localPhaseRate d gamma j t * phaseC d (gamma.segment j t)) (Icc 0 1) t := by
  let f : ℝ → ℝ := fun u => Pr d (extendPoint (gamma.segment j u) 0)
  let g : ℝ → ℝ := fun u => Pi d (extendPoint (gamma.segment j u) 0)
  let vx := (derivWithin (gamma.segment j) (Icc (0:ℝ) 1) t) 1
  let vw := (derivWithin (gamma.segment j) (Icc (0:ℝ) 1) t) 2
  let x := gamma.segment j t 1
  let w := gamma.segment j t 2
  let df := 2*x*vx-2*w*vw
  let dg := 2*vx*w+2*x*vw
  have hpath := ((gamma.regular j hj).differentiableOn le_rfl t ht).hasDerivWithinAt
  have hx := hasDerivWithinAt_pi.mp hpath 1
  have hw := hasDerivWithinAt_pi.mp hpath 2
  have hf : HasDerivWithinAt f df (Icc 0 1) t := by
    dsimp only [f]
    simp only [real_formula]
    convert ((hx.pow 2).sub (hw.pow 2)).sub_const (d.a^2) using 1
    dsimp [df,x,w,vx,vw]
    ring
  have hg : HasDerivWithinAt g dg (Icc 0 1) t := by
    dsimp only [g]
    simp only [imag_formula]
    convert (hx.const_mul 2).mul hw using 1
  have hcurve : HasDerivWithinAt (KWTargetStaticMonodromy.curve d gamma j)
      ((df : ℂ)+Complex.I*(dg : ℂ)) (Icc 0 1) t := by
    have hh := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt t hf).add
      ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt t hg).const_mul Complex.I)
    convert hh using 1
    funext u
    apply Complex.ext <;>
      simp [KWTargetStaticMonodromy.curve,f,g,real_formula,imag_formula,extendPoint,pow_two]
    all_goals ring
  have hn : 0 < f t^2+g t^2 := by
    have ha := gamma.avoids j hj t ht
    change 0 < Real.sqrt (f t^2+g t^2) at ha
    exact Real.sqrt_pos.mp ha
  have hr := KWTargetStaticMonodromy.phase_rate d gamma j hj t ht
  rw [KWTargetPhasePrimitive.logDerivative,
    hcurve.derivWithin (uniqueDiffOn_Icc_zero_one t ht)] at hr
  have hrate : localPhaseRate d gamma j t = (f t*dg-g t*df)/(f t^2+g t^2) := by
    rw [localPhaseRate,←hr]
    simp [Complex.div_im,Complex.normSq_apply,KWTargetStaticMonodromy.curve,
      f,g,real_formula,imag_formula,extendPoint,pow_two]
    ring
  have hh := KWA4BoundaryPhaseDerivative.normalized_pair_within f g df dg t (Icc 0 1) hf hg hn
  simpa only [phaseC,phaseS,boundaryModulus,hrate,f,g] using hh

end KWA4BoundaryPhase

