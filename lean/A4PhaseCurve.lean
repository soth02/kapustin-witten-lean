import A4PhaseJet

noncomputable section
namespace KWA4PhaseCurve
open KWSU2Coordinates KWA4Quaternion KWA4QuaternionCurve KWA4PhaseGauge KWA4PhaseJet Set
local instance : NormedAddCommGroup Mat := Matrix.normedAddCommGroup
local instance : NormedSpace ℝ Mat := Matrix.normedSpace

theorem rotation_hasDerivWithinAt (c s : ℝ → ℝ) (v : ℝ → Vec)
    (xi : ℝ) (dv : Vec) (S : Set ℝ) (t : ℝ)
    (hc : HasDerivWithinAt c (-xi*s t) S t)
    (hs : HasDerivWithinAt s (xi*c t) S t)
    (hv : HasDerivWithinAt v dv S t) :
    HasDerivWithinAt (fun x => rotation (c x) (s x) (v x))
      (rotation (c t) (s t) dv+xi • bracket axis (rotation (c t) (s t) (v t))) S t := by
  apply hasDerivWithinAt_pi.mpr
  intro i
  have h0 := hasDerivWithinAt_pi.mp hv 0
  have h1 := hasDerivWithinAt_pi.mp hv 1
  have h2 := hasDerivWithinAt_pi.mp hv 2
  fin_cases i
  · simpa [rotation,axis,bracket] using h0
  · convert (hc.mul h1).sub (hs.mul h2) using 1
    simp [rotation,axis,bracket,Matrix.vecHead,Matrix.vecTail,Pi.smul_apply]
    ring
  · convert (hs.mul h1).add (hc.mul h2) using 1
    simp [rotation,axis,bracket,Matrix.vecHead,Matrix.vecTail,Pi.smul_apply]
    ring

theorem spin_regular_on {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E → ℝ) (v : E → Vec) (S : Set E)
    (ha : ContDiffOn ℝ 1 a S) (hv : ContDiffOn ℝ 1 v S) :
    ContDiffOn ℝ 1 (fun x => spin (a x) (v x)) S := by
  have hac := Complex.ofRealCLM.contDiff.comp_contDiffOn ha
  have hvc (i : Fin 3) := Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_pi.mp hv i)
  apply contDiffOn_pi.mpr; intro i
  apply contDiffOn_pi.mpr; intro j
  fin_cases i <;> fin_cases j
  · convert hac.sub (contDiffOn_const.mul (hvc 0)) using 1
    funext x; simp [spin,matrix]; ring
  · convert (hvc 1).neg.add (contDiffOn_const.mul (hvc 2)) using 1
    funext x; simp [spin,matrix]; ring
  · convert (hvc 1).add (contDiffOn_const.mul (hvc 2)) using 1
    funext x; simp [spin,matrix]; ring
  · convert hac.add (contDiffOn_const.mul (hvc 0)) using 1
    funext x; simp [spin,matrix]; ring

theorem rotation_regular_on {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c s : E → ℝ) (v : E → Vec) (S : Set E)
    (hc : ContDiffOn ℝ 1 c S) (hs : ContDiffOn ℝ 1 s S) (hv : ContDiffOn ℝ 1 v S) :
    ContDiffOn ℝ 1 (fun x => rotation (c x) (s x) (v x)) S := by
  apply contDiffOn_pi.mpr
  intro i
  fin_cases i
  · exact contDiffOn_pi.mp hv 0
  · exact (hc.mul (contDiffOn_pi.mp hv 1)).sub (hs.mul (contDiffOn_pi.mp hv 2))
  · exact (hs.mul (contDiffOn_pi.mp hv 1)).add (hc.mul (contDiffOn_pi.mp hv 2))

end KWA4PhaseCurve
