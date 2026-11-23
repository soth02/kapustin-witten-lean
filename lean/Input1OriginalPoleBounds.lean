import Input1PoleBound
import Input1Case23Numerators
import Input1StepAVanishing
set_option autoImplicit false
noncomputable section
open KWKerRealSourceBindCore717 KWKerRealRadialBind718 Input1StepAProjection
open Input1StepBSectors Input1Case23Numerators Input1Case2Quotient Input1UpperGraphGeometry1547
open Filter MeasureTheory KWISpecSourceCompletion735
open scoped Topology ContDiff
namespace Input1OriginalPoleBounds

private def betaCoord (j : Fin 3) : V →L[ℝ] ℂ :=
  (2:ℂ)⁻¹ • (Complex.ofRealCLM.comp (EuclideanSpace.proj ((6 : Fin 8),j)) +
    Complex.I • (Complex.ofRealCLM.comp (EuclideanSpace.proj ((3 : Fin 8),j))))
private def betaMinus : V →L[ℝ] ℂ := (2:ℂ)⁻¹ • (betaCoord 0 - Complex.I • betaCoord 1)
private theorem bc (j : Fin 3) (v : V) : betaCoord j v = beta v j := by
  change (2:ℂ)⁻¹ * ((v (6,j) : ℂ) + Complex.I * (v (3,j) : ℂ)) = _ / 2
  ring
private theorem bm (v : V) : betaMinus v = minus (beta v) := by
  simp only [betaMinus, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, smul_eq_mul,bc,minus,div_eq_mul_inv]
  ring

private theorem smoothQ : ContDiff ℝ ∞ modelQ :=
  (((EuclideanSpace.proj 0 : Space →L[ℝ] ℝ).contDiff.pow 2).add ((EuclideanSpace.proj 1).contDiff.pow 2)).add
    (contDiff_const.mul ((EuclideanSpace.proj 2).contDiff.pow 2))
private theorem smoothM : ContDiff ℝ ∞ multiplier :=
  Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul (EuclideanSpace.proj 2).contDiff).mul smoothQ)

private theorem m_scaling (c : ℝ) (q : Space) : multiplier (c • q) = ((c^3 : ℝ) : ℂ) * multiplier q := by
  simp [multiplier, modelQ, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Bounds at the north pole for each totalized scalar quotient, obtained from
the original smooth Xi₂ field and the actual first-order vertical equations. -/
theorem bounds (lambda : ℝ) (hl : (1/2 : ℝ) ≤ lambda) (hu : lambda ≤ (3/2 : ℝ))
    (zeta : SourceHS735) (f0 : Sphere → V) (hf : MemLp f0 2 area)
    (hclass : hf.toLp f0 = sourceInclusion735 zeta) (H : E → V)
    (hae : ∀ᵐ p ∂area, f0 p = H (diskCoordinates p))
    (hs : ContDiffOn ℝ ∞ (Input1SameClass.cone lambda H) {x : Space | 0 < x 2})
    (hXi : ∀ x : Space, 0 < x 2 → Xi2 (Input1SameClass.cone lambda H) x = 0) :
    let psi := Input1SameClass.cone lambda H
    (∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ x in 𝓝 (sigma 2), ∀ p : Sphere, x = p.val → p ∈ upper →
        ‖Input1Case23Numerators.W2 psi x / horizontal x^2‖ ≤ K) ∧
    (∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ x in 𝓝 (sigma 2), ∀ p : Sphere, x = p.val → p ∈ upper →
        ‖W3 psi x / horizontal x^2‖ ≤ K) := by
  let psi := Input1SameClass.cone lambda H
  have hP (x : Space) (hx : 0 < x 2) : P27 (psi x) = 0 := (P27_eq_zero_iff _).mpr
    (Input1StepAVanishing.stepA lambda hl hu zeta f0 hf hclass H hae hs hXi x hx)
  have hupen : IsOpen {x : Space | 0 < x 2} := isOpen_lt continuous_const (EuclideanSpace.proj (2 : Fin 3)).continuous
  have hd (x : Space) (hx : 0 < x 2) : DifferentiableAt ℝ psi x :=
    (hs.contDiffAt (hupen.mem_nhds hx)).differentiableAt (by simp)
  have hu2 : ContDiffOn ℝ ∞ (Input1Case23Numerators.W2 psi) {x : Space | 0 < x 2} := by
    change ContDiffOn ℝ ∞ (fun x => multiplier x * (sector2 (psi x)).2.2) _
    simp_rw [← amplitude_eq]
    exact smoothM.contDiffOn.mul (amplitude.contDiff.comp_contDiffOn hs)
  have hu3 : ContDiffOn ℝ ∞ (W3 psi) {x : Space | 0 < x 2} := by
    change ContDiffOn ℝ ∞ (fun x => (sector3 (psi x)).2.2) _
    simp_rw [← Input1Case23Vertical.middleAmplitude_eq]
    exact Input1Case23Vertical.middleAmplitude.contDiff.comp_contDiffOn hs
  have homo2 (c : ℝ) (hc : 0 < c) (x : Space) (_ : 0 < x 2) :
      Input1Case23Numerators.W2 psi (c • x) = c ^ (3-lambda) • Input1Case23Numerators.W2 psi x := by
    have sc := Input1StepAConeRows.cone_scaling lambda H c hc x
    change psi (c • x) = _ at sc
    simp only [Input1Case23Numerators.W2,m_scaling,sc,← amplitude_eq,map_smul,Complex.real_smul]
    rw [show (3:ℝ)-lambda = 3+(-lambda) by ring, Real.rpow_add hc, show c^(3:ℝ) = c^(3:ℕ) from Real.rpow_natCast c 3]
    push_cast
    ring
  have homo3 (c : ℝ) (hc : 0 < c) (x : Space) (_ : 0 < x 2) :
      W3 psi (c • x) = c^(-lambda) • W3 psi x := by
    simp only [W3, ← Input1Case23Vertical.middleAmplitude_eq,psi, Input1StepAConeRows.cone_scaling lambda H c hc,map_smul]
  have hn : 0 < (sigma 2) 2 := by simp [sigma]
  have hx : (sigma 2) 0 = 0 := by simp [sigma]
  have hy : (sigma 2) 1 = 0 := by simp [sigma]
  have hb2 : DifferentiableAt ℝ (B2 psi) (sigma 2) := by
    change DifferentiableAt ℝ (fun x => (2:ℂ) * beta (psi x) 2) _
    simp only [← bc]
    exact differentiableAt_const 2 |>.mul ((betaCoord 2).differentiableAt.comp _ (hd _ hn))
  have hb3 : DifferentiableAt ℝ (B3 psi) (sigma 2) := by
    change DifferentiableAt ℝ (fun x => ((4:ℂ) / ((2*x 2*modelQ x:ℝ):ℂ)) * minus (beta (psi x))) _
    have smoothDen : ContDiff ℝ ∞ (fun x : Space => ((2*x 2*modelQ x:ℝ):ℂ)) :=
      Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul (EuclideanSpace.proj 2).contDiff).mul smoothQ)
    have hnz : (((2*(sigma 2) 2*modelQ (sigma 2)):ℝ):ℂ) ≠ 0 := by
      exact_mod_cast (mul_ne_zero (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) hn.ne') (ne_of_gt (by unfold modelQ; positivity : 0 < modelQ (sigma 2))))
    simp only [← bm]
    have ha : DifferentiableAt ℝ (fun x : Space => ((2*x 2*modelQ x:ℝ):ℂ)) (sigma 2) := smoothDen.contDiffAt.differentiableAt (by simp)
    have hi : ContDiffAt ℂ ∞ (fun w : ℂ => w⁻¹) (((2*(sigma 2) 2*modelQ (sigma 2)):ℝ):ℂ) := contDiffAt_id.inv hnz
    have invd := ((hi.restrict_scalars ℝ).differentiableAt (by simp)).comp (sigma 2) ha
    have hdiv : DifferentiableAt ℝ (fun x : Space => (4:ℂ) / ((2*x 2*modelQ x:ℝ):ℂ)) (sigma 2) := by
      simpa only [div_eq_mul_inv,Function.comp_def] using (differentiableAt_const (4:ℂ)).mul invd
    exact hdiv.mul (betaMinus.differentiableAt.comp (sigma 2) (hd _ hn))
  have j2 := Input1AxisJets.axis_jet (3-lambda) (by linarith) (by linarith) _ _ hu2 homo2
    (fun x hx => vertical_case2 psi x hx (hd x hx) (hXi x hx) hP) _ hn hx hy hb2
  have j3 := Input1AxisJets.axis_jet (-lambda) (by linarith) (by linarith) _ _ hu3 homo3
    (fun x hx => vertical_case3 psi x hx (hd x hx) (hXi x hx) hP) _ hn hx hy hb3
  exact ⟨Input1PoleBound.quotient_bounded _ hu2 j2.1 j2.2, Input1PoleBound.quotient_bounded _ hu3 j3.1 j3.2⟩

end Input1OriginalPoleBounds
#print axioms Input1OriginalPoleBounds.bounds
