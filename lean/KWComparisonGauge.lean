import KWFiniteBoundary

noncomputable section
open KWTargetApproximation KWTargetPerturbation KWTargetBoundary KWMinimumTarget KWStaticKWAlgebra
open KWChargeOneCorner KWA3EuclideanCoordinates
open scoped ContDiff

namespace KWComparisonGauge

/-- Physical comparison in the inner Fermi collar of the selected strand. -/
def background (d : Data) (s : Amplitude) (j : Fin 2) : Correction :=
  approximation {d with scalar := KWKnotEquation.reference d j} s

/-- The explicit analytic comparison is the height-scaled Fermi read of a physical
field pair constructed with the released collar, cutoffs and connection. -/
theorem physical_comparison (d : Data) (hd : ValidData d) (s : Amplitude) (hg : ValidGeometry d s)
    (j : Fin 2) (t R : ℝ) (n : Vec) (hR : 0 < R) (hr : R < min d.r1 d.Y) (hn : n ∈ hemisphere) :
    let p := knotPoint d j R (t,n)
    (R*n 2) • knotRead d s j (background d s j) p = comparison d s j (t,R,n) := by
  let m := {d with scalar := KWKnotEquation.reference d j}
  let p := knotPoint d j R (t,n)
  have hb := KWBentCorner.spin_agrees m hd s hg j (t,R,n) hR hr hn
  change knotRead d s j (background d s j) p - correctionValue (KWBoundaryModel.model d j) p =
    KWBentCorner.spinExtension d s j (t,R,n) at hb
  have hm := KWChargeOneCorner.model_agrees d hd.1 j t R n hR
    ((hr.trans_le (min_le_left _ _)).trans (hd.2.2.1.trans hd.2.2.2.1)) hn
  change (R*n 2) • knotRead d s j (background d s j) p =
    weightedModel d j (R,n)+(R*n 2) • KWBentCorner.spinExtension d s j (t,R,n)
  rw [← hm,← hb,smul_sub]
  change _ = (R*n 2) • correctionValue (KWBoundaryModel.model d j) p +
    ((R*n 2) • knotRead d s j (background d s j) p - (R*n 2) • correctionValue (KWBoundaryModel.model d j) p)
  abel

private theorem read_sub (d : Data) (s : Amplitude) (j : Fin 2) (B M : Correction) (p : Point) :
    knotRead d s j (subtractCorrection B M) p = knotRead d s j B p - knotRead d s j M p := by
  have add := KWA3BoundaryDecayKnot.knotRead_add d s j (subtractCorrection B M) M p
  rw [show addCorrection (subtractCorrection B M) M = B from sub_add_cancel _ _] at add
  exact eq_sub_of_add_eq add.symm

/-- The physical background discrepancy is exactly as large as the straight
field discrepancy, in the Euclidean norm, before multiplication by height. -/
theorem background_error (d : Data) (hd : ValidData d) (s : Amplitude) (hg : ValidGeometry d s)
    (j : Fin 2) (t R : ℝ) (n : Vec) (hR : 0 < R) (hr : R < min d.r1 d.Y) (hn : n ∈ hemisphere) :
    let p := knotPoint d j R (t,n)
    ‖euclideanState (correctionValue (subtractCorrection (approximation d s) (background d s j))
      (fermiExtension d s j p))‖ =
      ‖euclideanState (correctionValue (subtractCorrection (staticBackground d) (KWBoundaryModel.model d j)) p)‖ := by
  let m := {d with scalar := KWKnotEquation.reference d j}
  let p := knotPoint d j R (t,n)
  have hB := KWBentCorner.spin_agrees d hd s hg j (t,R,n) hR hr hn
  have hM := KWBentCorner.spin_agrees m hd s hg j (t,R,n) hR hr hn
  change knotRead d s j (approximation d s) p - correctionValue (staticBackground d) p = _ at hB
  change knotRead d s j (background d s j) p - correctionValue (KWBoundaryModel.model d j) p =
    KWBentCorner.spinExtension d s j (t,R,n) at hM
  change ‖euclideanState (correctionValue _ (fermiExtension d s j p))‖ = _
  rw [← KWFiniteBoundary.fermi_norm,read_sub]
  apply congrArg (fun z : Fields × Fields => ‖euclideanState z‖)
  change _ = correctionValue (staticBackground d) p - correctionValue (KWBoundaryModel.model d j) p
  rw [sub_eq_iff_eq_add.mp hB,sub_eq_iff_eq_add.mp hM]
  abel

/-- Zeroth-order change of the gauge operator on a fixed physical correction. -/
def coupling (e v : Correction) (p : Point) : Vec :=
  ∑ i, (bracket (e.1 p i) (v.1 p i) + bracket (e.2 p i) (v.2 p i))

theorem change_background (B M v : Correction) (p : Point) :
    gaugeRow M v p = gaugeRow B v p - coupling (subtractCorrection B M) v p := by
  have sub (a b c : Vec) : bracket (a-b) c = bracket a c-bracket b c := by
    funext k
    fin_cases k <;> simp [bracket] <;> ring
  simp only [coupling,subtractCorrection,Prod.fst_sub,Prod.snd_sub,Pi.sub_apply,sub,
    Fin.sum_univ_four,gaugeRow,KWOperatorConjugation.gaugeS,KWOperatorConjugation.cov]
  abel

private theorem coupling_bound (e v : Correction) (p : Point) :
    ‖coupling e v p‖ ≤ 16*‖euclideanState (correctionValue e p)‖*‖euclideanState (correctionValue v p)‖ := by
  let E := ‖euclideanState (correctionValue e p)‖
  let V := ‖euclideanState (correctionValue v p)‖
  have br (x y : Fields) (hx : ‖x‖ ≤ E) (hy : ‖y‖ ≤ V) (i : Fin 4) :
      ‖bracket (x i) (y i)‖ ≤ 2*E*V := (KWC388.br_le x y i i).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hx (by norm_num)) hy (norm_nonneg _) (by dsimp [E]; positivity))
  calc
    _ ≤ ∑ i : Fin 4, ‖bracket (e.1 p i) (v.1 p i) + bracket (e.2 p i) (v.2 p i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 4, (2*E*V+2*E*V) := by
      apply Finset.sum_le_sum
      intro i _
      apply (norm_add_le _ _).trans
      exact add_le_add (br _ _ (KWA3BoundaryDecayOrdinaryFrames.correction_fst_le_euclidean e p)
        (KWA3BoundaryDecayOrdinaryFrames.correction_fst_le_euclidean v p) i)
        (br _ _ (KWA3BoundaryDecayOrdinaryFrames.correction_snd_le_euclidean e p)
        (KWA3BoundaryDecayOrdinaryFrames.correction_snd_le_euclidean v p) i)
    _ = _ := by change _ = 16*E*V; simp; ring

/-- On the actual branch the gauge row of its original correction in the explicit
background gains the factor y/R, relative to the size of the correction. -/
theorem correction_gauge (b : Fin 2 → ℝ → ℝ) (hd : ValidData (KWFixedProfiles.datum b))
    (s : Amplitude) (hg : ValidGeometry (KWFixedProfiles.datum b) s) (v : Correction)
    (gv : GaugeOn (KWFixedProfiles.datum b) s v) :
    let d := KWFixedProfiles.datum b
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (j : Fin 2) (t R : ℝ) (n : Vec), 0 < R →
      R < min (1/4) (min d.r1 d.Y) → n ∈ hemisphere →
      let q := fermiExtension d s j (knotPoint d j R (t,n))
      ‖gaugeRow (background d s j) v q‖ ≤ L*(n 2)*‖euclideanState (correctionValue v q)‖ := by
  let d := KWFixedProfiles.datum b
  obtain ⟨B,hB,est⟩ := KWBoundaryModel.static_field b
  refine ⟨16*B,by positivity,?_⟩
  intro j t R n hR hr hn
  let p := knotPoint d j R (t,n)
  let q := fermiExtension d s j p
  have hrad : distance d j p = R := KWKnotJetAssembly.knot_point_radius d j R (t,n) hR hn
  have hy : 0 < p 3 := mul_pos hR hn.2
  have hh := est j p hy (hrad.trans_lt (hr.trans_le (min_le_left _ _)))
  have hdif := background_error d hd s hg j t R n hR (hr.trans_le (min_le_right _ _)) hn
  let e := subtractCorrection (approximation d s) (background d s j)
  have he : ‖euclideanState (correctionValue e q)‖ ≤ B*(n 2) := by
    apply hdif.le.trans
    apply hh.trans
    change B*(R*n 2/distance d j p) ≤ _
    rw [hrad,mul_div_cancel_left₀ _ hR.ne']
  have hz := gv q hy
  change ‖gaugeRow (background d s j) v q‖ ≤ _
  rw [change_background (approximation d s),hz,zero_sub,norm_neg]
  apply (coupling_bound e v q).trans
  exact mul_le_mul_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_left he (show (0:ℝ) ≤ 16 by norm_num)] :
    16*‖euclideanState (correctionValue e q)‖ ≤ 16*B*n 2) (norm_nonneg _)

open KWStaticKWReconstruction KWScalarCoordinateBridge KWJointC2Reconstruction
open KWTargetFermiCoreGeometry KWTargetFermiSourceTransport
open Filter Set
open scoped Topology

private def differenceConnection (d : Data) (s : Amplitude) (j : Fin 2) (p : Point) : Fields :=
  rotateField (alpha d s j (p 0))⁻¹ (slope d s j (p 0)/alpha d s j (p 0))
    (staticA (fun k => gradient (U d) k p-gradient (liftSpatial (KWKnotEquation.reference d j)) k p))

private theorem difference_core (d : Data) (hd : ValidData d) (s : Amplitude) (hg : ValidGeometry d s)
    (j : Fin 2) (p : Point) (hp : boundaryPoint p ∈ core d j) (hy : p 3 ≤ d.Y) :
    (subtractCorrection (approximation d s) (background d s j)).1 (collarMap d s p) = differenceConnection d s j p := by
  let m := {d with scalar := KWKnotEquation.reference d j}
  have hB := congrArg Prod.fst (KWTargetFermiCorePullback.approximation_fields d hd s hg j p hp hy)
  have hM := congrArg Prod.fst (KWTargetFermiCorePullback.approximation_fields m hd s hg j p hp hy)
  change (approximation d s).1 (collarMap d s p) = _ at hB
  change (background d s j).1 (collarMap d s p) = _ at hM
  change (approximation d s).1 (collarMap d s p) - (background d s j).1 (collarMap d s p) = _
  rw [hB,hM]
  have rot (a b c : ℝ) (J g f : Vec) :
      rotateField a b (KWTargetFermiResidual.fermiA c J g) -
        rotateField a b (KWTargetFermiResidual.fermiA c J f) = rotateField a b (staticA (g-f)) := by
    funext i k
    fin_cases i <;> fin_cases k <;>
      simp [rotateField,KWTargetFermiResidual.fermiA,staticA,Pi.smul_apply,Matrix.vecHead,Matrix.vecTail] <;> ring
  exact rot _ _ _ _ (fun k => gradient (U d) k p) (fun k => gradient (U m) k p)

private theorem difference_smooth (d : Data) (hd : ValidData d) (hs : ScalarSmooth d)
    (s : Amplitude) (j : Fin 2) (p : Point) (hp : spatialPoint p ∈ KWKnotEquation.region d j) :
    ContDiffAt ℝ (∞ : WithTop ℕ∞) (differenceConnection d s j) p := by
  let m := KWKnotEquation.reference d j
  have sp : ContDiff ℝ (∞ : WithTop ℕ∞) spatialPoint :=
    (contDiff_apply ℝ ℝ (1:Fin 4)).prodMk ((contDiff_apply ℝ ℝ (2:Fin 4)).prodMk (contDiff_apply ℝ ℝ (3:Fin 4)))
  have hm := KWKnotEquation.reference_smooth d j _ hp
  have hgrad (i : Fin 3) : ContDiffAt ℝ (∞ : WithTop ℕ∞) (gradient (liftSpatial m) i) p := by
    have hder : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fderiv ℝ m) (spatialPoint p) := hm.fderiv_right (by simp)
    have hcomp : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun q => fderiv ℝ m (spatialPoint q) (direction i)) p :=
      (hder.comp p sp.contDiffAt).clm_apply contDiffAt_const
    apply hcomp.congr_of_eventuallyEq
    filter_upwards [sp.continuous.continuousAt.eventually ((KWKnotEquation.region_open d j).mem_nhds hp)] with q hq
    exact gradient_eq_fderiv m q i ((KWKnotEquation.reference_smooth d j _ hq).differentiableAt (by simp))
  have g (i : Fin 3) := (KWTargetJointApproximation.gradient_smooth_at d hs p hp.1 i).sub (hgrad i)
  have g' (i : Fin 3) := (hgrad i).sub (KWTargetJointApproximation.gradient_smooth_at d hs p hp.1 i)
  have hsl : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun q : Point => slope d s j (q 0)) p :=
    contDiffAt_const.mul (((contDiff_infty_iff_deriv.mp (hd.2.2.2.2.2.1 j).1).2.comp
      (contDiff_apply ℝ ℝ 0)).contDiffAt)
  have ha : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun q : Point => alpha d s j (q 0)) p :=
    (contDiffAt_const.add (hsl.pow 2)).sqrt (by positivity)
  have hn : alpha d s j (p 0) ≠ 0 := by unfold alpha; positivity
  have hv := ha.inv hn
  have hb := hsl.div ha hn
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro k
  fin_cases i <;> fin_cases k <;> simp [differenceConnection,rotateField,staticA,Pi.smul_apply] <;>
    first | exact contDiffAt_const | exact g _ | exact hb.mul (g 0) | exact (hv.mul (g 0)).neg |
      exact hv.mul (g' 0) | exact (hb.mul (g' 0)).neg

private theorem difference_differentiable (d : Data) (hd : ValidData d) (hs : ScalarSmooth d)
    (s : Amplitude) (hg : ValidGeometry d s) (j : Fin 2) (p : Point)
    (hcore : boundaryPoint p ∈ core d j) (hy : p 3 < d.Y) (hp : spatialPoint p ∈ KWKnotEquation.region d j) :
    DifferentiableAt ℝ (subtractCorrection (approximation d s) (background d s j)).1 (collarMap d s p) := by
  let inv := Function.invFun (collarMap d s)
  let q := collarMap d s p
  have hi : inv q = p := Function.leftInverse_invFun hg.1.1 p
  have cb : Continuous (boundaryPoint : Point → BoundaryPoint) := by
    unfold boundaryPoint
    apply continuous_pi
    intro i
    fin_cases i <;> exact continuous_apply _
  have cont : Tendsto inv (𝓝 q) (𝓝 p) := hi ▸ hg.2.2.2.1.continuous.continuousAt (x := q)
  have hloc : (subtractCorrection (approximation d s) (background d s j)).1 =ᶠ[𝓝 q]
      (differenceConnection d s j ∘ inv) := by
    filter_upwards [cont.eventually (((core_open d j).preimage cb).mem_nhds hcore),
      cont.eventually ((isOpen_lt (continuous_apply 3) continuous_const).mem_nhds hy)] with x hx hh
    have h := difference_core d hd s hg j (inv x) hx hh.le
    simpa only [show collarMap d s (inv x) = x from Function.rightInverse_invFun hg.1.2 x] using h
  have hdiff := (difference_smooth d hd hs s j p hp).differentiableAt (by simp)
  rw [← hi] at hdiff
  exact (hdiff.comp q (hg.2.2.2.1.differentiable (by simp) q)).congr_of_eventuallyEq hloc

private theorem gauge_add (M E v : Correction) (q : Point)
    (hE : DifferentiableAt ℝ E.1 q) (hv : DifferentiableAt ℝ v.1 q) :
    gaugeRow M (addCorrection E v) q = gaugeRow M E q + gaugeRow M v q := by
  have hder := KWL0321.derivatives_add' E.1 v.1 q hE hv
  have add (u w z : Vec) : bracket u (w+z) = bracket u w+bracket u z := by
    funext k; fin_cases k <;> simp [bracket] <;> ring
  simp only [gaugeRow,addCorrection,Prod.fst_add,Prod.snd_add,Pi.add_apply,hder,
    KWOperatorConjugation.gaugeS,KWOperatorConjugation.cov,add]
  abel

/-- Exact relative gauge row for the full physical error. The first term is
the background error's own gauge row; the nonlinear correction contributes the
explicit zeroth-order commutator. Both derivatives here are physical derivatives. -/
theorem full_gauge (d : Data) (hd : ValidData d) (hs : ScalarSmooth d)
    (s : Amplitude) (hg : ValidGeometry d s) (ν C : ℝ) (v : Correction) (good : Good d ν C s v)
    (j : Fin 2) (t R : ℝ) (n : Vec) (hR : 0 < R) (hr : R < min d.r1 d.Y) (hn : n ∈ hemisphere) :
    let q := fermiExtension d s j (knotPoint d j R (t,n))
    let B := approximation d s
    let M := background d s j
    let E := subtractCorrection B M
    gaugeRow M (subtractCorrection (addCorrection B v) M) q = gaugeRow M E q-coupling E v q := by
  let p := knotPoint d j R (t,n)
  let q := fermiExtension d s j p
  let B := approximation d s
  let M := background d s j
  let E := subtractCorrection B M
  have hp := KWA3ApproximationKnotBound.knotPoint_core d hd j R hR (hr.trans_le (min_le_left _ _)) (t,n) hn
  have hrad : distance d j p = R := KWKnotJetAssembly.knot_point_radius d j R (t,n) hR hn
  have hy : 0 < p 3 := mul_pos hR hn.2
  have hY : p 3 < d.Y := (KWKnotJetGeometry.height_le_distance d j p hy).trans_lt
    (hrad.trans_lt (hr.trans_le (min_le_right _ _)))
  have hloc := KWKnotJetGeometry.small_radius_region d hd.1 j p hy
    (hrad.trans_lt ((hr.trans_le (min_le_left _ _)).trans (hd.2.2.1.trans hd.2.2.2.1)))
  have hq : q = collarMap d s p := by
    change extendPoint (fermiMap d s j (boundaryPoint p)) (p 3) = extendPoint (psi d s (boundaryPoint p)) (p 3)
    rw [KWTargetFermiCoreGeometry.psi_eq_fermi d hd s j _ hp]
  have hE : DifferentiableAt ℝ E.1 q := hq ▸ difference_differentiable d hd hs s hg j p hp hY hloc
  have hhalf : q ∈ halfSpace := hy
  have hsm := good.1.contDiffAt ((isOpen_lt continuous_const (continuous_apply 3) : IsOpen halfSpace).mem_nhds hhalf)
  have hv : DifferentiableAt ℝ v.1 q := hsm.fst.differentiableAt (by simp)
  have hz := good.2.2.2.2.1 q hhalf
  change gaugeRow M (subtractCorrection (addCorrection B v) M) q = gaugeRow M E q-coupling E v q
  rw [show subtractCorrection (addCorrection B v) M = addCorrection E v by
    change B+v-M = (B-M)+v; abel, gauge_add M E v q hE hv,change_background B M v,hz,zero_sub,sub_eq_add_neg]

/-- Difference between the full comparison-gauge row and the row of the background
discrepancy alone, controlled at physical points on the entire hemisphere. -/
def DefectBound (d : Data) (s : Amplitude) (v : Correction) : Prop :=
  ∃ L : ℝ, 0 ≤ L ∧ ∀ (j : Fin 2) (t R : ℝ) (n : Vec), 0 < R →
    R < min (1/4) (min d.r1 d.Y) → n ∈ hemisphere →
    let q := fermiExtension d s j (knotPoint d j R (t,n))
    let B := approximation d s
    let M := background d s j
    ‖gaugeRow M (subtractCorrection (addCorrection B v) M) q -
      gaugeRow M (subtractCorrection B M) q‖ ≤ L*(n 2)*‖euclideanState (correctionValue v q)‖

theorem full_defect (b : Fin 2 → ℝ → ℝ) (hd : ValidData (KWFixedProfiles.datum b))
    (s : Amplitude) (hg : ValidGeometry (KWFixedProfiles.datum b) s) (ν C : ℝ) (v : Correction)
    (good : Good (KWFixedProfiles.datum b) ν C s v) : DefectBound (KWFixedProfiles.datum b) s v := by
  let d := KWFixedProfiles.datum b
  obtain ⟨L,hL,bound⟩ := correction_gauge b hd s hg v good.2.2.2.2.1
  refine ⟨L,hL,?_⟩
  intro j t R n hR hr hn
  let q := fermiExtension d s j (knotPoint d j R (t,n))
  let B := approximation d s
  let M := background d s j
  let E := subtractCorrection B M
  have h := full_gauge d hd KWReferenceCurvature.scalar_data.1 s hg ν C v good j t R n hR
    (hr.trans_le (min_le_right _ _)) hn
  have gz : gaugeRow B v q = 0 := good.2.2.2.2.1 q (mul_pos hR hn.2)
  have hv := bound j t R n hR hr hn
  change ‖gaugeRow M v q‖ ≤ _ at hv
  rw [change_background B M v,gz,zero_sub,norm_neg] at hv
  change ‖gaugeRow M (subtractCorrection (addCorrection B v) M) q - gaugeRow M E q‖ ≤ _
  rw [h]
  have e : gaugeRow M E q-coupling E v q-gaugeRow M E q = -coupling E v q := by abel
  rw [e,norm_neg]
  exact hv

theorem fixed_profiles (b : Fin 2 → ℝ → ℝ)
    (hb : ∀ j, ContDiff ℝ (∞ : WithTop ℕ∞) (b j) ∧ HasCompactSupport (b j)) :
    let d := KWFixedProfiles.datum b
    ∃ ν : ℝ, 0 < ν ∧ ν < 1/4 ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ ρ : ℝ, 0 < ρ ∧ ∃ r : ℝ,
      0 < r ∧ C*ρ ≤ r ∧ ∀ s : Amplitude, amplitudeSize s < ρ →
        ValidGeometry d s ∧ Unique d r s ∧ ∃ v : Correction,
          Good d ν C s v ∧ KWBentTrace.HasTrace d s v ∧
            KWFiniteBoundary.ExplicitEstimate d s v ν ∧ DefectBound d s v := by
  obtain ⟨ν,hn,hq,C,hC,ρ,hρ,r,hr,ball,solve⟩ := KWFiniteBoundary.fixed_profiles b hb
  obtain ⟨ha,hr₁,hr₂,hsep,hY,_,tail⟩ := KWDataExist212.withScalar_valid KWReferenceCurvature.scalar
  have hd : ValidData (KWFixedProfiles.datum b) := ⟨ha,hr₁,hr₂,hsep,hY,hb,tail⟩
  refine ⟨ν,hn,hq,C,hC,ρ,hρ,r,hr,ball,?_⟩
  intro s hs
  obtain ⟨geo,uniq,v,good,tr,explicit⟩ := solve s hs
  exact ⟨geo,uniq,v,good,tr,explicit,full_defect b hd s geo ν C v good⟩

end KWComparisonGauge
