import KWBoundaryCorner
import KWBentCorner
import KWBentTrace

noncomputable section
open KWTargetApproximation KWTargetPerturbation KWTargetBoundary KWStaticKWAlgebra
open KWStaticKWReconstruction KWScalarCoordinateBridge
open scoped ContDiff

namespace KWChargeOneCorner

abbrev Chart := ℝ × Vec

private def X (d : Data) (j : Fin 2) (z : Chart) := center d j-center d (Fin.rev j)+z.1*z.2 0
private def W (z : Chart) := z.1*z.2 1
private def Y (z : Chart) := z.1*z.2 2
private def H (d : Data) (j : Fin 2) (z : Chart) := (X d j z)^2+(W z)^2

private def modelGradient (d : Data) (j : Fin 2) (z : Chart) : Vec :=
  ![z.2 2*z.2 0 + Y z*(X d j z/H d j z),
    z.2 2*z.2 1 + Y z*(W z/H d j z),1+(z.2 2)^2]

/-- The entire height-scaled phase-corrected model in normal coordinates. -/
def weightedModel (d : Data) (j : Fin 2) (z : Chart) : Fields × Fields :=
  (staticA (modelGradient d j z),staticPhi 1 (KWBoundaryCorner.transverseModel d j z).1
    (KWBoundaryCorner.transverseModel d j z).2 (modelGradient d j z))

private theorem scaled_gradient (d : Data) (ha : 0 < d.a) (j : Fin 2) (t R : ℝ)
    (n : Vec) (hr : 0 < R) (hs : R < d.a/4) (hn : n ∈ hemisphere) (k : Fin 3) :
    let p := knotPoint d j R (t,n)
    (R*n 2)*gradient (liftSpatial (KWKnotEquation.reference d j)) k p =
      modelGradient d j (R,n) k := by
  let p := knotPoint d j R (t,n)
  let z := spatialPoint p
  have hR := KWKnotJetAssembly.knot_point_radius d j R (t,n) hr hn
  have hy : 0 < p 3 := mul_pos hr hn.2
  have hreg : z ∈ KWKnotEquation.region d j :=
    KWKnotJetGeometry.small_radius_region d ha j p hy (hR.trans_lt hs)
  have hq : KWKnotEquation.fullSquare (center d j) z = R^2 :=
    (KWKnotValueGeometry.distance_square d j p).symm.trans (congrArg (fun x : ℝ => x^2) hR)
  let o := center d (Fin.rev j)
  have ho : KWTargetOrdinaryScalar.planarSquare o z = H d j (R,n) := by
    change (center d j+R*n 0-o)^2+(R*n 1)^2 = (center d j-o+R*n 0)^2+(R*n 1)^2
    ring
  have hpos : 0 < H d j (R,n) := ho ▸ hreg.2
  have hcoord (i : Fin 4) : HasDerivAt (fun a : ℝ => Function.update p k.succ a i)
      (if i=k.succ then 1 else 0) (p k.succ) := by
    by_cases e : i=k.succ
    · subst i; simpa using hasDerivAt_id (p k.succ)
    · simpa [Function.update_of_ne e,e] using hasDerivAt_const (p k.succ) (p i)
  have hheight := (hcoord 3).log (by simpa using hy.ne')
  have hother := (((hcoord 1).sub_const o).pow 2).add ((hcoord 2).pow 2)
  have hrad := (((((hcoord 1).sub_const (center d j)).pow 2).add ((hcoord 2).pow 2))).add ((hcoord 3).pow 2)
  have dh := hother.log (by simpa using hreg.2.ne' :
    (Function.update p k.succ (p k.succ) 1-o)^2+(Function.update p k.succ (p k.succ) 2)^2 ≠ 0)
  have dr := hrad.log (by simpa using (KWKnotEquation.full_square_positive (center d j) z hy).ne' :
    (Function.update p k.succ (p k.succ) 1-center d j)^2+(Function.update p k.succ (p k.succ) 2)^2+
      (Function.update p k.succ (p k.succ) 3)^2 ≠ 0)
  have he := (hheight.add ((dh.add dr).const_mul (1/2:ℝ))).deriv
  change (R*n 2)*deriv (fun a => KWKnotEquation.reference d j (spatialPoint (Function.update p k.succ a))) (p k.succ) = _
  rw [show deriv (fun a => KWKnotEquation.reference d j (spatialPoint (Function.update p k.succ a))) (p k.succ) = _ from he]
  simp only [Function.update_eq_self]
  have hother' : (p 1-o)^2+(p 2)^2 = H d j (R,n) := ho
  have hrad' : (p 1-center d j)^2+(p 2)^2+(p 3)^2 = R^2 := hq
  rw [hother',hrad']
  have hx : p 1-o = X d j (R,n) := by change center d j+R*n 0-o = center d j-o+R*n 0; ring
  have hx' : p 1-center d j = R*n 0 := add_sub_cancel_left _ _
  have hw : p 2 = R*n 1 := rfl
  have hb : p 3 = R*n 2 := rfl
  rw [hx,hx',hw,hb]
  fin_cases k <;> simp [modelGradient,W,Y] <;> field_simp [hr.ne',hn.2.ne',hpos.ne'] <;> ring

theorem model_agrees (d : Data) (ha : 0 < d.a) (j : Fin 2) (t R : ℝ)
    (n : Vec) (hr : 0 < R) (hs : R < d.a/4) (hn : n ∈ hemisphere) :
    (R*n 2) • correctionValue (KWBoundaryModel.model d j) (knotPoint d j R (t,n))
      = weightedModel d j (R,n) := by
  let p := knotPoint d j R (t,n)
  let m := liftSpatial (KWKnotEquation.reference d j)
  have grad (k : Fin 3) : R*n 2*gradient m k p = modelGradient d j (R,n) k :=
    scaled_gradient d ha j t R n hr hs hn k
  have hpair := KWBoundaryCorner.agrees d ha j t R n hr hs hn
  have hre : R*n 2*(Real.exp (-m p)*Pr d p) = (KWBoundaryCorner.transverseModel d j (R,n)).1 :=
    congrArg Prod.fst hpair.symm
  have him : R*n 2*(Real.exp (-m p)*KWTargetApproximation.Pi d p) = (KWBoundaryCorner.transverseModel d j (R,n)).2 :=
    congrArg Prod.snd hpair.symm
  change (R*n 2) • (staticA (fun k => gradient m k p),
    staticPhi (Real.exp (-m p)) (Pr d p) (KWTargetApproximation.Pi d p) (fun k => gradient m k p)) = _
  apply Prod.ext <;> funext i k <;> fin_cases i <;> fin_cases k <;>
    simp [weightedModel,staticA,staticPhi,Pi.smul_apply,smul_eq_mul,neg_mul,mul_neg,grad,hre,him]

private theorem front_pos (d : Data) (ha : 0 < d.a) (j : Fin 2) (n : Vec) :
    0 < H d j (0,n) := by
  have hc := KWKnotJetOtherFactor.center_nonzero d j ha
  simp [H,X,W,KWKnotJetOtherFactor.opposite_center]
  exact sq_pos_of_ne_zero (by intro h; apply hc; linarith)

/-- All model coefficients have a common analytic extension after multiplying by
height, across both vanishing boundary variables. -/
theorem model_analytic (d : Data) (ha : 0 < d.a) (j : Fin 2) (n₀ : Vec) :
    AnalyticAt ℝ (weightedModel d j) (0,n₀) := by
  let z₀ : Chart := (0,n₀)
  have h (i : Fin 3) : ContDiffAt ℝ ω (fun z : Chart => z.2 i) z₀ :=
    ((contDiff_apply ℝ ℝ i).comp contDiff_snd).contDiffAt
  have hx : ContDiffAt ℝ ω (X d j) z₀ := contDiffAt_const.add (contDiffAt_fst.mul (h 0))
  have hw : ContDiffAt ℝ ω W z₀ := contDiffAt_fst.mul (h 1)
  have hy : ContDiffAt ℝ ω Y z₀ := contDiffAt_fst.mul (h 2)
  have hH : ContDiffAt ℝ ω (H d j) z₀ := (hx.pow 2).add (hw.pow 2)
  have hpos := front_pos d ha j n₀
  have hden := hH.sqrt hpos.ne'
  have hd := (Real.sqrt_pos.mpr hpos).ne'
  have hre : ContDiffAt ℝ ω (fun z => (KWBoundaryCorner.transverseModel d j z).1) z₀ :=
    (((h 0).mul hx).sub ((h 1).mul hw)).div hden hd
  have him : ContDiffAt ℝ ω (fun z => (KWBoundaryCorner.transverseModel d j z).2) z₀ :=
    (((h 1).mul hx).add ((h 0).mul hw)).div hden hd
  have hg (i : Fin 3) : ContDiffAt ℝ ω (fun z => modelGradient d j z i) z₀ := by
    fin_cases i
    · exact ((h 2).mul (h 0)).add (hy.mul (hx.div hH hpos.ne'))
    · exact ((h 2).mul (h 1)).add (hy.mul (hw.div hH hpos.ne'))
    · exact contDiffAt_const.add ((h 2).pow 2)
  apply ContDiffAt.analyticAt
  apply ContDiffAt.prodMk <;> apply contDiffAt_pi.mpr <;> intro i <;> apply contDiffAt_pi.mpr <;> intro k
  all_goals
    fin_cases i <;> fin_cases k <;> simp [staticA,staticPhi] <;>
      first | exact contDiffAt_const | exact hg _ | exact (hg 0).neg |
        exact hre | exact him | exact him.neg

/-- The height-scaled explicit bent comparison pair in the Fermi frame. -/
def comparison (d : Data) (s : Amplitude) (j : Fin 2) (v : KWBentCorner.Chart) : Fields × Fields :=
  weightedModel d j v.2 + Y v.2 • KWBentCorner.spinExtension d s j v

theorem comparison_analytic (d : Data) (ha : 0 < d.a) (s : Amplitude) (j : Fin 2) (t : ℝ) (n : Vec) :
    AnalyticAt ℝ (fun z => comparison d s j (t,z)) (0,n) := by
  have hheight : ContDiffAt ℝ ω Y (0,n) :=
    contDiffAt_fst.mul ((contDiff_apply ℝ ℝ (2 : Fin 3)).comp contDiff_snd).contDiffAt
  exact ((model_analytic d ha j n).contDiffAt.add (hheight.smul
    (KWBentCorner.normal_analytic d ha s j t n).contDiffAt)).analyticAt

/-- Exact error against this explicit pair for the actual bent approximation. -/
theorem approximation_identity (d : Data) (hd : ValidData d) (s : Amplitude) (hg : ValidGeometry d s)
    (j : Fin 2) (t R : ℝ) (n : Vec) (hR : 0 < R) (hr : R < min d.r1 d.Y) (hn : n ∈ hemisphere) :
    let p := knotPoint d j R (t,n)
    (R*n 2) • knotRead d s j (approximation d s) p - comparison d s j (t,R,n) =
      (R*n 2) • correctionValue (subtractCorrection (staticBackground d) (KWBoundaryModel.model d j)) p := by
  let p := knotPoint d j R (t,n)
  have hsmall := (hr.trans_le (min_le_left _ _)).trans (hd.2.2.1.trans hd.2.2.2.1)
  have hm := model_agrees d hd.1 j t R n hR hsmall hn
  have hb := KWBentCorner.spin_agrees d hd s hg j (t,R,n) hR hr hn
  change (R*n 2) • knotRead d s j (approximation d s) p -
    (weightedModel d j (R,n)+(R*n 2) • KWBentCorner.spinExtension d s j (t,R,n)) = _
  rw [← hm,← hb]
  change _ = (R*n 2) • (correctionValue (staticBackground d) p - correctionValue (KWBoundaryModel.model d j) p)
  simp only [smul_sub]
  change (R*n 2) • knotRead d s j (approximation d s) p -
    ((R*n 2) • correctionValue (KWBoundaryModel.model d j) p +
     ((R*n 2) • knotRead d s j (approximation d s) p - (R*n 2) • correctionValue (staticBackground d) p)) = _
  abel

theorem comparison_smooth (d : Data) (hd : ValidData d) (s : Amplitude) (j : Fin 2)
    (t : ℝ) (n : Vec) :
    ContDiffAt ℝ (∞ : WithTop ℕ∞) (comparison d s j) (t,0,n) := by
  have h := (KWBentCorner.spin_smooth d hd s j).contDiffAt
    ((KWBentCorner.regularSet_open d hd s j).mem_nhds (KWBentCorner.front_mem d hd.1 s j t n))
  have hy : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun v : KWBentCorner.Chart => Y v.2) (t,0,n) :=
    (contDiff_fst.mul ((contDiff_apply ℝ ℝ (2 : Fin 3)).comp contDiff_snd)).contDiffAt.comp _ contDiffAt_snd
  have hm : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun v : KWBentCorner.Chart => weightedModel d j v.2) (t,0,n) :=
    (model_analytic d hd.1 j n).contDiffAt.comp (t,(0,n)) contDiffAt_snd
  exact hm.add (hy.smul h)

theorem comparison_front (d : Data) (ha : 0 < d.a) (s : Amplitude) (j : Fin 2)
    (t : ℝ) (n : Vec) : comparison d s j (t,0,n) = KWBentTrace.front j n := by
  have c := Input2KnotRecovery.phase_center d ha j
  have hc := mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) (KWKnotJetOtherFactor.center_nonzero d j ha)
  have part (x : ℝ) : x*(2*center d j)/|2*center d j| = Input2KnotRecovery.phaseSign j*x := by
    apply (div_eq_iff (abs_ne_zero.mpr hc)).mpr
    linear_combination x * c
  have phase : KWBoundaryCorner.transverseModel d j (0,n) =
      (Input2KnotRecovery.phaseSign j*n 0,Input2KnotRecovery.phaseSign j*n 1) := by
    change ((n 0*(center d j-center d (Fin.rev j)+0*n 0)-n 1*(0*n 1)) /
      Real.sqrt ((center d j-center d (Fin.rev j)+0*n 0)^2+(0*n 1)^2),
      (n 1*(center d j-center d (Fin.rev j)+0*n 0)+n 0*(0*n 1)) /
      Real.sqrt ((center d j-center d (Fin.rev j)+0*n 0)^2+(0*n 1)^2)) = _
    apply Prod.ext
    · simpa [KWKnotJetOtherFactor.opposite_center,← two_mul,Real.sqrt_sq_eq_abs] using part (n 0)
    · simpa [KWKnotJetOtherFactor.opposite_center,← two_mul,Real.sqrt_sq_eq_abs] using part (n 1)
  simp only [comparison,Y,zero_mul,zero_smul,add_zero,weightedModel,phase]
  change (staticA _,staticPhi 1 _ _ _) = _
  simp only [modelGradient,Y,zero_mul,zero_div,add_zero,KWBentTrace.front]
  rfl

end KWChargeOneCorner
