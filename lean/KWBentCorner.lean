import A3ApproximationKnotBound
import FermiConnectionJets
import KnotJetAssembly

noncomputable section
open KWTargetApproximation KWTargetPerturbation KWTargetBoundary KWStaticKWAlgebra
open KWTargetFermiCoreGeometry KWTargetFermiCoreFields KWA3ApproximationKnotFrame
open scoped ContDiff

namespace KWBentCorner

/-- Strand parameter, normal radius and the three ambient angular coordinates. -/
abbrev Chart := ℝ × ℝ × (Fin 3 → ℝ)

def point (d : Data) (j : Fin 2) (v : Chart) : Point :=
  knotPoint d j v.2.1 (v.1,v.2.2)

private def otherX (d : Data) (j : Fin 2) (v : Chart) : ℝ :=
  center d j-center d (Fin.rev j)+v.2.1*v.2.2 0
private def w (v : Chart) : ℝ := v.2.1*v.2.2 1
private def y (v : Chart) : ℝ := v.2.1*v.2.2 2

/-- Opposite-root squared three-dimensional distance, including the height. -/
def otherSquare (d : Data) (j : Fin 2) (v : Chart) : ℝ :=
  (otherX d j v)^2+(w v)^2+(y v)^2

private def numerator (d : Data) (j : Fin 2) (v : Chart) : Vec :=
  ![0,v.2.2 0*otherX d j v-v.2.2 1*w v, v.2.2 1*otherX d j v+v.2.2 0*w v]

/-- Smooth candidate for the entire unscaled field added by the moving frame. -/
def spinExtension (d : Data) (s : Amplitude) (j : Fin 2) (v : Chart) : Fields × Fields :=
  (![(-coreCoefficient d s j (point d j v)) •
    ((Real.sqrt (otherSquare d j v))⁻¹ • numerator d j v),0,0,0],0)

def regularSet (d : Data) (s : Amplitude) (j : Fin 2) : Set Chart :=
  {v | 0 < otherSquare d j v ∧ 1-curvature d s j v.1*w v ≠ 0}

private theorem angular {m : WithTop ℕ∞} (i : Fin 3) : ContDiff ℝ m (fun v : Chart => v.2.2 i) :=
  (contDiff_apply ℝ ℝ i).comp (contDiff_snd.comp contDiff_snd)

private theorem offset {m : WithTop ℕ∞} (i : Fin 3) : ContDiff ℝ m (fun v : Chart => v.2.1*v.2.2 i) :=
  (contDiff_fst.comp contDiff_snd).mul (angular i)

private theorem point_smooth (d : Data) (j : Fin 2) : ContDiff ℝ (∞ : WithTop ℕ∞) (point d j) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact contDiff_fst
  · exact contDiff_const.add (offset 0)
  · exact offset 1
  · exact offset 2

private theorem square_smooth {m : WithTop ℕ∞} (d : Data) (j : Fin 2) : ContDiff ℝ m (otherSquare d j) := by
  exact (((contDiff_const.add (offset 0)).pow 2).add ((offset 1).pow 2)).add ((offset 2).pow 2)

private theorem curvature_smooth (d : Data) (hd : ValidData d) (s : Amplitude) (j : Fin 2) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (curvature d s j) := by
  have hf := (hd.2.2.2.2.2.1 j).1
  have h₁ := (contDiff_infty_iff_deriv.mp hf).2
  have h₂ := (contDiff_infty_iff_deriv.mp h₁).2
  have hα : ContDiff ℝ (∞ : WithTop ℕ∞) (alpha d s j) :=
    (contDiff_const.add ((contDiff_const.mul h₁).pow 2)).sqrt (fun t => by positivity)
  exact (contDiff_const.mul h₂).div (hα.pow 3) (fun t => by unfold alpha; positivity)

theorem regularSet_open (d : Data) (hd : ValidData d) (s : Amplitude) (j : Fin 2) :
    IsOpen (regularSet d s j) := by
  have hw : Continuous w := by unfold w; fun_prop
  exact (isOpen_lt continuous_const (square_smooth (m := ω) d j).continuous).inter
    (isOpen_ne_fun (continuous_const.sub (((curvature_smooth d hd s j).continuous.comp continuous_fst).mul hw))
      continuous_const)

theorem front_mem (d : Data) (ha : 0 < d.a) (s : Amplitude) (j : Fin 2) (t : ℝ) (n : Fin 3 → ℝ) :
    (t,0,n) ∈ regularSet d s j := by
  have hc := KWKnotJetOtherFactor.center_nonzero d j ha
  simp [regularSet,otherSquare,otherX,w,y,KWKnotJetOtherFactor.opposite_center]
  exact sq_pos_of_ne_zero (by intro h; apply hc; linarith)

private theorem numerator_smooth {m : WithTop ℕ∞} (d : Data) (j : Fin 2) : ContDiff ℝ m (numerator d j) := by
  apply contDiff_pi.mpr
  intro k
  have hx : ContDiff ℝ m (otherX d j) := contDiff_const.add (offset 0)
  fin_cases k
  · exact contDiff_const
  · exact ((angular 0).mul hx).sub ((angular 1).mul (offset 1))
  · exact ((angular 1).mul hx).add ((angular 0).mul (offset 1))

private theorem regularizer_smooth {m : WithTop ℕ∞} (d : Data) (j : Fin 2) (v : Chart)
    (hv : 0 < otherSquare d j v) : ContDiffAt ℝ m
      (fun z => (Real.sqrt (otherSquare d j z))⁻¹ • numerator d j z) v :=
  (((square_smooth d j).contDiffAt.sqrt hv.ne').inv (Real.sqrt_pos.mpr hv).ne').smul
    (numerator_smooth d j).contDiffAt

theorem spin_smooth (d : Data) (hd : ValidData d) (s : Amplitude) (j : Fin 2) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (spinExtension d s j) (regularSet d s j) := by
  intro v hv
  have hc := (KWTargetFermiConnectionJets.coefficient_smooth_at d hd s j (point d j v) hv.2).comp v
    (point_smooth d j).contDiffAt
  have hvec : ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (fun z => (-coreCoefficient d s j (point d j z)) •
        ((Real.sqrt (otherSquare d j z))⁻¹ • numerator d j z)) v :=
    hc.neg.smul (regularizer_smooth d j v hv.1)
  apply ContDiffAt.contDiffWithinAt
  apply ContDiffAt.prodMk _ contDiffAt_const
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i <;> first | exact hvec | exact contDiffAt_const

private theorem factorization (d : Data) (j : Fin 2) (v : Chart) :
    M1 d (point d j v) = v.2.1 • numerator d j v := by
  ext k
  fin_cases j <;> fin_cases k <;> simp [M1,Pr,KWTargetApproximation.Pi,
    KWScalarCoordinateBridge.polyRe,KWScalarCoordinateBridge.polyIm,KWComplexRootPotential.polynomial,
    KWComplexRootPotential.factor,roots,point,knotPoint,numerator,otherX,w,center,Fin.rev,
    Complex.mul_re,Complex.mul_im,Pi.smul_apply] <;> ring

/-- Equality with the released physical approximation throughout its inner collar. -/
theorem spin_agrees (d : Data) (hd : ValidData d) (s : Amplitude) (hg : ValidGeometry d s)
    (j : Fin 2) (v : Chart) (hR : 0 < v.2.1) (hr : v.2.1 < min d.r1 d.Y)
    (hn : v.2.2 ∈ hemisphere) :
    knotRead d s j (approximation d s) (point d j v) - correctionValue (staticBackground d) (point d j v)
      = spinExtension d s j v := by
  let p := point d j v
  have hrad : distance d j p = v.2.1 := KWKnotJetAssembly.knot_point_radius d j _ (v.1,v.2.2) hR hn
  have hy : 0 < p 3 := mul_pos hR hn.2
  have hp := KWA3ApproximationKnotBound.knotPoint_core d hd j _ hR (hr.trans_le (min_le_left _ _)) (v.1,v.2.2) hn
  have hpY : p 3 ≤ d.Y := (KWKnotJetGeometry.height_le_distance d j p hy).trans
    (hrad.le.trans (hr.le.trans (min_le_right _ _)))
  change knotRead d s j (approximation d s) p - correctionValue (staticBackground d) p = _
  rw [KWA3ApproximationKnotBound.knotRead_static_difference d hd s hg j p hp hpY]
  have hother : distance d (Fin.rev j) p = Real.sqrt (otherSquare d j v) := by
    apply congrArg Real.sqrt
    change (center d j+v.2.1*v.2.2 0-center d (Fin.rev j))^2+(v.2.1*v.2.2 1)^2+(v.2.1*v.2.2 2)^2 = _
    unfold otherSquare otherX w y
    ring
  have hnrm : (distanceProduct d p)⁻¹ • M1 d p =
      (Real.sqrt (otherSquare d j v))⁻¹ • numerator d j v := by
    rw [KWKnotValueGeometry.root_distance_product d j p,hrad,hother,
      show M1 d p = _ from factorization d j v,smul_smul,mul_inv_rev,mul_assoc,inv_mul_cancel₀ hR.ne',mul_one]
  change (spinRemainder d s j p,0) = _
  simp only [spinRemainder,hnrm,spinExtension,p]

/-- At a fixed strand parameter the unscaled frame term is real analytic jointly in
the radius and ambient angular coordinates, even at a point over the equator. -/
theorem normal_analytic (d : Data) (ha : 0 < d.a) (s : Amplitude) (j : Fin 2)
    (t : ℝ) (n₀ : Fin 3 → ℝ) :
    AnalyticAt ℝ (fun z : ℝ × Vec => spinExtension d s j (t,z)) (0,n₀) := by
  let z₀ : ℝ × Vec := (0,n₀)
  let κ := curvature d s j t
  have base : ContDiff ℝ ω (fun z : ℝ × Vec => (t,z)) := contDiff_const.prodMk contDiff_id
  have hw : ContDiff ℝ ω (fun z : ℝ × Vec => z.1*z.2 1) :=
    contDiff_fst.mul ((contDiff_apply ℝ ℝ (1 : Fin 3)).comp contDiff_snd)
  have hc : ContDiffAt ℝ ω (fun z : ℝ × Vec => κ/(1-κ*(z.1*z.2 1))) z₀ :=
    contDiffAt_const.div (contDiffAt_const.sub (contDiffAt_const.mul hw.contDiffAt)) (by simp [z₀])
  have hv := (front_mem d ha s j t n₀).1
  have hvec := hc.neg.smul ((regularizer_smooth d j (t,0,n₀) hv).comp z₀ base.contDiffAt)
  apply ContDiffAt.analyticAt
  apply ContDiffAt.prodMk _ contDiffAt_const
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i <;> first | exact hvec | exact contDiffAt_const

/-- A single convergent series sums to the actual difference throughout the
physical part of a neighborhood, allowing simultaneous changes in radius and angle. -/
theorem physical_series (d : Data) (hd : ValidData d) (s : Amplitude) (hg : ValidGeometry d s)
    (j : Fin 2) (t : ℝ) (n₀ : Fin 3 → ℝ) :
    ∃ a : FormalMultilinearSeries ℝ (ℝ × Vec) (Fields × Fields),
      ∀ᶠ h : ℝ × Vec in nhds 0, 0 < h.1 → n₀+h.2 ∈ hemisphere →
        let p := knotPoint d j h.1 (t,n₀+h.2)
        HasSum (fun k => a k fun _ => h)
          (knotRead d s j (approximation d s) p - correctionValue (staticBackground d) p) := by
  obtain ⟨a,series⟩ := normal_analytic d hd.1 s j t n₀
  refine ⟨a,?_⟩
  have hsmall : ∀ᶠ h : ℝ × Vec in nhds 0, h.1 < min d.r1 d.Y :=
    continuousAt_fst.eventually_lt continuousAt_const (lt_min hd.2.1 hd.2.2.2.2.1)
  filter_upwards [series.eventually_hasSum,hsmall] with h hs hr
  intro hR hn
  change HasSum _ (knotRead d s j (approximation d s) (point d j (t,h.1,n₀+h.2)) -
    correctionValue (staticBackground d) (point d j (t,h.1,n₀+h.2)))
  rw [spin_agrees d hd s hg j _ hR hr hn]
  have shift : ((0,n₀) : ℝ × Vec) + h = (h.1,n₀+h.2) := Prod.ext (zero_add _) rfl
  simpa only [shift] using hs

end KWBentCorner
