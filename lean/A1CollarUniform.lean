import A1CollarComparison
import A1Geometry
import A1StaticBounds

noncomputable section
namespace KWA1CollarUniform
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWStaticKWAlgebra
open KWTargetScalarImport KWTargetBentSupport KWTargetJointApproximation
open KWA1Geometry KWA1StaticBounds KWA1CollarComparison Set
open scoped ContDiff

def rawGeometry (d:Data) (s:Amplitude) (p:Point) :=
  (theta d s (boundaryPoint p),omega d s (boundaryPoint p))

theorem raw_geometry_smooth (d:Data) (hd:ValidData d) (s:Amplitude)
    (hg:ValidGeometry d s) (p:Point) :
    ContDiffAt ℝ (∞:WithTop ℕ∞) (Function.uncurry (rawGeometry d)) (s,p) := by
  have hb:ContDiff ℝ (∞:WithTop ℕ∞) (boundaryPoint:Point→BoundaryPoint) := by
    apply contDiff_pi.mpr;intro i;fin_cases i <;> exact contDiff_apply ℝ ℝ _
  have hc:ContDiffAt ℝ (∞:WithTop ℕ∞)
      (fun z:Amplitude×Point=>(z.1,boundaryPoint z.2)) (s,p) :=
    contDiffAt_fst.prodMk (hb.contDiffAt.comp (s,p) contDiffAt_snd)
  apply ContDiffAt.prodMk
  · apply contDiffAt_pi.mpr;intro a
    apply contDiffAt_pi.mpr;intro i
    change ContDiffAt ℝ (∞:WithTop ℕ∞) (fun z:Amplitude×Point=>theta d z.1 (boundaryPoint z.2) a i) (s,p)
    have hh := (theta_joint_smooth_at d hd s (boundaryPoint p) hg a i).comp (s,p) hc
    exact hh
  · apply contDiffAt_pi.mpr;intro a
    apply contDiffAt_pi.mpr;intro b
    apply contDiffAt_pi.mpr;intro i
    change ContDiffAt ℝ (∞:WithTop ℕ∞) (fun z:Amplitude×Point=>omega d z.1 (boundaryPoint z.2) a b i) (s,p)
    have hh := (omega_joint_smooth_at d hd s (boundaryPoint p) hg a b i).comp (s,p) hc
    exact hh

private theorem amplitude_norm (s:Amplitude) :
    ‖s‖≤amplitudeSize s ∧ amplitudeSize s≤2*‖s‖ := by
  have h0:=norm_le_pi_norm s 0
  have h1:=norm_le_pi_norm s 1
  simp only [Real.norm_eq_abs] at h0 h1
  constructor
  · apply (pi_norm_le_iff_of_nonneg (by unfold amplitudeSize;positivity)).mpr
    intro i;fin_cases i <;> simp only [amplitudeSize,Real.norm_eq_abs]
    · exact le_add_of_nonneg_right (abs_nonneg _)
    · exact le_add_of_nonneg_left (abs_nonneg _)
  · unfold amplitudeSize;linarith

theorem raw_geometry_small (d:Data) (hd:ValidData d) :
    ∃C:ℝ,0≤C ∧ ∃r:ℝ,0<r ∧ ∀s:Amplitude,amplitudeSize s<r →
      ∀p∈supportWindow d,
        ‖theta d s (boundaryPoint p)-theta d 0 (boundaryPoint p)‖≤C*amplitudeSize s ∧
        ‖omega d s (boundaryPoint p)‖≤C*amplitudeSize s := by
  obtain ⟨rg,hrg,hg⟩:=KWTargetSmallBendGeometry.small_bend_geometry d hd
  have hh:∀s:Amplitude,‖s‖<rg/2 → ∀p∈supportWindow d,
      ContDiffAt ℝ (∞:WithTop ℕ∞) (Function.uncurry (rawGeometry d)) (s,p) := by
    intro s hs p _
    have ha:amplitudeSize s<rg:=by have hn:=(amplitude_norm s).2;linarith
    exact raw_geometry_smooth d hd s (hg s ha).1 p
  obtain ⟨C,hC,r,hr,hb⟩:=compact_parameter_package (rawGeometry d) (supportWindow d)
    (supportWindow_compact d hd) (rg/2) (by positivity) hh
  refine ⟨C,hC,r,hr,?_⟩
  intro s hs p hp
  have h:‖rawGeometry d s p-rawGeometry d 0 p‖≤C*amplitudeSize s:=
    ((hb s ((amplitude_norm s).1.trans_lt hs) p hp).2.2).trans
      (mul_le_mul_of_nonneg_left (amplitude_norm s).1 hC)
  have ho:omega d 0 (boundaryPoint p)=0:=by ext a b i;simp [omega_zero]
  simpa [rawGeometry,ho] using norm_prod_le_iff.mp h

/-- Actual low collar, with no field-bound premise: the compact static bound
is derived from I0 and the geometry coefficients from ValidData. -/
theorem low_collar_bound (d:Data) (hd:ValidData d) (hI:I0 d) :
    ∃C:ℝ,0≤C ∧ ∃r:ℝ,0<r ∧ ∀s:Amplitude,amplitudeSize s<r →
      ∀p:Point,boundaryPoint p∈window d → p∈halfSpace → p 3≤d.Y →
        ‖p 3 • (correctionValue (collar d s) p-correctionValue (staticBackground d) p)‖≤
          C*amplitudeSize s := by
  obtain ⟨B,hB,hstat⟩:=capped_static_bound_at d hd hI (window d) (window_compact d hd)
  obtain ⟨C,hC,r,hr,hgeo⟩:=raw_geometry_small d hd
  have hY:0<d.Y:=hd.2.2.2.2.1
  refine ⟨3*(d.Y+B)*C,by positivity,r,hr,?_⟩
  intro s hs p hp hy hcap
  have hcap4:p 3≤4*d.Y:=by linarith
  have hk:p∈supportWindow d:=by
    refine ⟨(boundaryPoint p,p 3),⟨hp,hy.le,hcap4⟩,?_⟩
    ext i;fin_cases i <;> rfl
  obtain ⟨ht,ho⟩:=hgeo s hs p hk
  have hb:‖p 3 • correctionValue (staticBackground d) p‖≤B:=by
    simpa [norm_smul,Real.norm_of_nonneg hy.le] using hstat p hp hy hcap4
  have ham:0≤amplitudeSize s:=by unfold amplitudeSize;positivity
  calc
    _≤_:=scaled_collar_bound d s p hy
    _≤3*d.Y*(C*amplitudeSize s)+3*(C*amplitudeSize s)*B := by gcongr
    _=_ := by ring

end KWA1CollarUniform
