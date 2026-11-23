import KnotJetEstimate
import KnotJetModelBridge
import KnotValueBound

/-! The original scalar knot interface, including its full open hemisphere,
is derived from ScalarData and the retained classical Schauder estimate. -/
set_option autoImplicit false
noncomputable section
namespace KWKnotJetAssembly
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary KWMinimumTarget
open KWKnotNormalization KWKnotValue KWKnotJetOtherFactor KWKnotJetModelBridge
open KWKnotJetGeometry KWKnotJetEstimate KWA3ScalarRescaleDefs
open KWTargetKnotRates KWA3ScalarSchauder KWStaticKWReconstruction
open KWScalarSchauderGradient (canonicalGradient)
open Set

theorem original_model_value_gradient (d : Data) (ha : 0<d.a) (hs : ScalarSmooth d)
    (hS1 : S1 d) (hSch : ClassicalScalarSchauder) (hvalue : ReducedKnotValueBound d) :
    ∀j : Fin 2,∃C : ℝ,0≤C ∧ ∃rho : ℝ,0<rho ∧
      ∀p : Point,0<p 3 →distance d j p<rho →
        |U d p-knotScalar d j p|≤C*distance d j p ∧
        ∀i : Fin 3, |p 3*(gradient (U d) i p-gradient (knotScalar d j) i p)|≤C*distance d j p := by
  intro j
  obtain ⟨A,hA,r,hr,hra,hred⟩ := reduced_value_gradient d ha hs hS1 hSch hvalue j
  obtain ⟨B,hB,delta,hdelta,hother⟩ := other_factor_bounds d j ha
  refine ⟨A+B,add_nonneg hA hB,min r delta,lt_min hr hdelta,?_⟩
  intro p hy hp
  have hpR := lt_of_lt_of_le hp (min_le_left r delta)
  have hpD := lt_of_lt_of_le hp (min_le_right r delta)
  have h1 := hred p hy hpR
  have h2 := hother p hpD
  constructor
  · rw [physical_split d j ha p hy]
    exact (abs_add _ _).trans (by nlinarith [h1.1,h2.2.1])
  · intro i
    rw [physical_gradient_split d j ha hs p
      (small_radius_region d ha j p hy (hpR.trans hra)) i,mul_add]
    have hgrad := (norm_le_pi_norm (canonicalGradient (otherLog d j) (vectorPoint p)) i).trans h2.2.2
    have hb : |p 3*spatialDeriv (otherLog d j) (vectorPoint p) i|≤B*distance d j p := by
      rw [abs_mul,abs_of_pos hy]
      exact (mul_le_mul_of_nonneg_left hgrad hy.le).trans (by
        nlinarith [mul_le_mul_of_nonneg_right (height_le_distance d j p hy) hB])
    exact (abs_add _ _).trans (by nlinarith [h1.2 i,hb])

theorem knot_point_radius (d : Data) (j : Fin 2) (r : ℝ) (q : ℝ×(Fin 3→ℝ))
    (hr : 0<r) (hq : q.2∈hemisphere) : distance d j (knotPoint d j r q)=r := by
  have hs := hq.1
  change Real.sqrt ((center d j+r*q.2 0-center d j)^2+(r*q.2 1)^2+(r*q.2 2)^2)=r
  have he : (center d j+r*q.2 0-center d j)^2+(r*q.2 1)^2+(r*q.2 2)^2=r^2 := by
    nlinarith [congrArg (fun x : ℝ=>r^2*x) hs]
  rw [he,Real.sqrt_sq_eq_abs,abs_of_pos hr]

theorem knots_estimate_from_raw_value (d : Data) (ha : 0<d.a) (hs : ScalarSmooth d)
    (hS1 : S1 d) (hSch : ClassicalScalarSchauder) (hvalue : ReducedKnotValueBound d) :
    KnotsEstimate d := by
  intro j l u _hlu
  obtain ⟨C,hC,rho,hrho,hbound⟩ := original_model_value_gradient d ha hs hS1 hSch hvalue j
  refine ⟨C,hC,rho,hrho,?_⟩
  intro r hr hrr q hq
  have hyd : 0<(knotPoint d j r q) 3 := mul_pos hr hq.2.2
  have hd := knot_point_radius d j r q hr hq.2
  simpa only [hd] using hbound (knotPoint d j r q) hyd (by simpa [hd] using hrr)

/-- No independent knot input remains: the value barrier is supplied from
the literal scalar assumptions, and its actual gradient follows above. -/
theorem actual_knots_estimate (d : Data) (ha : 0<d.a) (hs : ScalarData d)
    (hSch : ClassicalScalarSchauder) : KnotsEstimate d :=
  knots_estimate_from_raw_value d ha hs.1 hs.2.1 hSch
    (KWKnotValueBound.actual_reduced_knot_value d ha hs)

end KWKnotJetAssembly
