import ScalarRotationSum

/-! # Packet 032 — separate σplus-integrability of every scalar term

Every term the assembly splits or adds must be integrable **on its own**; the plan forbids
inferring the integrability of an individual term from an integrable difference.

All the scalar integrands here are *continuous* functions of the direction `u`, and `σplus` is a
finite measure on the compact sphere (`KWAngularCarrier.σplus_isFinite`).  So one lemma,
`integrable_sphere_of_continuous`, discharges each of them, and the continuity facts come from
the accepted `KWAngularCarrier.angularDeriv_continuous_dir` and `polarR_continuous_dir`
together with the smoothness of an actual slot scalar (`KWScalarIBP.slotFun_contDiff`).

No new axiom, no integral identity. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace KWScalarIBP032

open MeasureTheory Measure Set Finset Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWStaticKWAlgebra KWAngularCarrier KWValueCarrier KWAngularClosedGraph
open KWAngularJointAdmission KWRegularityImports KWAngularShellLift KWAngularCoreShell
open KWAngularNullLimit KWRotationShell KWAngularOperator KWAngularFinite KWPotentialSymmetry
open KWShellAngularPairing KWReverseCore KWScalarIBP
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

/-- A continuous scalar on the compact sphere is `σplus`-integrable (`σplus` is finite). -/
theorem integrable_sphere_of_continuous {h : sphere (0 : E3) 1 → ℝ} (hc : Continuous h) :
    Integrable h σplus :=
  hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace h)

/-- The sampled scalar slot is continuous in the direction. -/
theorem continuous_slotFun_polarR {v : SliceCorrection} (hv : SliceCore v) (a : Slot) (r : ℝ) :
    Continuous (fun u : sphere (0 : E3) 1 => slotFun v a (polarR r u)) :=
  (slotFun_contDiff hv a).continuous.comp (polarR_continuous_dir r)

/-- The sampled angular derivative of a scalar slot is continuous in the direction. -/
theorem continuous_angularDeriv_slotFun {v : SliceCorrection} (hv : SliceCore v) (a : Slot)
    (r : ℝ) (j : Fin 3) :
    Continuous (fun u : sphere (0 : E3) 1 => angularDeriv (slotFun v a) u r j) :=
  angularDeriv_continuous_dir (slotFun_contDiff hv a) r j

/-- The rotation field of a scalar slot is continuous in the direction. -/
theorem continuous_rot {v : SliceCorrection} (hv : SliceCore v) (a : Slot) (k j : Fin 3) (r : ℝ) :
    Continuous (fun u : sphere (0 : E3) 1 => rot k j (slotFun v a) u r) := by
  simp only [rot]
  exact (((continuous_apply k).comp continuous_subtype_val).mul
      (continuous_angularDeriv_slotFun hv a r j)).sub
    (((continuous_apply j).comp continuous_subtype_val).mul
      (continuous_angularDeriv_slotFun hv a r k))

/-! ## The four integrands the assembly actually splits -/

/-- `D_j F · G`. -/
theorem integrable_angularDeriv_mul {v w : SliceCorrection} (hv : SliceCore v) (hw : SliceCore w)
    (a b : Slot) (j : Fin 3) (r s : ℝ) :
    Integrable (fun u : sphere (0 : E3) 1 =>
      angularDeriv (slotFun v a) u r j * slotFun w b (polarR s u)) σplus :=
  integrable_sphere_of_continuous
    ((continuous_angularDeriv_slotFun hv a r j).mul (continuous_slotFun_polarR hw b s))

/-- `F · D_j G`. -/
theorem integrable_mul_angularDeriv {v w : SliceCorrection} (hv : SliceCore v) (hw : SliceCore w)
    (a b : Slot) (j : Fin 3) (r s : ℝ) :
    Integrable (fun u : sphere (0 : E3) 1 =>
      slotFun v a (polarR r u) * angularDeriv (slotFun w b) u s j) σplus :=
  integrable_sphere_of_continuous
    ((continuous_slotFun_polarR hv a r).mul (continuous_angularDeriv_slotFun hw b s j))

/-- The correction integrand `n_j · F · G`. -/
theorem integrable_coord_mul_mul {v w : SliceCorrection} (hv : SliceCore v) (hw : SliceCore w)
    (a b : Slot) (j : Fin 3) (r s : ℝ) :
    Integrable (fun u : sphere (0 : E3) 1 =>
      (u : E3) j * slotFun v a (polarR r u) * slotFun w b (polarR s u)) σplus :=
  integrable_sphere_of_continuous
    ((((continuous_apply j).comp continuous_subtype_val).mul
      (continuous_slotFun_polarR hv a r)).mul (continuous_slotFun_polarR hw b s))

/-- `L_kj F · n_k G` — the summand on the left of the rotation pairing. -/
theorem integrable_rot_mul_coord {v w : SliceCorrection} (hv : SliceCore v) (hw : SliceCore w)
    (a b : Slot) (k j : Fin 3) (r s : ℝ) :
    Integrable (fun u : sphere (0 : E3) 1 =>
      rot k j (slotFun v a) u r * ((u : E3) k * slotFun w b (polarR s u))) σplus :=
  integrable_sphere_of_continuous
    ((continuous_rot hv a k j r).mul
      (((continuous_apply k).comp continuous_subtype_val).mul
        (continuous_slotFun_polarR hw b s)))

/-- `F · L_kj G` — the summand on the right of the rotation pairing. -/
theorem integrable_mul_rot {v w : SliceCorrection} (hv : SliceCore v) (hw : SliceCore w)
    (a b : Slot) (k j : Fin 3) (r s : ℝ) :
    Integrable (fun u : sphere (0 : E3) 1 =>
      slotFun v a (polarR r u) * rot k j (slotFun w b) u s) σplus :=
  integrable_sphere_of_continuous
    ((continuous_slotFun_polarR hv a r).mul (continuous_rot hw b k j s))

end KWScalarIBP032

end

#print axioms KWScalarIBP032.integrable_sphere_of_continuous
#print axioms KWScalarIBP032.integrable_angularDeriv_mul
#print axioms KWScalarIBP032.integrable_mul_angularDeriv
#print axioms KWScalarIBP032.integrable_coord_mul_mul
#print axioms KWScalarIBP032.integrable_rot_mul_coord
#print axioms KWScalarIBP032.integrable_mul_rot
