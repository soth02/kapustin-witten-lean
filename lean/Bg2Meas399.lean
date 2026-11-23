import Final380

/-!
# Bg2Meas399 (job energy-stepc3-h2meas-bg2meas-r2-repair-lean-399): the leaf `Bg2Meas` proved

`bg2 = sliceBg U2 Pr2 Pi2` (H2Model315.lean:54) has components
`bg2.1 z = staticA (j ↦ coordDeriv U2 p j.succ)` and
`bg2.2 z = staticPhi (exp (-U2 p)) (Pr2 p) (Pi2 p) (j ↦ coordDeriv U2 p j.succ)` with `p = insertTime 0 z`.
Route (review 380): on the open half-space `0 < z 2` the argument of the `log` in `U2` is positive, so
`U2` is differentiable at `p` and each coordinate derivative equals `fderiv ℝ U2 p (Pi.single i 1)`;
the latter is measurable in `p` with no continuity hypothesis (`measurable_fderiv_apply_const`).
So each component is `spatialMeasure`-a.e. equal to a measurable function.
Then `Final380.h2Meas_of_bg2Meas` closes `H2Meas`, and the 365 exports lose `hH2`.
-/

set_option autoImplicit false

noncomputable section

namespace KWEnergyStepC3H2Model315.Bg2Meas399

open MeasureTheory KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWStaticKWAlgebra
open KWEnergyStepC3H2Model315

/-- The time-0 lift `z ↦ insertTime 0 z` is continuous. -/
theorem lift_continuous :
    Continuous (fun z : SpatialPoint => (insertTime 0 z : KWStaticKWDerivatives.Point)) := by
  unfold insertTime
  exact continuous_const.finCons continuous_id

/-- A coordinate derivative is the Fréchet derivative applied to a basis vector, at any point of
differentiability. -/
theorem coordDeriv_eq_fderiv (U : KWStaticKWDerivatives.Point → ℝ) (p : KWStaticKWDerivatives.Point)
    (i : Fin 4) (hU : DifferentiableAt ℝ U p) :
    KWStaticKWDerivatives.coordDeriv U p i = fderiv ℝ U p (Pi.single i 1) := by
  unfold KWStaticKWDerivatives.coordDeriv
  have h1 : HasDerivAt (Function.update p i) (Pi.single i (1 : ℝ)) (p i) := hasDerivAt_update p i (p i)
  have h2 : HasFDerivAt U (fderiv ℝ U p) (Function.update p i (p i)) := by
    rw [Function.update_eq_self]; exact hU.hasFDerivAt
  exact (h2.comp_hasDerivAt (p i) h1).deriv

/-- `U2` is differentiable wherever the height coordinate `p 3` is positive. -/
theorem U2_differentiableAt (p : KWStaticKWDerivatives.Point) (hp : 0 < p 3) :
    DifferentiableAt ℝ U2 p := by
  unfold U2
  apply DifferentiableAt.log
  · fun_prop
  · have h3 : 0 < p 3 ^ 2 := by positivity
    have hpos : 0 < p 3 * (p 1 ^ 2 + p 2 ^ 2 + 4 / 3 * p 3 ^ 2) :=
      mul_pos hp (by linarith [sq_nonneg (p 1), sq_nonneg (p 2)])
    exact hpos.ne'

theorem U2_measurable : Measurable U2 := by
  have hc : Continuous (fun p : KWStaticKWDerivatives.Point => p 3 * (p 1 ^ 2 + p 2 ^ 2 + 4 / 3 * p 3 ^ 2)) := by
    fun_prop
  exact hc.measurable.log

/-- The measurable representative of the `j`-th slice gradient component of `U2`. -/
def gradRep (j : Fin 3) (z : SpatialPoint) : ℝ :=
  fderiv ℝ U2 (insertTime 0 z : KWStaticKWDerivatives.Point) (Pi.single j.succ 1)

theorem gradRep_measurable (j : Fin 3) : Measurable (gradRep j) :=
  (measurable_fderiv_apply_const ℝ U2 _).comp lift_continuous.measurable

/-- Measurable representatives of the two background components. -/
def bgARep (z : SpatialPoint) : Fields := staticA (fun j => gradRep j z)

def bgPhiRep (z : SpatialPoint) : Fields :=
  staticPhi (Real.exp (-U2 (insertTime 0 z))) (Pr2 (insertTime 0 z)) (Pi2 (insertTime 0 z))
    (fun j => gradRep j z)

theorem staticA_continuous : Continuous (fun g : Fin 3 → ℝ => staticA g) := by
  unfold staticA; fun_prop

theorem staticPhi_continuous :
    Continuous (fun q : ℝ × ℝ × ℝ × (Fin 3 → ℝ) => staticPhi q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  unfold staticPhi; fun_prop

theorem bgARep_measurable : Measurable bgARep :=
  staticA_continuous.measurable.comp (measurable_pi_lambda _ fun j => gradRep_measurable j)

theorem bgPhiRep_measurable : Measurable bgPhiRep := by
  have hPr : Continuous Pr2 := by unfold Pr2; fun_prop
  have hPi : Continuous Pi2 := by unfold Pi2; fun_prop
  have hL := lift_continuous.measurable
  have hE : Measurable (fun z : SpatialPoint => Real.exp (-U2 (insertTime 0 z))) :=
    ((U2_measurable.comp hL).neg).exp
  exact staticPhi_continuous.measurable.comp
    (hE.prodMk ((hPr.measurable.comp hL).prodMk ((hPi.measurable.comp hL).prodMk
      (measurable_pi_lambda _ fun j => gradRep_measurable j))))

theorem lift_height (z : SpatialPoint) (hz : 0 < z 2) :
    0 < (insertTime 0 z : KWStaticKWDerivatives.Point) 3 := hz

/-- On the open half-space the gradient and its representative agree. -/
theorem grad_eq_rep (z : SpatialPoint) (hz : 0 < z 2) (j : Fin 3) :
    KWStaticKWDerivatives.coordDeriv U2 (insertTime 0 z) j.succ = gradRep j z :=
  coordDeriv_eq_fderiv U2 _ j.succ (U2_differentiableAt _ (lift_height z hz))

theorem bgA_eq (z : SpatialPoint) (hz : 0 < z 2) : bgARep z = bg2.1 z := by
  show staticA (fun j => gradRep j z) =
    staticA (fun j => KWStaticKWDerivatives.coordDeriv U2 (insertTime 0 z) j.succ)
  exact congrArg staticA (funext fun j => (grad_eq_rep z hz j).symm)

theorem bgPhi_eq (z : SpatialPoint) (hz : 0 < z 2) : bgPhiRep z = bg2.2 z := by
  show staticPhi (Real.exp (-U2 (insertTime 0 z))) (Pr2 (insertTime 0 z)) (Pi2 (insertTime 0 z))
      (fun j => gradRep j z) =
    staticPhi (Real.exp (-U2 (insertTime 0 z))) (Pr2 (insertTime 0 z)) (Pi2 (insertTime 0 z))
      (fun j => KWStaticKWDerivatives.coordDeriv U2 (insertTime 0 z) j.succ)
  exact congrArg (staticPhi _ _ _) (funext fun j => (grad_eq_rep z hz j).symm)

theorem ae_half {P : SpatialPoint → Prop} (h : ∀ z : SpatialPoint, 0 < z 2 → P z) :
    ∀ᵐ z ∂spatialMeasure, P z := by
  unfold spatialMeasure
  refine ae_restrict_of_forall_mem ?_ ?_
  · unfold spatialH; exact measurableSet_lt measurable_const (measurable_pi_apply 2)
  · intro z hz; exact h z hz

/-- **The leaf `Bg2Meas` (H2Meas380.lean:36), proved.** -/
theorem bg2Meas : H2Meas380.Bg2Meas :=
  ⟨bgARep_measurable.aestronglyMeasurable.congr (ae_half fun z hz => bgA_eq z hz),
   bgPhiRep_measurable.aestronglyMeasurable.congr (ae_half fun z hz => bgPhi_eq z hz)⟩

/-- **(b)** `H2Meas` (AEAbsorb365.lean:43), unconditionally. -/
theorem h2Meas : AEAbsorb365.H2Meas := Final380.h2Meas_of_bg2Meas bg2Meas

/-- **(c)** `aeAbsorb_of_farDecay` (AEAbsorb365.lean:141) without `hH2`. -/
theorem aeAbsorb_of_farDecay (d : KWTargetApproximation.Data) (R0 C2 η : ℝ)
    (hD : AEAbsorb365.FarDecay d R0 η) (hη : 0 ≤ η) (hC2 : 0 ≤ C2) (hconst : 4 * C2 * η ≤ 1) :
    AEAbsorb d R0 C2 :=
  AEAbsorb365.aeAbsorb_of_farDecay d R0 C2 η hD hη hC2 hconst h2Meas

/-- **(c)** `endHyp_H2_of_farDecay` (AEAbsorb365.lean:177) without `hH2`. -/
theorem endHyp_H2_of_farDecay (d : KWTargetApproximation.Data) (R0 C2 η : ℝ) (hMW : MW43 C2)
    (hD : AEAbsorb365.FarDecay d R0 η) (hη : 0 ≤ η) (hconst : 4 * C2 * η ≤ 1) :
    KWEnergyStepC3S8Lean297.EndHyp d H2 R0 C2 :=
  AEAbsorb365.endHyp_H2_of_farDecay d R0 C2 η hMW hD hη hconst h2Meas

/-- **(c)** `S8Concl_of_MW43_farDecay` (AEAbsorb365.lean:183) without `hH2`. -/
theorem S8Concl_of_MW43_farDecay (d : KWTargetApproximation.Data) (R0 C2 η : ℝ) (hMW : MW43 C2)
    (hD : AEAbsorb365.FarDecay d R0 η) (hη : 0 ≤ η) (hconst : 4 * C2 * η ≤ 1) :
    KWEnergyStepC3S8Lean297.S8Concl d R0 (2 * C2) :=
  AEAbsorb365.S8Concl_of_MW43_farDecay d R0 C2 η hMW hD hη hconst h2Meas

end KWEnergyStepC3H2Model315.Bg2Meas399
