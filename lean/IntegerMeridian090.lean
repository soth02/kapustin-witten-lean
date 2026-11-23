/-
Packet 090 lane A: the integer-winding ACTUAL meridian `W` vectors.

This is the accepted packet-077 charge-one result
`KWActualRot077.W075_omega_eq_WR073 / W075_omega_eq_WI073`
generalised from the charge-one trace law `ModeOneTrace070` to the disclosed
integer-winding law `KWInteger084.Mode084 m p r`.

The ONLY change relative to 077 is the azimuthal (`∂φ`) slot: at winding `m` the
first field's azimuthal derivative is `J065 u - m * v` and the second field's is
`J065 v + m * u`.  The frame rotation `J065` is NOT scaled by `m`.  In the frozen
073 interface that is literally

  `WR073 h s u (fun j => m * v j) ud`   and   `WI073 h s (fun j => m * u j) v vd`.

Nothing about the derivative tables is re-derived here: the meridian (`∂h`) chain
rule is the accepted `KWLaneA075.meridian_angularDeriv075`, the azimuthal chain
rule is the accepted `KWLaneC075.azimuth_angularDeriv075`, and the winding-`m`
azimuthal derivative VALUE is the accepted `KWAzimuthM086.azimuth086_R / _I`.
The height derivative identification is the accepted `KWHeightM086.uMer085_eq086 /
vMer085_eq086`, and the meridian value is the accepted `KWLaneC075.actual_value075`.
-/
import IntegerProfileData090
import IntegerHeight086
import IntegerAzimuth086

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

namespace KWLaneA090

open KWRegularityImports KWValueCarrier KWAngularOperator KWSingular035 KWSingular035B KWFull042
open KWDensity055 KWPole065 KWActual070 KWInterface073 KWPhysDeriv
open KWA3StaticSlices KWA3SliceCore KWCSliceJets KWPhysPolar KWAngularCarrier
open KWPole066 KWGlobal067
open Metric Set Finset
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical
open KWDeriv075 KWAssembly075 KWLaneA075 KWLaneB075 KWLaneC075 KWRot076 KWModeRot076 KWActualRot076
open KWActualRot077
open KWInteger084
open KWIntPhys085
open KWData086
open KWHeightM086
open KWAzimuthM086

/-! ## 1. The two literal meridian VALUE identities (no mode law needed) -/

/-- The first field's actual value at the meridian sphere point is the lift of the
accepted meridian coefficient vector `uMer086`.  Unconditional: no mode law. -/
theorem value_omega_eq_lift090 (p : Pair084) (r : ℝ) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    valueOutput p.1 r (omega075 hh0 hh1) = lift073 (uMer086 p r h) := by
  rw [actual_value075 p.1 r hh0 hh1]
  refine lift073_ext (fun j => ?_)
  exact (congrFun (uMer085_eq086 p r j) h).symm

/-- The second field's actual value at the meridian sphere point is the lift of the
accepted meridian coefficient vector `vMer086`.  Unconditional: no mode law. -/
theorem value_omega_eq_liftI090 (p : Pair084) (r : ℝ) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    valueOutput p.2 r (omega075 hh0 hh1) = lift073 (vMer086 p r h) := by
  rw [actual_value075 p.2 r hh0 hh1]
  refine lift073_ext (fun j => ?_)
  exact (congrFun (vMer085_eq086 p r j) h).symm

/-! ## 2. The literal height derivatives are the 075 meridian trace derivatives -/

theorem du086_eq090 (p : Pair084) (r h : ℝ) (j : Fin 24) :
    du086 p r h j
      = deriv (F075 (fun z : SpatialPoint => sliceCoefficient p.1 z (slot070 j)) r) h := by
  simp only [du086]
  rw [uMer085_eq086 p r j]

theorem dv086_eq090 (p : Pair084) (r h : ℝ) (j : Fin 24) :
    dv086 p r h j
      = deriv (F075 (fun z : SpatialPoint => sliceCoefficient p.2 z (slot070 j)) r) h := by
  simp only [dv086]
  rw [vMer085_eq086 p r j]

/-! ## 3. The winding-`m` rotation coefficients collapse at the meridian angle -/

theorem Um086_zero090 (m : ℤ) (u v : Fin 24 → ℝ) : Um086 m 0 u v = u := by
  funext j
  simp [Um086, KWPole065.U065_zero065]

theorem Vm086_zero090 (m : ℤ) (u v : Fin 24 → ℝ) : Vm086 m 0 u v = v := by
  funext j
  simp [Vm086, KWPole065.U065_zero065]

/-! ## 4. The winding-`m` azimuthal trace derivatives at the meridian -/

/-- First field: the azimuthal trace derivative at the meridian carries `- m * v`. -/
theorem azimuthDeriv090_R (p : Pair084) (m : ℤ) (r : ℝ) (hm : Mode084 m p r)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (j : Fin 24) :
    deriv (G075 (fun z : SpatialPoint => sliceCoefficient p.1 z (slot070 j)) r h) 0
      = J065 (uMer086 p r h) j - (m : ℝ) * vMer086 p r h j := by
  have hD := azimuth086_R p m r hm hh0 hh1 0 j
  rw [Um086_zero090, Vm086_zero090, P076_eq_G075] at hD
  exact hD.deriv

/-- Second field: the azimuthal trace derivative at the meridian carries `+ m * u`. -/
theorem azimuthDeriv090_I (p : Pair084) (m : ℤ) (r : ℝ) (hm : Mode084 m p r)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (j : Fin 24) :
    deriv (G075 (fun z : SpatialPoint => sliceCoefficient p.2 z (slot070 j)) r h) 0
      = J065 (vMer086 p r h) j + (m : ℝ) * uMer086 p r h j := by
  have hD := azimuth086_I p m r hm hh0 hh1 0 j
  rw [Um086_zero090, Vm086_zero090, P076_eq_G075] at hD
  exact hD.deriv

/-! ## 5. PRIMARY TARGETS: the two integer-winding meridian `W` vectors -/

/-- **Lane A target 1.**  Under the ACTUAL integer mode law `Mode084 m p r` only,
the first field's literal physical vector at the meridian sphere point is the frozen
073 vector with azimuthal partner `m * v`. -/
theorem W075_omega_eq_WRm090 (p : Pair084) (hp : PairCore084 p) (m : ℤ) (r : ℝ)
    (hm : Mode084 m p r) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    W075 p.1 r (omega075 hh0 hh1)
      = KWInterface073.WR073 h (s075 h) (uMer086 p r h)
          (fun j => (m : ℝ) * vMer086 p r h j) (du086 p r h) := by
  have hp' : SliceCore p.1 ∧ SliceCore p.2 := hp
  refine W075_eq_WR073 p.1 r hh0 hh1 _ _ _ ?_ ?_ ?_ (value_omega_eq_lift090 p r hh0 hh1)
  · intro j
    rw [(meridian_angularDeriv075 (KWActualMeridian075.smooth_coeff075 p.1 hp'.1 j) hh0 hh1 r).1,
      du086_eq090 p r h j]
  · intro j
    rw [azimuth_angularDeriv075 (KWActualMeridian075.smooth_coeff075 p.1 hp'.1 j) hh0 hh1 r,
      azimuthDeriv090_R p m r hm hh0 hh1 j]
  · intro j
    rw [(meridian_angularDeriv075 (KWActualMeridian075.smooth_coeff075 p.1 hp'.1 j) hh0 hh1 r).2,
      du086_eq090 p r h j]

/-- **Lane A target 2.**  Under the ACTUAL integer mode law `Mode084 m p r` only,
the second field's literal physical vector at the meridian sphere point is the frozen
073 vector with azimuthal partner `m * u`. -/
theorem W075_omega_eq_WIm090 (p : Pair084) (hp : PairCore084 p) (m : ℤ) (r : ℝ)
    (hm : Mode084 m p r) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    W075 p.2 r (omega075 hh0 hh1)
      = KWInterface073.WI073 h (s075 h) (fun j => (m : ℝ) * uMer086 p r h j)
          (vMer086 p r h) (dv086 p r h) := by
  have hp' : SliceCore p.1 ∧ SliceCore p.2 := hp
  refine W075_eq_WI073 p.2 r hh0 hh1 _ _ _ ?_ ?_ ?_ (value_omega_eq_liftI090 p r hh0 hh1)
  · intro j
    rw [(meridian_angularDeriv075 (KWActualMeridian075.smooth_coeff075 p.2 hp'.2 j) hh0 hh1 r).1,
      dv086_eq090 p r h j]
  · intro j
    rw [azimuth_angularDeriv075 (KWActualMeridian075.smooth_coeff075 p.2 hp'.2 j) hh0 hh1 r,
      azimuthDeriv090_I p m r hm hh0 hh1 j]
  · intro j
    rw [(meridian_angularDeriv075 (KWActualMeridian075.smooth_coeff075 p.2 hp'.2 j) hh0 hh1 r).2,
      dv086_eq090 p r h j]

/-! ## 6. Discriminating instantiations (a lost or spurious `m` cannot hide) -/

/-- `m = 1` reproduces LITERALLY the accepted charge-one 077 form
`WR073 h (s075 h) u v ud`. -/
theorem W075_omega_m_one090 (p : Pair084) (hp : PairCore084 p) (r : ℝ)
    (hm : Mode084 1 p r) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    W075 p.1 r (omega075 hh0 hh1)
      = KWInterface073.WR073 h (s075 h) (uMer086 p r h) (vMer086 p r h) (du086 p r h) := by
  have hW := W075_omega_eq_WRm090 p hp 1 r hm hh0 hh1
  have he : (fun j => ((1 : ℤ) : ℝ) * vMer086 p r h j) = vMer086 p r h := by
    funext j; simp
  rw [hW, he]

/-- `m = 0`: the `K 1` slot keeps `J065 u` and loses ONLY the `v` term. -/
theorem W075_omega_m_zero090 (p : Pair084) (hp : PairCore084 p) (r : ℝ)
    (hm : Mode084 0 p r) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    W075 p.1 r (omega075 hh0 hh1)
      = KWInterface073.WR073 h (s075 h) (uMer086 p r h) (0 : Fin 24 → ℝ) (du086 p r h) := by
  have hW := W075_omega_eq_WRm090 p hp 0 r hm hh0 hh1
  have he : (fun j => ((0 : ℤ) : ℝ) * vMer086 p r h j) = (0 : Fin 24 → ℝ) := by
    funext j; simp
  rw [hW, he]

/-- `m = 2`: the azimuthal partner is literally `2 • v`, not `v`. -/
theorem W075_omega_m_two090 (p : Pair084) (hp : PairCore084 p) (r : ℝ)
    (hm : Mode084 2 p r) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    W075 p.1 r (omega075 hh0 hh1)
      = KWInterface073.WR073 h (s075 h) (uMer086 p r h)
          (fun j => (2 : ℝ) * vMer086 p r h j) (du086 p r h) := by
  have hW := W075_omega_eq_WRm090 p hp 2 r hm hh0 hh1
  have he : (fun j => ((2 : ℤ) : ℝ) * vMer086 p r h j)
      = (fun j => (2 : ℝ) * vMer086 p r h j) := by
    funext j; norm_num
  rw [hW, he]

/-- `m = -1` (opposite winding): the azimuthal partner flips sign. -/
theorem W075_omega_m_neg_one090 (p : Pair084) (hp : PairCore084 p) (r : ℝ)
    (hm : Mode084 (-1) p r) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    W075 p.1 r (omega075 hh0 hh1)
      = KWInterface073.WR073 h (s075 h) (uMer086 p r h)
          (fun j => -(vMer086 p r h j)) (du086 p r h) := by
  have hW := W075_omega_eq_WRm090 p hp (-1) r hm hh0 hh1
  have he : (fun j => (((-1 : ℤ)) : ℝ) * vMer086 p r h j)
      = (fun j => -(vMer086 p r h j)) := by
    funext j; norm_num
  rw [hW, he]

end KWLaneA090

end

#print axioms KWLaneA090.W075_omega_eq_WRm090
#print axioms KWLaneA090.W075_omega_eq_WIm090
#print axioms KWLaneA090.value_omega_eq_lift090
#print axioms KWLaneA090.value_omega_eq_liftI090
#print axioms KWLaneA090.W075_omega_m_one090
#print axioms KWLaneA090.W075_omega_m_zero090
