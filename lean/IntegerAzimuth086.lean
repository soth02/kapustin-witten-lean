/-
Packet 086 lane B: the ALL-ANGLE azimuthal derivative of the actual slot
coefficients at integer winding `m`, plus the phase transport of that data
through the frame rotation `UH076`.

Generalises the accepted charge-one targets
`KWModeDeriv076.rotated_azimuth_deriv076_R / _I` and
`KWLaneC077.liftB_R077 / liftB_I077` from `m = 1` to an arbitrary integer
winding `m`.  Nothing about the matrix exponential or the mode law is reproved:
the value of the rotated coefficient is the accepted `KWIntPhys085.coeff085_R /
coeff085_I`, and the transport is the accepted `KWIntPhys085.UH076_pairC085 /
UH076_pairD085`.

Sign control (PI-003/022): the winding is POSITIVE and the winding index scales
the OTHER component, so the real derivative is `J065 U - m * V` and the
imaginary one is `J065 V + m * U`.  A norm-only check cannot separate these from
their `m`-deleted or sign-flipped variants, so the discriminating control at the
end EVALUATES the formula at an explicit nonzero fixture with `m = 2`.
-/
import IntegerDerivativeData086

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

namespace KWAzimuthM086

open KWRegularityImports KWValueCarrier KWAngularOperator KWSingular035 KWSingular035B KWFull042
open KWDensity055 KWPole065 KWActual070 KWInterface073 KWPhysDeriv
open KWA3StaticSlices KWA3SliceCore KWCSliceJets KWPhysPolar KWAngularCarrier
open KWPole066 KWGlobal067
open Metric Set Finset
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical
open KWDeriv075 KWAssembly075 KWRot076 KWModeRot076 KWActualRot076
open KWActualRot077
open KWInteger084
open KWIntPhys085
open KWData086

/-! ## 1. The generator derivative of the accepted finite rotation `U065` -/

/-- `J065` is linear on each slot; here only the cube relation `J^3 = -J`
combined with `U065 φ = 1 + sin φ J + (1 - cos φ) J^2` is needed. -/
theorem hasDerivAt_U065_086 (x : Fin 24 → ℝ) (j : Fin 24) (φ : ℝ) :
    HasDerivAt (fun θ : ℝ => U065 θ x j) (J065 (U065 φ x) j) φ := by
  have h1 : HasDerivAt (fun θ : ℝ => Real.sin θ * J065 x j) (Real.cos φ * J065 x j) φ :=
    (Real.hasDerivAt_sin φ).mul_const _
  have h2 : HasDerivAt (fun θ : ℝ => (1 - Real.cos θ) * J065 (J065 x) j)
      (Real.sin φ * J065 (J065 x) j) φ := by
    have h := ((Real.hasDerivAt_cos φ).const_sub 1).mul_const (J065 (J065 x) j)
    simpa using h
  have h3 : HasDerivAt (fun θ : ℝ => x j + Real.sin θ * J065 x j
      + (1 - Real.cos θ) * J065 (J065 x) j)
      (0 + Real.cos φ * J065 x j + Real.sin φ * J065 (J065 x) j) φ :=
    ((hasDerivAt_const φ (x j)).add h1).add h2
  have hval : (0 : ℝ) + Real.cos φ * J065 x j + Real.sin φ * J065 (J065 x) j
      = J065 (U065 φ x) j := by
    fin_cases j <;> simp [J065, U065] <;> ring
  rw [← hval]
  exact h3

/-! ## 2. The winding-`m` azimuthal derivatives of the real coefficient pair -/

theorem hasDerivAt_phaseCos086 (m : ℤ) (φ : ℝ) :
    HasDerivAt (fun θ : ℝ => Real.cos ((m : ℝ) * θ)) (-Real.sin ((m : ℝ) * φ) * (m : ℝ)) φ := by
  have hlin : HasDerivAt (fun θ : ℝ => (m : ℝ) * θ) (m : ℝ) φ := by
    simpa using (hasDerivAt_id φ).const_mul ((m : ℝ))
  simpa [Function.comp] using (Real.hasDerivAt_cos ((m : ℝ) * φ)).comp φ hlin

theorem hasDerivAt_phaseSin086 (m : ℤ) (φ : ℝ) :
    HasDerivAt (fun θ : ℝ => Real.sin ((m : ℝ) * θ)) (Real.cos ((m : ℝ) * φ) * (m : ℝ)) φ := by
  have hlin : HasDerivAt (fun θ : ℝ => (m : ℝ) * θ) (m : ℝ) φ := by
    simpa using (hasDerivAt_id φ).const_mul ((m : ℝ))
  simpa [Function.comp] using (Real.hasDerivAt_sin ((m : ℝ) * φ)).comp φ hlin

theorem hasDerivAt_Um086 (m : ℤ) (u v : Fin 24 → ℝ) (j : Fin 24) (φ : ℝ) :
    HasDerivAt (fun θ : ℝ => Um086 m θ u v j)
      (J065 (Um086 m φ u v) j - (m : ℝ) * Vm086 m φ u v j) φ := by
  have h := ((hasDerivAt_phaseCos086 m φ).mul (hasDerivAt_U065_086 u j φ)).sub
    ((hasDerivAt_phaseSin086 m φ).mul (hasDerivAt_U065_086 v j φ))
  have hfun : (fun θ : ℝ => Um086 m θ u v j)
      = fun θ : ℝ => Real.cos ((m : ℝ) * θ) * U065 θ u j
          - Real.sin ((m : ℝ) * θ) * U065 θ v j := rfl
  have hval : -Real.sin ((m : ℝ) * φ) * (m : ℝ) * U065 φ u j
        + Real.cos ((m : ℝ) * φ) * J065 (U065 φ u) j
        - (Real.cos ((m : ℝ) * φ) * (m : ℝ) * U065 φ v j
            + Real.sin ((m : ℝ) * φ) * J065 (U065 φ v) j)
      = J065 (Um086 m φ u v) j - (m : ℝ) * Vm086 m φ u v j := by
    fin_cases j <;> simp [Um086, Vm086, U065, J065] <;> ring
  rw [hfun, ← hval]
  exact h

theorem hasDerivAt_Vm086 (m : ℤ) (u v : Fin 24 → ℝ) (j : Fin 24) (φ : ℝ) :
    HasDerivAt (fun θ : ℝ => Vm086 m θ u v j)
      (J065 (Vm086 m φ u v) j + (m : ℝ) * Um086 m φ u v j) φ := by
  have h := ((hasDerivAt_phaseSin086 m φ).mul (hasDerivAt_U065_086 u j φ)).add
    ((hasDerivAt_phaseCos086 m φ).mul (hasDerivAt_U065_086 v j φ))
  have hfun : (fun θ : ℝ => Vm086 m θ u v j)
      = fun θ : ℝ => Real.sin ((m : ℝ) * θ) * U065 θ u j
          + Real.cos ((m : ℝ) * θ) * U065 θ v j := rfl
  have hval : Real.cos ((m : ℝ) * φ) * (m : ℝ) * U065 φ u j
        + Real.sin ((m : ℝ) * φ) * J065 (U065 φ u) j
        + (-Real.sin ((m : ℝ) * φ) * (m : ℝ) * U065 φ v j
            + Real.cos ((m : ℝ) * φ) * J065 (U065 φ v) j)
      = J065 (Vm086 m φ u v) j + (m : ℝ) * Um086 m φ u v j := by
    fin_cases j <;> simp [Um086, Vm086, U065, J065] <;> ring
  rw [hfun, ← hval]
  exact h

/-! ## 3. The azimuthal trace of the actual coefficient is the closed form -/

theorem P076_eq_Um086 (p : Pair084) (m : ℤ) (r : ℝ) (hm : Mode084 m p r)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (j : Fin 24) :
    P076 (fun z => sliceCoefficient p.1 z (slot070 j)) r h
      = fun θ : ℝ => Um086 m θ (uMer085 p r h) (vMer085 p r h) j := by
  funext θ
  exact coeff085_R p r m hm hh0 hh1 θ j

theorem P076_eq_Vm086 (p : Pair084) (m : ℤ) (r : ℝ) (hm : Mode084 m p r)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (j : Fin 24) :
    P076 (fun z => sliceCoefficient p.2 z (slot070 j)) r h
      = fun θ : ℝ => Vm086 m θ (uMer085 p r h) (vMer085 p r h) j := by
  funext θ
  exact coeff085_I p r m hm hh0 hh1 θ j

/-! ## 4. The two parent azimuthal targets at integer winding -/

/-- **Lane B target (first field).**  Positive winding `m`, arbitrary angle. -/
theorem azimuth086_R (p : Pair084) (m : ℤ) (r : ℝ) (hm : Mode084 m p r)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (φ : ℝ) (j : Fin 24) :
    HasDerivAt (P076 (fun z => sliceCoefficient p.1 z (slot070 j)) r h)
      (J065 (Um086 m φ (uMer085 p r h) (vMer085 p r h)) j
        - (m : ℝ) * Vm086 m φ (uMer085 p r h) (vMer085 p r h) j) φ := by
  rw [P076_eq_Um086 p m r hm hh0 hh1 j]
  exact hasDerivAt_Um086 m (uMer085 p r h) (vMer085 p r h) j φ

/-- **Lane B target (second field).**  Positive winding `m`, arbitrary angle. -/
theorem azimuth086_I (p : Pair084) (m : ℤ) (r : ℝ) (hm : Mode084 m p r)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (φ : ℝ) (j : Fin 24) :
    HasDerivAt (P076 (fun z => sliceCoefficient p.2 z (slot070 j)) r h)
      (J065 (Vm086 m φ (uMer085 p r h) (vMer085 p r h)) j
        + (m : ℝ) * Um086 m φ (uMer085 p r h) (vMer085 p r h) j) φ := by
  rw [P076_eq_Vm086 p m r hm hh0 hh1 j]
  exact hasDerivAt_Vm086 m (uMer085 p r h) (vMer085 p r h) j φ

/-! ## 5. Phase transport of the azimuthal data through `UH076` -/

theorem liftB086_R (m : ℤ) (φ : ℝ) (u v : Fin 24 → ℝ) :
    UH076 φ (Real.cos ((m : ℝ) * φ) • lift073 (fun j => J065 u j - (m : ℝ) * v j)
        + (-Real.sin ((m : ℝ) * φ)) • lift073 (fun j => J065 v j + (m : ℝ) * u j))
      = lift073 (fun j => J065 (Um086 m φ u v) j - (m : ℝ) * Vm086 m φ u v j) := by
  rw [UH076_pairC085]
  refine lift073_ext ?_
  intro j
  fin_cases j <;> simp [Um086, Vm086, U065, J065] <;> ring

theorem liftB086_I (m : ℤ) (φ : ℝ) (u v : Fin 24 → ℝ) :
    UH076 φ (Real.sin ((m : ℝ) * φ) • lift073 (fun j => J065 u j - (m : ℝ) * v j)
        + Real.cos ((m : ℝ) * φ) • lift073 (fun j => J065 v j + (m : ℝ) * u j))
      = lift073 (fun j => J065 (Vm086 m φ u v) j + (m : ℝ) * Um086 m φ u v j) := by
  rw [UH076_pairD085]
  refine lift073_ext ?_
  intro j
  fin_cases j <;> simp [Um086, Vm086, U065, J065] <;> ring

/-! ## 6. Discriminating control: the formula EVALUATED at a nonzero fixture

The mutation this rules out is deleting (or mis-scaling) the winding term
`- (m : ℝ) * Vm086 …` in `azimuth086_R`.  A restatement of the coefficient
cannot see that term, so the control instantiates the derivative formula at an
explicit nonzero `(u, v)` with `m = 2` and `φ = 0` and computes both values. -/

/-- Fixture: the first field carries a single unit in slot 21. -/
noncomputable def uCtrl086 : Fin 24 → ℝ := fun i => if i = (21 : Fin 24) then 1 else 0

/-- Fixture: the second field carries a single unit in slot 0. -/
noncomputable def vCtrl086 : Fin 24 → ℝ := fun i => if i = (0 : Fin 24) then 1 else 0

theorem uCtrl086_ne_zero : uCtrl086 ≠ 0 := by
  intro hcon
  have h := congrFun hcon (21 : Fin 24)
  simp [uCtrl086] at h

theorem vCtrl086_ne_zero : vCtrl086 ≠ 0 := by
  intro hcon
  have h := congrFun hcon (0 : Fin 24)
  simp [vCtrl086] at h

/-- The `m`-deleted formula evaluates to `1` at the fixture. -/
theorem ctrlB086_deleted_value :
    J065 (Um086 2 0 uCtrl086 vCtrl086) 0 = 1 := by
  norm_num [Um086, U065, J065, uCtrl086, vCtrl086]

/-- The FULL `m = 2` formula evaluates to `-1` at the same fixture. -/
theorem ctrlB086_full_value :
    J065 (Um086 2 0 uCtrl086 vCtrl086) 0
        - ((2 : ℤ) : ℝ) * Vm086 2 0 uCtrl086 vCtrl086 0 = -1 := by
  norm_num [Um086, Vm086, U065, J065, uCtrl086, vCtrl086]

/-- **Discriminating control.**  Deleting the winding term changes the value. -/
theorem ctrlB086_discriminates :
    J065 (Um086 2 0 uCtrl086 vCtrl086) 0
        - ((2 : ℤ) : ℝ) * Vm086 2 0 uCtrl086 vCtrl086 0
      ≠ J065 (Um086 2 0 uCtrl086 vCtrl086) 0 := by
  rw [ctrlB086_full_value, ctrlB086_deleted_value]
  norm_num

/-- The proved derivative lemma, instantiated at the fixture: the derivative is
the nonzero number `-1`, not the `m`-deleted value `1`. -/
theorem ctrlB086_deriv_fixture :
    HasDerivAt (fun θ : ℝ => Um086 2 θ uCtrl086 vCtrl086 0) (-1) 0 := by
  have h := hasDerivAt_Um086 2 uCtrl086 vCtrl086 0 0
  rwa [ctrlB086_full_value] at h

/-! ### Retained `m = 0` witness: the formula collapses to `J065 u` -/

theorem ctrlB086_m0_general (u v : Fin 24 → ℝ) (j : Fin 24) :
    J065 (Um086 0 0 u v) j - ((0 : ℤ) : ℝ) * Vm086 0 0 u v j = J065 u j := by
  have hU : Um086 0 0 u v = u := by
    funext i; simp [Um086, U065]
  rw [hU]
  ring

theorem ctrlB086_m0_value :
    J065 (Um086 0 0 uCtrl086 vCtrl086) 0 - ((0 : ℤ) : ℝ) * Vm086 0 0 uCtrl086 vCtrl086 0 = 1 := by
  rw [ctrlB086_m0_general uCtrl086 vCtrl086 0]
  norm_num [J065, uCtrl086]

end KWAzimuthM086
