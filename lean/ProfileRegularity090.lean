/-
Packet 090 lane C: interior continuity of the winding-`m` profile density.

The ONLY hypotheses are `PairCore084 p` (the two accepted `SliceCore` clauses)
and `0 < r`.  No pole-vanishing, no assumed jet, no assumed continuity of the
meridian coefficients: the derivative slots `du086 / dv086` stay the LITERAL
`deriv` of the accepted meridian coefficient curves, and their continuity is
supplied by the accepted interior smoothness of the actual trace profile
(`KWTraceInterior070.traceProfile070_contDiffOn`) through the accepted
coordinate recipe of packet 067 (`KWGlobal067.contDiffOn_re067 / _im067`).
-/
import IntegerProfileData090
import TraceInterior070
import D1CompactAdmission067

set_option autoImplicit false
set_option maxHeartbeats 2000000

noncomputable section

namespace KWLaneC090

open KWDensity055
open KWData086
open KWInteger084
open KWProfileData090
open KWActual070
open KWGlobal067

/-! ### 1. The scalar coefficients of the chart are continuous on the interior. -/

theorem oneSubSq_pos090 {h : ℝ} (hh : h ∈ Set.Ioo (0 : ℝ) 1) : (0 : ℝ) < 1 - h ^ 2 := by
  have h0 : (0 : ℝ) < h := hh.1
  have h1 : h < 1 := hh.2
  nlinarith

theorem sCurve_pos090 {h : ℝ} (hh : h ∈ Set.Ioo (0 : ℝ) 1) :
    (0 : ℝ) < Real.sqrt (1 - h ^ 2) :=
  Real.sqrt_pos.mpr (oneSubSq_pos090 hh)

theorem continuousOn_h090 : ContinuousOn (fun h : ℝ => h) (Set.Ioo (0 : ℝ) 1) :=
  continuousOn_id

theorem continuousOn_s090 :
    ContinuousOn (fun h : ℝ => Real.sqrt (1 - h ^ 2)) (Set.Ioo (0 : ℝ) 1) :=
  KWTraceInterior070.contDiffOn_sCurve.continuousOn

theorem continuousOn_hinv090 : ContinuousOn (fun h : ℝ => h⁻¹) (Set.Ioo (0 : ℝ) 1) :=
  continuousOn_h090.inv₀ (fun _ hx => ne_of_gt hx.1)

theorem continuousOn_sinv090 :
    ContinuousOn (fun h : ℝ => (Real.sqrt (1 - h ^ 2))⁻¹) (Set.Ioo (0 : ℝ) 1) :=
  continuousOn_s090.inv₀ (fun _ hx => ne_of_gt (sCurve_pos090 hx))

/-! ### 2. The four literal `Fin 24` actions preserve slotwise continuity. -/

theorem slot_A090 {S : Set ℝ} {H G : ℝ → ℝ} {X : ℝ → Fin 24 → ℝ}
    (hh : ContinuousOn H S) (hg : ContinuousOn G S)
    (hih : ContinuousOn (fun t => (H t)⁻¹) S) (hig : ContinuousOn (fun t => (G t)⁻¹) S)
    (hx : ∀ j : Fin 24, ContinuousOn (fun t => X t j) S) (i : Fin 24) :
    ContinuousOn (fun t => A055 (H t) (G t) (X t) i) S := by
  fin_cases i <;>
    simp only [A055, div_eq_mul_inv] <;>
    repeat'
      first
        | exact hh
        | exact hg
        | exact hih
        | exact hig
        | exact hx _
        | exact continuousOn_const
        | apply ContinuousOn.add
        | apply ContinuousOn.sub
        | apply ContinuousOn.neg
        | apply ContinuousOn.mul
        | apply ContinuousOn.pow

theorem slot_D090 {S : Set ℝ} {H G : ℝ → ℝ} {X : ℝ → Fin 24 → ℝ}
    (hh : ContinuousOn H S) (hg : ContinuousOn G S)
    (hih : ContinuousOn (fun t => (H t)⁻¹) S) (hig : ContinuousOn (fun t => (G t)⁻¹) S)
    (hx : ∀ j : Fin 24, ContinuousOn (fun t => X t j) S) (i : Fin 24) :
    ContinuousOn (fun t => D055 (H t) (G t) (X t) i) S := by
  fin_cases i <;>
    simp only [D055, div_eq_mul_inv] <;>
    repeat'
      first
        | exact hh
        | exact hg
        | exact hih
        | exact hig
        | exact hx _
        | exact continuousOn_const
        | apply ContinuousOn.add
        | apply ContinuousOn.sub
        | apply ContinuousOn.neg
        | apply ContinuousOn.mul
        | apply ContinuousOn.pow

theorem slot_C090 {S : Set ℝ} {H G : ℝ → ℝ} {X : ℝ → Fin 24 → ℝ}
    (hh : ContinuousOn H S) (hg : ContinuousOn G S)
    (hih : ContinuousOn (fun t => (H t)⁻¹) S) (hig : ContinuousOn (fun t => (G t)⁻¹) S)
    (hx : ∀ j : Fin 24, ContinuousOn (fun t => X t j) S) (i : Fin 24) :
    ContinuousOn (fun t => Cphi055 (H t) (G t) (X t) i) S := by
  fin_cases i <;>
    simp only [Cphi055, div_eq_mul_inv] <;>
    repeat'
      first
        | exact hh
        | exact hg
        | exact hih
        | exact hig
        | exact hx _
        | exact continuousOn_const
        | apply ContinuousOn.add
        | apply ContinuousOn.sub
        | apply ContinuousOn.neg
        | apply ContinuousOn.mul
        | apply ContinuousOn.pow

theorem slot_G090 {S : Set ℝ} {H G : ℝ → ℝ} {X : ℝ → Fin 24 → ℝ}
    (hh : ContinuousOn H S) (hg : ContinuousOn G S)
    (hih : ContinuousOn (fun t => (H t)⁻¹) S) (hig : ContinuousOn (fun t => (G t)⁻¹) S)
    (hx : ∀ j : Fin 24, ContinuousOn (fun t => X t j) S) (i : Fin 24) :
    ContinuousOn (fun t => Gamma055 (H t) (G t) (X t) i) S := by
  fin_cases i <;>
    simp only [Gamma055, div_eq_mul_inv] <;>
    repeat'
      first
        | exact hh
        | exact hg
        | exact hih
        | exact hig
        | exact hx _
        | exact continuousOn_const
        | apply ContinuousOn.add
        | apply ContinuousOn.sub
        | apply ContinuousOn.neg
        | apply ContinuousOn.mul
        | apply ContinuousOn.pow

/-! ### 3. The four ACTUAL meridian coefficient families are continuous. -/

/-- The accepted meridian trace profile of the actual pair at radius `r`. -/
noncomputable def zeta090 (p : Pair084) (r : ℝ) : ℝ → Fin 24 → ℂ :=
  KWActual070.traceProfile070 p.1 p.2 r

theorem contDiffOn_zeta090 (p : Pair084) (hp : PairCore084 p) (r : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (zeta090 p r) (Set.Ioo (0 : ℝ) 1) := by
  obtain ⟨hR, hI⟩ := hp
  exact KWTraceInterior070.traceProfile070_contDiffOn p.1 p.2 hR hI r

theorem continuousOn_u090 (p : Pair084) (hp : PairCore084 p) (r : ℝ) (j : Fin 24) :
    ContinuousOn (fun t : ℝ => uMer086 p r t j) (Set.Ioo (0 : ℝ) 1) :=
  (KWGlobal067.contDiffOn_re067 (contDiffOn_zeta090 p hp r) j).continuousOn

theorem continuousOn_v090 (p : Pair084) (hp : PairCore084 p) (r : ℝ) (j : Fin 24) :
    ContinuousOn (fun t : ℝ => vMer086 p r t j) (Set.Ioo (0 : ℝ) 1) :=
  (KWGlobal067.contDiffOn_im067 (contDiffOn_zeta090 p hp r) j).continuousOn

theorem continuousOn_du090 (p : Pair084) (hp : PairCore084 p) (r : ℝ) (j : Fin 24) :
    ContinuousOn (fun t : ℝ => du086 p r t j) (Set.Ioo (0 : ℝ) 1) :=
  (KWGlobal067.contDiffOn_re067 (contDiffOn_zeta090 p hp r) j).continuousOn_deriv_of_isOpen
    isOpen_Ioo (by exact_mod_cast le_top)

theorem continuousOn_dv090 (p : Pair084) (hp : PairCore084 p) (r : ℝ) (j : Fin 24) :
    ContinuousOn (fun t : ℝ => dv086 p r t j) (Set.Ioo (0 : ℝ) 1) :=
  (KWGlobal067.contDiffOn_im067 (contDiffOn_zeta090 p hp r) j).continuousOn_deriv_of_isOpen
    isOpen_Ioo (by exact_mod_cast le_top)

/-! ### 4. The primary target. -/

/-- **Packet 090 lane C primary target.**  The winding-`m` profile density of an
actual core pair sampled at a positive radius is continuous on the open interior
`(0,1)` of the meridian height. -/
theorem profileDensity_continuousOn090 (p : Pair084) (hp : PairCore084 p) (m : ℤ)
    (r : ℝ) (hr : 0 < r) :
    ContinuousOn (KWProfileData090.profileDensity090 m p r) (Set.Ioo (0 : ℝ) 1) := by
  have hh := continuousOn_h090
  have hg := continuousOn_s090
  have hih := continuousOn_hinv090
  have hig := continuousOn_sinv090
  have hu := continuousOn_u090 p hp r
  have hv := continuousOn_v090 p hp r
  have hud := continuousOn_du090 p hp r
  have hvd := continuousOn_dv090 p hp r
  have ha : ∀ j : Fin 24,
      ContinuousOn (fun t : ℝ =>
        aVec090 m t (Real.sqrt (1 - t ^ 2)) (uMer086 p r t) (vMer086 p r t) (du086 p r t) j)
        (Set.Ioo (0 : ℝ) 1) := by
    intro j
    simp only [aVec090]
    exact ((slot_A090 hh hg hih hig hud j).add (slot_D090 hh hg hih hig hu j)).sub
      (continuousOn_const.mul (slot_C090 hh hg hih hig hv j))
  have hb : ∀ j : Fin 24,
      ContinuousOn (fun t : ℝ =>
        bVec090 m t (Real.sqrt (1 - t ^ 2)) (uMer086 p r t) (vMer086 p r t) (dv086 p r t) j)
        (Set.Ioo (0 : ℝ) 1) := by
    intro j
    simp only [bVec090]
    exact ((slot_A090 hh hg hih hig hvd j).add (slot_D090 hh hg hih hig hv j)).add
      (continuousOn_const.mul (slot_C090 hh hg hih hig hu j))
  have hGa := slot_G090 hh hg hih hig ha
  have hGb := slot_G090 hh hg hih hig hb
  show ContinuousOn (fun t : ℝ => KWProfileData090.profileDensity090 m p r t)
    (Set.Ioo (0 : ℝ) 1)
  simp only [KWProfileData090.profileDensity090, KWProfileData090.density090, pair24055]
  exact ((((continuousOn_finset_sum Finset.univ (fun j _ => (ha j).pow 2)).add
      (continuousOn_finset_sum Finset.univ (fun j _ => (hb j).pow 2))).add
      (continuousOn_finset_sum Finset.univ (fun j _ => (hu j).mul (hGa j)))).add
      (continuousOn_finset_sum Finset.univ (fun j _ => (hv j).mul (hGb j))))

end KWLaneC090

#print axioms KWLaneC090.profileDensity_continuousOn090
