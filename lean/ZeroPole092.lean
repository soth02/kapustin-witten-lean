/-
Packet 092 — the ACTUAL zero-mode pole law and the chart/ray identity.

Two parent obligations of the frozen 092 plan are discharged here.

* **Pole law.**  `Mode084 0 p r` evaluated at the NORTH POLE and at angle `π` forces
  the value `X070 p.1 p.2 r north` to be a fixed point of the finite frame rotation
  `Uc066 π`.  The literal generator `J065` squares to minus the projection onto the
  twelve slots `{0,1,2,9,10,11,12,13,14,21,22,23}`, so `U065 π = 1 - 2 P` acts as `-1`
  exactly on those slots.  Slots `10, 11, 13, 14` — the ones entering the THIRD
  coordinate of both frozen selectors — therefore vanish at the pole, while the slots
  `18, 4, 8` and `15, 5, 7` of the first two coordinates sit in the `+1` eigenspace and
  are NOT forced to vanish.  Zero winding kills only the scalar phase `Phase066 (0*π)`;
  the finite frame rotation `Uc066 π` survives and is the whole content of the law.

* **Chart/ray identity.**  At angle `0` the accepted Cartesian cap chart
  `poleChart070` restricted to the ray `(s(h), 0)` is exactly the accepted meridian
  trace profile, so the four frozen profiles agree with a genuinely smooth local
  chart on the whole interior, not merely at one point.

No sign, no bound, no integrability and no physical correspondence is claimed here.
-/
import FamilyIAdmissionData092
import TracePole070

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

namespace KWZeroPole092

open KWAdmission092
open KWData086
open KWInteger084
open KWA3StaticSlices
open KWActual070
open KWTracePole070
open KWPole066
open KWPole065
open Set
open scoped ContDiff

/-! ### 1. Vector-level selectors (the frozen profile selectors, un-curried). -/

/-- The frozen family-A selector acting on a single 24-vector. -/
noncomputable def selA092 (w : Fin 24 → ℝ) : Fin 3 → ℝ :=
  ![w 18, (w 4 + w 8) / 2, (-w 10 + w 14) / 2]
/-- The frozen family-B selector acting on a single 24-vector. -/
noncomputable def selB092 (w : Fin 24 → ℝ) : Fin 3 → ℝ :=
  ![-w 15, (w 5 - w 7) / 2, (-w 11 - w 13) / 2]

theorem familyA092_sel (z : ℝ → Fin 24 → ℝ) (h : ℝ) :
    KWAdmission092.familyA092 z h = selA092 (z h) := rfl
theorem familyB092_sel (z : ℝ → Fin 24 → ℝ) (h : ℝ) :
    KWAdmission092.familyB092 z h = selB092 (z h) := rfl

theorem selA092_two (w : Fin 24 → ℝ) : selA092 w 2 = (-w 10 + w 14) / 2 := rfl
theorem selB092_two (w : Fin 24 → ℝ) : selB092 w 2 = (-w 11 - w 13) / 2 := rfl

/-! ### 2. The literal generator squares to minus a coordinate projection. -/

theorem J065_sq_10 (x : Fin 24 → ℝ) : J065 (J065 x) 10 = -x 10 := rfl
theorem J065_sq_11 (x : Fin 24 → ℝ) : J065 (J065 x) 11 = -x 11 := rfl
theorem J065_sq_13 (x : Fin 24 → ℝ) : J065 (J065 x) 13 = -x 13 := rfl
theorem J065_sq_14 (x : Fin 24 → ℝ) : J065 (J065 x) 14 = -x 14 := rfl

/-- `U065 π x i = x i + 2 * J² x i`, from `sin π = 0` and `cos π = -1`. -/
theorem U065_pi_apply (x : Fin 24 → ℝ) (i : Fin 24) :
    U065 Real.pi x i = x i + 2 * J065 (J065 x) i := by
  simp only [U065, Real.sin_pi, Real.cos_pi, zero_mul, add_zero]
  ring

/-- A slot in the `-1` eigenspace of `U065 π` vanishes on every fixed vector. -/
theorem eigen_zero092 {x : Fin 24 → ℝ} (hx : U065 Real.pi x = x) {i : Fin 24}
    (hi : J065 (J065 x) i = -x i) : x i = 0 := by
  have h := congrFun hx i
  rw [U065_pi_apply x i, hi] at h
  linarith

/-! ### 3. The north pole and its rotation invariance. -/

/-- The north pole of the unit sphere. -/
def north092 : SpatialPoint := ![0, 0, 1]

theorem north092_unit : (∑ i, north092 i ^ 2) = 1 := by
  simp [north092, Fin.sum_univ_three]

theorem north092_pos : (0 : ℝ) < north092 2 := by
  simp [north092]

theorem rot070_north092 (φ : ℝ) : rot070 φ north092 = north092 := by
  funext i
  fin_cases i <;> simp [rot070, north092]

/-! ### 4. The actual zero-mode pole law. -/

/-- The actual value of the trace at the north pole of the sphere of radius `r`. -/
noncomputable def poleValue092 (p : Pair084) (r : ℝ) : Fin 24 → ℂ :=
  X070 p.1 p.2 r north092

/-- **Zero-mode frame invariance.**  `Mode084 0 p r` at the north pole and angle `π`
says the pole value is fixed by the finite frame rotation `Uc066 π`.  The winding
index enters only through `Phase066 (0 * π) = 1`; the frame rotation remains. -/
theorem poleValue_fixed092 (p : Pair084) (r : ℝ) (hm : Mode084 0 p r) :
    Uc066 Real.pi (poleValue092 p r) = poleValue092 p r := by
  have h := hm north092 north092_unit north092_pos Real.pi
  rw [rot070_north092] at h
  funext j
  have hj := congrFun h j
  have hph : Phase066 (((0 : ℤ) : ℝ) * Real.pi) = 1 := by
    simp [Phase066]
  simp only [Xi084, hph, mul_one] at hj
  exact hj.symm

/-- The real part of the pole value is fixed by `U065 π`. -/
theorem poleRe_fixed092 (p : Pair084) (r : ℝ) (hm : Mode084 0 p r) :
    U065 Real.pi (re066 (poleValue092 p r)) = re066 (poleValue092 p r) := by
  rw [← Uc066_re066 Real.pi (poleValue092 p r), poleValue_fixed092 p r hm]

/-- The imaginary part of the pole value is fixed by `U065 π`. -/
theorem poleIm_fixed092 (p : Pair084) (r : ℝ) (hm : Mode084 0 p r) :
    U065 Real.pi (im066 (poleValue092 p r)) = im066 (poleValue092 p r) := by
  rw [← Uc066_im066 Real.pi (poleValue092 p r), poleValue_fixed092 p r hm]

/-- **The actual zero-mode pole law, family A.**  The third selector coordinate of
the real pole value vanishes. -/
theorem poleLaw_reA092 (p : Pair084) (r : ℝ) (hm : Mode084 0 p r) :
    selA092 (re066 (poleValue092 p r)) 2 = 0 := by
  have hfix := poleRe_fixed092 p r hm
  have h10 : re066 (poleValue092 p r) 10 = 0 :=
    eigen_zero092 hfix (J065_sq_10 _)
  have h14 : re066 (poleValue092 p r) 14 = 0 :=
    eigen_zero092 hfix (J065_sq_14 _)
  rw [selA092_two, h10, h14]
  norm_num

/-- **The actual zero-mode pole law, family B.** -/
theorem poleLaw_reB092 (p : Pair084) (r : ℝ) (hm : Mode084 0 p r) :
    selB092 (re066 (poleValue092 p r)) 2 = 0 := by
  have hfix := poleRe_fixed092 p r hm
  have h11 : re066 (poleValue092 p r) 11 = 0 :=
    eigen_zero092 hfix (J065_sq_11 _)
  have h13 : re066 (poleValue092 p r) 13 = 0 :=
    eigen_zero092 hfix (J065_sq_13 _)
  rw [selB092_two, h11, h13]
  norm_num

/-- **The actual zero-mode pole law, family A, imaginary part.** -/
theorem poleLaw_imA092 (p : Pair084) (r : ℝ) (hm : Mode084 0 p r) :
    selA092 (im066 (poleValue092 p r)) 2 = 0 := by
  have hfix := poleIm_fixed092 p r hm
  have h10 : im066 (poleValue092 p r) 10 = 0 :=
    eigen_zero092 hfix (J065_sq_10 _)
  have h14 : im066 (poleValue092 p r) 14 = 0 :=
    eigen_zero092 hfix (J065_sq_14 _)
  rw [selA092_two, h10, h14]
  norm_num

/-- **The actual zero-mode pole law, family B, imaginary part.** -/
theorem poleLaw_imB092 (p : Pair084) (r : ℝ) (hm : Mode084 0 p r) :
    selB092 (im066 (poleValue092 p r)) 2 = 0 := by
  have hfix := poleIm_fixed092 p r hm
  have h11 : im066 (poleValue092 p r) 11 = 0 :=
    eigen_zero092 hfix (J065_sq_11 _)
  have h13 : im066 (poleValue092 p r) 13 = 0 :=
    eigen_zero092 hfix (J065_sq_13 _)
  rw [selB092_two, h11, h13]
  norm_num

/-! ### 5. The chart at the chart origin IS the pole value. -/

theorem capPoint_origin092 (r : ℝ) : capPoint070 r (0, 0) = fun i => r * north092 i := by
  funext i
  fin_cases i <;> simp [capPoint070, north092]

theorem poleChart_origin092 (p : Pair084) (r : ℝ) :
    poleChart070 p.1 p.2 r (0, 0) = poleValue092 p r :=
  calc poleChart070 p.1 p.2 r (0, 0)
      = complexAt070 p.1 p.2 (capPoint070 r (0, 0)) := rfl
    _ = complexAt070 p.1 p.2 (fun i => r * north092 i) := by rw [capPoint_origin092]
    _ = poleValue092 p r := rfl

/-! ### 6. The chart along the zero-angle ray IS the meridian trace profile. -/

theorem rot070_zero_eq092 (h : ℝ) : rot070 0 (meridian070 h) = meridian070 h := by
  funext i
  fin_cases i <;> simp [rot070, meridian070]

theorem poleChart_ray092 (p : Pair084) (r h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) :
    poleChart070 p.1 p.2 r (Real.sqrt (1 - h ^ 2), 0)
      = KWActual070.traceProfile070 p.1 p.2 r h := by
  have hray := capPoint_ray070 r h 0 hh0 hh1
  rw [rot070_zero_eq092] at hray
  have hpt : (Real.sqrt (1 - h ^ 2), (0 : ℝ))
      = (KWCompact061.sCurve061 h * Real.cos 0, KWCompact061.sCurve061 h * Real.sin 0) := by
    simp [KWCompact061.sCurve061]
  calc poleChart070 p.1 p.2 r (Real.sqrt (1 - h ^ 2), 0)
      = poleChart070 p.1 p.2 r
          (KWCompact061.sCurve061 h * Real.cos 0, KWCompact061.sCurve061 h * Real.sin 0) := by
        rw [hpt]
    _ = complexAt070 p.1 p.2
          (capPoint070 r (KWCompact061.sCurve061 h * Real.cos 0,
            KWCompact061.sCurve061 h * Real.sin 0)) := rfl
    _ = complexAt070 p.1 p.2 (fun i => r * meridian070 h i) := by rw [hray]
    _ = KWActual070.traceProfile070 p.1 p.2 r h := rfl

/-! ### 7. The four frozen profiles agree with an explicit chart along the ray. -/

/-- The family-A real chart. -/
noncomputable def chartUA092 (p : Pair084) (r : ℝ) : ℝ × ℝ → (Fin 3 → ℝ) :=
  fun q => selA092 (re066 (poleChart070 p.1 p.2 r q))
/-- The family-B real chart. -/
noncomputable def chartUB092 (p : Pair084) (r : ℝ) : ℝ × ℝ → (Fin 3 → ℝ) :=
  fun q => selB092 (re066 (poleChart070 p.1 p.2 r q))
/-- The family-A imaginary chart. -/
noncomputable def chartVA092 (p : Pair084) (r : ℝ) : ℝ × ℝ → (Fin 3 → ℝ) :=
  fun q => selA092 (im066 (poleChart070 p.1 p.2 r q))
/-- The family-B imaginary chart. -/
noncomputable def chartVB092 (p : Pair084) (r : ℝ) : ℝ × ℝ → (Fin 3 → ℝ) :=
  fun q => selB092 (im066 (poleChart070 p.1 p.2 r q))

theorem agree_uA092 (p : Pair084) (r h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) :
    KWAdmission092.uA092 p r h = chartUA092 p r (Real.sqrt (1 - h ^ 2), 0) :=
  calc KWAdmission092.uA092 p r h
      = selA092 (re066 (KWActual070.traceProfile070 p.1 p.2 r h)) := rfl
    _ = selA092 (re066 (poleChart070 p.1 p.2 r (Real.sqrt (1 - h ^ 2), 0))) := by
          rw [poleChart_ray092 p r h hh0 hh1]
    _ = chartUA092 p r (Real.sqrt (1 - h ^ 2), 0) := rfl

theorem agree_uB092 (p : Pair084) (r h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) :
    KWAdmission092.uB092 p r h = chartUB092 p r (Real.sqrt (1 - h ^ 2), 0) :=
  calc KWAdmission092.uB092 p r h
      = selB092 (re066 (KWActual070.traceProfile070 p.1 p.2 r h)) := rfl
    _ = selB092 (re066 (poleChart070 p.1 p.2 r (Real.sqrt (1 - h ^ 2), 0))) := by
          rw [poleChart_ray092 p r h hh0 hh1]
    _ = chartUB092 p r (Real.sqrt (1 - h ^ 2), 0) := rfl

theorem agree_vA092 (p : Pair084) (r h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) :
    KWAdmission092.vA092 p r h = chartVA092 p r (Real.sqrt (1 - h ^ 2), 0) :=
  calc KWAdmission092.vA092 p r h
      = selA092 (im066 (KWActual070.traceProfile070 p.1 p.2 r h)) := rfl
    _ = selA092 (im066 (poleChart070 p.1 p.2 r (Real.sqrt (1 - h ^ 2), 0))) := by
          rw [poleChart_ray092 p r h hh0 hh1]
    _ = chartVA092 p r (Real.sqrt (1 - h ^ 2), 0) := rfl

theorem agree_vB092 (p : Pair084) (r h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) :
    KWAdmission092.vB092 p r h = chartVB092 p r (Real.sqrt (1 - h ^ 2), 0) :=
  calc KWAdmission092.vB092 p r h
      = selB092 (im066 (KWActual070.traceProfile070 p.1 p.2 r h)) := rfl
    _ = selB092 (im066 (poleChart070 p.1 p.2 r (Real.sqrt (1 - h ^ 2), 0))) := by
          rw [poleChart_ray092 p r h hh0 hh1]
    _ = chartVB092 p r (Real.sqrt (1 - h ^ 2), 0) := rfl

/-! ### 8. The chart origin values of the third coordinate vanish. -/

theorem chartUA_origin_two092 (p : Pair084) (r : ℝ) (hm : Mode084 0 p r) :
    chartUA092 p r (0, 0) 2 = 0 := by
  show selA092 (re066 (poleChart070 p.1 p.2 r (0, 0))) 2 = 0
  rw [poleChart_origin092]
  exact poleLaw_reA092 p r hm

theorem chartUB_origin_two092 (p : Pair084) (r : ℝ) (hm : Mode084 0 p r) :
    chartUB092 p r (0, 0) 2 = 0 := by
  show selB092 (re066 (poleChart070 p.1 p.2 r (0, 0))) 2 = 0
  rw [poleChart_origin092]
  exact poleLaw_reB092 p r hm

theorem chartVA_origin_two092 (p : Pair084) (r : ℝ) (hm : Mode084 0 p r) :
    chartVA092 p r (0, 0) 2 = 0 := by
  show selA092 (im066 (poleChart070 p.1 p.2 r (0, 0))) 2 = 0
  rw [poleChart_origin092]
  exact poleLaw_imA092 p r hm

theorem chartVB_origin_two092 (p : Pair084) (r : ℝ) (hm : Mode084 0 p r) :
    chartVB092 p r (0, 0) 2 = 0 := by
  show selB092 (im066 (poleChart070 p.1 p.2 r (0, 0))) 2 = 0
  rw [poleChart_origin092]
  exact poleLaw_imB092 p r hm

/-! ### 9. Smoothness of the four charts at the chart origin. -/

theorem contDiffAt_chartCoord092 (p : Pair084) (hp : PairCore084 p) (r : ℝ)
    (j : Fin 24) :
    ContDiffAt ℝ 1 (fun q : ℝ × ℝ => (poleChart070 p.1 p.2 r q j).re) (0, 0) := by
  obtain ⟨hR, hI⟩ := hp
  have hfull : ContDiffAt ℝ (∞ : WithTop ℕ∞) (poleChart070 p.1 p.2 r) (0, 0) :=
    contDiffAt_poleChart070 p.1 p.2 hR hI r
  have h1 : ContDiffAt ℝ (1 : WithTop ℕ∞) (poleChart070 p.1 p.2 r) (0, 0) :=
    hfull.of_le (by exact_mod_cast le_top)
  exact Complex.reCLM.contDiff.comp_contDiffAt _ (contDiffAt_pi.1 h1 j)

theorem contDiffAt_chartCoordIm092 (p : Pair084) (hp : PairCore084 p) (r : ℝ)
    (j : Fin 24) :
    ContDiffAt ℝ 1 (fun q : ℝ × ℝ => (poleChart070 p.1 p.2 r q j).im) (0, 0) := by
  obtain ⟨hR, hI⟩ := hp
  have hfull : ContDiffAt ℝ (∞ : WithTop ℕ∞) (poleChart070 p.1 p.2 r) (0, 0) :=
    contDiffAt_poleChart070 p.1 p.2 hR hI r
  have h1 : ContDiffAt ℝ (1 : WithTop ℕ∞) (poleChart070 p.1 p.2 r) (0, 0) :=
    hfull.of_le (by exact_mod_cast le_top)
  exact Complex.imCLM.contDiff.comp_contDiffAt _ (contDiffAt_pi.1 h1 j)

theorem contDiffAt_chartUA092 (p : Pair084) (hp : PairCore084 p) (r : ℝ) :
    ContDiffAt ℝ 1 (chartUA092 p r) (0, 0) := by
  refine contDiffAt_pi.2 (fun i => ?_)
  fin_cases i
  · exact contDiffAt_chartCoord092 p hp r 18
  · exact ((contDiffAt_chartCoord092 p hp r 4).add
      (contDiffAt_chartCoord092 p hp r 8)).div_const 2
  · exact ((contDiffAt_chartCoord092 p hp r 10).neg.add
      (contDiffAt_chartCoord092 p hp r 14)).div_const 2

theorem contDiffAt_chartUB092 (p : Pair084) (hp : PairCore084 p) (r : ℝ) :
    ContDiffAt ℝ 1 (chartUB092 p r) (0, 0) := by
  refine contDiffAt_pi.2 (fun i => ?_)
  fin_cases i
  · exact (contDiffAt_chartCoord092 p hp r 15).neg
  · exact ((contDiffAt_chartCoord092 p hp r 5).sub
      (contDiffAt_chartCoord092 p hp r 7)).div_const 2
  · exact ((contDiffAt_chartCoord092 p hp r 11).neg.sub
      (contDiffAt_chartCoord092 p hp r 13)).div_const 2

theorem contDiffAt_chartVA092 (p : Pair084) (hp : PairCore084 p) (r : ℝ) :
    ContDiffAt ℝ 1 (chartVA092 p r) (0, 0) := by
  refine contDiffAt_pi.2 (fun i => ?_)
  fin_cases i
  · exact contDiffAt_chartCoordIm092 p hp r 18
  · exact ((contDiffAt_chartCoordIm092 p hp r 4).add
      (contDiffAt_chartCoordIm092 p hp r 8)).div_const 2
  · exact ((contDiffAt_chartCoordIm092 p hp r 10).neg.add
      (contDiffAt_chartCoordIm092 p hp r 14)).div_const 2

theorem contDiffAt_chartVB092 (p : Pair084) (hp : PairCore084 p) (r : ℝ) :
    ContDiffAt ℝ 1 (chartVB092 p r) (0, 0) := by
  refine contDiffAt_pi.2 (fun i => ?_)
  fin_cases i
  · exact (contDiffAt_chartCoordIm092 p hp r 15).neg
  · exact ((contDiffAt_chartCoordIm092 p hp r 5).sub
      (contDiffAt_chartCoordIm092 p hp r 7)).div_const 2
  · exact ((contDiffAt_chartCoordIm092 p hp r 11).neg.sub
      (contDiffAt_chartCoordIm092 p hp r 13)).div_const 2

end KWZeroPole092
