/-
Packet 081 parent consumer module.

Two jobs, and NO projector:

  * `§1` the literal UNPACKING of a 24-slot complex field back into an actual pair of
    `SliceCorrection`s, together with the round-trip theorem
    `complexAt070 (unpackR081 g) (unpackI081 g) z = g z`.  This is the algebraic half of
    clause 1 of the written theorem P081, and it is the only part of P081 that is machine
    checked in this packet.  It is stated for an ARBITRARY `g`, so it applies verbatim to
    `g = P f` once a Lean projector exists; nothing here assumes `g` is an average.
  * `§2` an independent RESTATEMENT of the four lane-A `A081` action declarations, proved by
    `exact`, so that the parent's own copy of each statement is elaborated in this module and
    cannot silently drift from lane A's file, plus a control fixture.

No `sorry`, no custom axiom, no assumed integrability, smoothness, support or periodicity.
-/
import ActualTraceData070
import ProjectionAction081

set_option autoImplicit false

noncomputable section

namespace KWProjectionConsumer081

open KWA3StaticSlices KWA3SliceCore KWCSliceJets KWRegularityImports KWActual070
open KWStaticKWAlgebra
open scoped ContDiff

/-! ## 1. The actual unpacking and its round trip. -/

/-- The real part pair: field `0` reads slots `slotIdx070 (0,i,k)`, field `1` reads
`slotIdx070 (1,i,k)`.  `noncomputable` because `slotIdx070` is. -/
noncomputable def unpackR081 (g : Fin 24 → ℂ) : Fields × Fields :=
  (fun i k => (g (slotIdx070 (0, i, k))).re, fun i k => (g (slotIdx070 (1, i, k))).re)

/-- The imaginary part pair. -/
noncomputable def unpackI081 (g : Fin 24 → ℂ) : Fields × Fields :=
  (fun i k => (g (slotIdx070 (0, i, k))).im, fun i k => (g (slotIdx070 (1, i, k))).im)

/-- The real part slice correction of a 24-slot complex FIELD. -/
noncomputable def sliceR081 (G : SpatialPoint → Fin 24 → ℂ) : SliceCorrection :=
  (fun z => (unpackR081 (G z)).1, fun z => (unpackR081 (G z)).2)

/-- The imaginary part slice correction. -/
noncomputable def sliceI081 (G : SpatialPoint → Fin 24 → ℂ) : SliceCorrection :=
  (fun z => (unpackI081 (G z)).1, fun z => (unpackI081 (G z)).2)

theorem coeff_sliceR081 (G : SpatialPoint → Fin 24 → ℂ) (z : SpatialPoint) (j : Fin 24) :
    sliceCoefficient (sliceR081 G) z (slot070 j) = (G z j).re := by
  have hround : slotIdx070 (slot070 j) = j := slotIdx070_slot070 j
  rcases lt_or_ge j.val 12 with hj | hj
  · rw [coeff070_fst _ _ _ hj]
    have h0 : (slot070 j).1 = 0 :=
      Fin.ext (by simpa [slot070_field] using Nat.div_eq_of_lt hj)
    have hp : ((0 : Fin 2), (slot070 j).2.1, (slot070 j).2.2) = slot070 j := by rw [← h0]
    simp only [sliceR081, unpackR081]
    rw [hp, hround]
  · rw [coeff070_snd _ _ _ hj]
    have hd : j.val / 12 = 1 := by have := j.isLt; omega
    have h1 : (slot070 j).1 = 1 := Fin.ext (by rw [slot070_field]; exact hd)
    have hp : ((1 : Fin 2), (slot070 j).2.1, (slot070 j).2.2) = slot070 j := by rw [← h1]
    simp only [sliceR081, unpackR081]
    rw [hp, hround]

theorem coeff_sliceI081 (G : SpatialPoint → Fin 24 → ℂ) (z : SpatialPoint) (j : Fin 24) :
    sliceCoefficient (sliceI081 G) z (slot070 j) = (G z j).im := by
  have hround : slotIdx070 (slot070 j) = j := slotIdx070_slot070 j
  rcases lt_or_ge j.val 12 with hj | hj
  · rw [coeff070_fst _ _ _ hj]
    have h0 : (slot070 j).1 = 0 :=
      Fin.ext (by simpa [slot070_field] using Nat.div_eq_of_lt hj)
    have hp : ((0 : Fin 2), (slot070 j).2.1, (slot070 j).2.2) = slot070 j := by rw [← h0]
    simp only [sliceI081, unpackI081]
    rw [hp, hround]
  · rw [coeff070_snd _ _ _ hj]
    have hd : j.val / 12 = 1 := by have := j.isLt; omega
    have h1 : (slot070 j).1 = 1 := Fin.ext (by rw [slot070_field]; exact hd)
    have hp : ((1 : Fin 2), (slot070 j).2.1, (slot070 j).2.2) = slot070 j := by rw [← h1]
    simp only [sliceI081, unpackI081]
    rw [hp, hround]

/-- **The unpacking round trip.**  For an arbitrary 24-slot complex field `G`, the
complexified actual trace of its real/imaginary unpacking is `G` itself, on all 24 slots and
at every spatial point.  No property of `G` is used. -/
theorem complexAt_unpack081 (G : SpatialPoint → Fin 24 → ℂ) (z : SpatialPoint) :
    complexAt070 (sliceR081 G) (sliceI081 G) z = G z := by
  funext j
  rw [complexAt070, coeff_sliceR081, coeff_sliceI081]
  exact KWPole066.complex_split066 (G z j)

/-! ## 2. Independent restatement of the four lane-A `A081` action declarations.

Each statement below is written out again in this module, elaborated here, and closed by
`exact` against lane A's theorem.  If lane A's statement had drifted from the frozen `A081`
text (extra hypothesis, different binder, different constant) these would fail to elaborate or
fail to apply.  The parent therefore certifies the STATEMENTS, not merely the file. -/

theorem xi_add081_restated (a b : ℝ) (z : Fin 24 → ℂ) :
    KWPole066.Xi066 (a + b) z = KWPole066.Xi066 a (KWPole066.Xi066 b z) :=
  KWProjectionAction081.xi_add081 a b z

theorem xi_periodic081_restated (a : ℝ) (z : Fin 24 → ℂ) :
    KWPole066.Xi066 (a + 2 * Real.pi) z = KWPole066.Xi066 a z :=
  KWProjectionAction081.xi_periodic081 a z

theorem xi_zero081_restated (z : Fin 24 → ℂ) : KWPole066.Xi066 0 z = z :=
  KWProjectionAction081.xi_zero081 z

theorem xi_complex_linear081_restated (a : ℝ) (c : ℂ) (u v : Fin 24 → ℂ) :
    KWPole066.Xi066 a (c • u + v) = c • KWPole066.Xi066 a u + KWPole066.Xi066 a v :=
  KWProjectionAction081.xi_complex_linear081 a c u v

/-! ## 3. Parent controls.

`xi_inverse081` is the exact algebraic step the averaging argument uses at every point:
`Xi066 (-φ)` undoes `Xi066 φ`.  It is a consequence of A081 alone, and it is the reason the
integrand of the frozen average is CONSTANT on a field that already obeys the mode law. -/

theorem xi_inverse081 (φ : ℝ) (z : Fin 24 → ℂ) :
    KWPole066.Xi066 (-φ) (KWPole066.Xi066 φ z) = z := by
  rw [← xi_add081_restated]
  simp [xi_zero081_restated]

/-- The wrong-kernel composite is NOT the identity: `Xi066 φ (Xi066 φ z) = Xi066 (2φ) z`.
At `φ = π/2` on the slot-3 witness vector this is multiplication by `-1`, so the doubled
integrand of control 3 in `PROJECTION.md` genuinely rotates twice.  A mutation that replaced
`Xi066 (-φ)` by `Xi066 φ` in the frozen formula therefore cannot reduce to the identity. -/
theorem xi_double081 (φ : ℝ) (z : Fin 24 → ℂ) :
    KWPole066.Xi066 φ (KWPole066.Xi066 φ z) = KWPole066.Xi066 (φ + φ) z :=
  (xi_add081_restated φ φ z).symm

/-! ## 4. The rotation side of the averaging argument, compiled.

Lane C's written proof uses five elementary facts about the literal `rot070`.  They are
elementary, so they are proved here rather than assumed: this removes them from the list of
written-only steps in `PROJECTION.md` §4. -/

theorem rot070_add081 (a b : ℝ) (n : SpatialPoint) :
    rot070 (a + b) n = rot070 a (rot070 b n) := by
  funext i
  fin_cases i <;>
    simp [rot070, Real.cos_add, Real.sin_add] <;> ring

theorem rot070_zero081 (n : SpatialPoint) : rot070 0 n = n := by
  funext i
  fin_cases i <;> simp [rot070]

theorem rot070_inv081 (φ : ℝ) (n : SpatialPoint) : rot070 (-φ) (rot070 φ n) = n := by
  rw [← rot070_add081]
  simp [rot070_zero081]

theorem rot070_periodic081 (φ : ℝ) (n : SpatialPoint) :
    rot070 (φ + 2 * Real.pi) n = rot070 φ n := by
  funext i
  fin_cases i <;>
    simp [rot070, Real.cos_add, Real.sin_add]

/-- **Physical radius, not height.**  The literal rotation commutes with radial scaling, which
is what carries the all-point covariance to `ModeOneTrace070` at every radius `r`. -/
theorem rot070_smul081 (r φ : ℝ) (n : SpatialPoint) :
    (fun i => r * rot070 φ n i) = rot070 φ (fun i => r * n i) := by
  funext i
  fin_cases i <;> simp [rot070] <;> ring

/-- The rotation preserves the Euclidean norm, so it preserves the unit sphere. -/
theorem rot070_normSq081 (φ : ℝ) (n : SpatialPoint) :
    (∑ i, rot070 φ n i ^ 2) = ∑ i, n i ^ 2 := by
  simp [Fin.sum_univ_three, rot070]
  nlinarith [Real.sin_sq_add_cos_sq φ, sq_nonneg (n 0), sq_nonneg (n 1)]

end KWProjectionConsumer081
