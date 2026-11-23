import Input2LiteralDatumFields515
import FibreRotationSmooth1451

set_option autoImplicit false

open KWSzaHtail258 Input2PolarTensorCore946 KWStaticKWAlgebra Input2ChargeOnePotentialClifford269 MeasureTheory
open scoped ContDiff

namespace Input2WcsSmooth550

theorem literal_fibre_smooth
    (Dcs : ℝ → ℝ → Vec → Vec)
    (hDcs : ∀ (c s : ℝ) (v : Vec), Dcs c s v = ![v 0, (c ^ 2 - s ^ 2) * v 1 - (2 * s * c) * v 2,
      (2 * s * c) * v 1 + (c ^ 2 - s ^ 2) * v 2])
    (Grcs : ℝ → ℝ → (Fin 8 → Vec) → (Fin 8 → Vec))
    (hGrcs : ∀ (c s : ℝ) (w : Fin 8 → Vec), Grcs c s w = ![Dcs c s (w 0),
      Dcs c s (c • w 1 - s • w 2), Dcs c s (s • w 1 + c • w 2), Dcs c s (w 3), Dcs c s (w 4),
      Dcs c s (c • w 5 - s • w 6), Dcs c s (s • w 5 + c • w 6), Dcs c s (w 7)])
    (Wcs : ℝ → ℝ → CValue → CValue)
    (hWcs : ∀ (c s : ℝ) (z : CValue), Wcs c s z = KWPairPrincipal314.complexify
      (Grcs c s (KWPairPrincipal314.reSlots z)) (Grcs c s (KWPairPrincipal314.imSlots z)))
    (W : ℝ → CValue →L[ℂ] CValue)
    (hW : ∀ (s : ℝ) (z : CValue), W s z = Wcs (Real.cos s) (Real.sin s) z) :
    ContDiff ℝ ∞ (fun p : ℝ × CValue => W p.1 p.2) := by
  -- Step 1: the real-linear operator family V s := (W s).restrictScalars ℝ is smooth,
  -- by finite-dimensionality of CValue over ℝ and the accepted fixed-z supplier (1451).
  have hV : ContDiff ℝ ∞ (fun s : ℝ => (W s).restrictScalars ℝ) := by
    refine contDiff_clm_apply_iff.mpr fun y => ?_
    have h1 := (Input2TypeKTest441.fibre_rotation_contDiff Dcs hDcs Grcs hGrcs Wcs hWcs y).comp
      (Real.contDiff_cos.prodMk Real.contDiff_sin)
    have e : (fun x : ℝ => ((W x).restrictScalars ℝ) y) =
        (fun p : ℝ × ℝ => Wcs p.1 p.2 y) ∘ (fun x : ℝ => (Real.cos x, Real.sin x)) :=
      funext fun x => hW x y
    rw [e]
    exact h1
  -- Step 2: evaluation is a bounded bilinear map, so (s, z) ↦ V s z is smooth.
  have e2 : (fun p : ℝ × CValue => W p.1 p.2) =
      fun p : ℝ × CValue => ((W p.1).restrictScalars ℝ) p.2 := funext fun _ => rfl
  rw [e2]
  exact (hV.comp contDiff_fst).clm_apply contDiff_snd

/-- Non-vacuity: the literal telescope (by `rfl`) with the `W` of the accepted
`Input2LiteralDatumFields515.literal_datum_fields` satisfies every hypothesis; that `W`
is the identity at `s = 0` (a nonzero value) and is jointly smooth. -/
theorem literal_fibre_smooth_nonvacuous :
    ∃ (Dcs : ℝ → ℝ → Vec → Vec) (Grcs : ℝ → ℝ → (Fin 8 → Vec) → (Fin 8 → Vec))
      (Wcs : ℝ → ℝ → CValue → CValue) (W : ℝ → CValue →L[ℂ] CValue),
      (∀ (c s : ℝ) (v : Vec), Dcs c s v = ![v 0, (c ^ 2 - s ^ 2) * v 1 - (2 * s * c) * v 2,
        (2 * s * c) * v 1 + (c ^ 2 - s ^ 2) * v 2]) ∧
      (∀ (c s : ℝ) (w : Fin 8 → Vec), Grcs c s w = ![Dcs c s (w 0),
        Dcs c s (c • w 1 - s • w 2), Dcs c s (s • w 1 + c • w 2), Dcs c s (w 3), Dcs c s (w 4),
        Dcs c s (c • w 5 - s • w 6), Dcs c s (s • w 5 + c • w 6), Dcs c s (w 7)]) ∧
      (∀ (c s : ℝ) (z : CValue), Wcs c s z = KWPairPrincipal314.complexify
        (Grcs c s (KWPairPrincipal314.reSlots z)) (Grcs c s (KWPairPrincipal314.imSlots z))) ∧
      (∀ (s : ℝ) (z : CValue), W s z = Wcs (Real.cos s) (Real.sin s) z) ∧
      W 0 = ContinuousLinearMap.id ℂ CValue ∧
      ContDiff ℝ ∞ (fun p : ℝ × CValue => W p.1 p.2) := by
  let Dcs : ℝ → ℝ → Vec → Vec := fun c s v => ![v 0, (c ^ 2 - s ^ 2) * v 1 - (2 * s * c) * v 2,
    (2 * s * c) * v 1 + (c ^ 2 - s ^ 2) * v 2]
  have hDcs : ∀ (c s : ℝ) (v : Vec), Dcs c s v = ![v 0, (c ^ 2 - s ^ 2) * v 1 - (2 * s * c) * v 2,
      (2 * s * c) * v 1 + (c ^ 2 - s ^ 2) * v 2] := fun _ _ _ => rfl
  let Grcs : ℝ → ℝ → (Fin 8 → Vec) → (Fin 8 → Vec) := fun c s w => ![Dcs c s (w 0),
    Dcs c s (c • w 1 - s • w 2), Dcs c s (s • w 1 + c • w 2), Dcs c s (w 3), Dcs c s (w 4),
    Dcs c s (c • w 5 - s • w 6), Dcs c s (s • w 5 + c • w 6), Dcs c s (w 7)]
  have hGrcs : ∀ (c s : ℝ) (w : Fin 8 → Vec), Grcs c s w = ![Dcs c s (w 0),
      Dcs c s (c • w 1 - s • w 2), Dcs c s (s • w 1 + c • w 2), Dcs c s (w 3), Dcs c s (w 4),
      Dcs c s (c • w 5 - s • w 6), Dcs c s (s • w 5 + c • w 6), Dcs c s (w 7)] :=
    fun _ _ _ => rfl
  let Wcs : ℝ → ℝ → CValue → CValue := fun c s z => KWPairPrincipal314.complexify
    (Grcs c s (KWPairPrincipal314.reSlots z)) (Grcs c s (KWPairPrincipal314.imSlots z))
  have hWcs : ∀ (c s : ℝ) (z : CValue), Wcs c s z = KWPairPrincipal314.complexify
      (Grcs c s (KWPairPrincipal314.reSlots z)) (Grcs c s (KWPairPrincipal314.imSlots z)) :=
    fun _ _ _ => rfl
  obtain ⟨_rhoc, W, _hc, _hm, _hzero, _hadd, _hperiod, _hcoord, hW, _hn, hWzero,
    _hWadd, _hWperiod, _hWcont⟩ :=
    Input2LiteralDatumFields515.literal_datum_fields Dcs hDcs Grcs hGrcs Wcs hWcs
  exact ⟨Dcs, Grcs, Wcs, W, hDcs, hGrcs, hWcs, hW, hWzero,
    literal_fibre_smooth Dcs hDcs Grcs hGrcs Wcs hWcs W hW⟩

end Input2WcsSmooth550
