import PrincipalAdapter339

set_option autoImplicit false
noncomputable section
namespace KWPrincipalEnergy339
open KWA3StaticSlices KWA3SliceCore MeasureTheory Matrix
open scoped ContDiff

/-- Input order a_t,a_x,a_w,a_y,b_t,b_x,b_w,b_y, at one Lie coordinate. -/
noncomputable def slotsAt (p : KWStaticKWAlgebra.Fields × KWStaticKWAlgebra.Fields)
    (k : Fin 3) : Fin 8 → ℝ :=
  ![p.1 0 k, p.1 1 k, p.1 2 k, p.1 3 k,
    p.2 0 k, p.2 1 k, p.2 2 k, p.2 3 k]

theorem slotsAt_zero (k : Fin 3) :
    slotsAt (0 : KWStaticKWAlgebra.Fields × KWStaticKWAlgebra.Fields) k = 0 := by
  funext c
  fin_cases c <;> simp [slotsAt]

theorem slotsAt_smooth (k : Fin 3) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun p => slotsAt p k) := by
  apply contDiff_pi.mpr
  intro c
  fin_cases c <;> simp only [slotsAt, Matrix.cons_val_zero, Matrix.cons_val_succ]
  all_goals first
    | exact (contDiff_apply_apply ℝ ℝ 0 k).comp contDiff_fst
    | exact (contDiff_apply_apply ℝ ℝ 1 k).comp contDiff_fst
    | exact (contDiff_apply_apply ℝ ℝ 2 k).comp contDiff_fst
    | exact (contDiff_apply_apply ℝ ℝ 3 k).comp contDiff_fst
    | exact (contDiff_apply_apply ℝ ℝ 0 k).comp contDiff_snd
    | exact (contDiff_apply_apply ℝ ℝ 1 k).comp contDiff_snd
    | exact (contDiff_apply_apply ℝ ℝ 2 k).comp contDiff_snd
    | exact (contDiff_apply_apply ℝ ℝ 3 k).comp contDiff_snd

noncomputable def actualCoefficients (v : SliceCorrection) (k : Fin 3)
    (y : EuclideanSpace ℝ (Fin 3)) : Fin 8 → ℝ :=
  slotsAt (sliceValue v (coord y)) k

theorem actualCoefficients_smooth (v : SliceCorrection) (hv : SliceCore v) (k : Fin 3) :
    ContDiff ℝ 2 (actualCoefficients v k) := by
  exact (((slotsAt_smooth k).comp hv.1).comp coord.contDiff).of_le
    (show (2 : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)

theorem actualCoefficients_compact (v : SliceCorrection) (hv : SliceCore v) (k : Fin 3) :
    HasCompactSupport (actualCoefficients v k) := by
  have hs : HasCompactSupport (fun z => slotsAt (sliceValue v z) k) :=
    hv.2.1.comp_left (g := fun p => slotsAt p k) (slotsAt_zero k)
  exact hs.comp_isClosedEmbedding coord.toHomeomorph.isClosedEmbedding

/-- Accepted E2, applied to the literal eight coefficients for every Lie component. -/
theorem actual_euclidean_energy (v : SliceCorrection) (hv : SliceCore v) (k : Fin 3) :
    (∫ y, KWL0EstRep.Dop (fun j => KWPrincipalSymbol.symbol j.succ)
      (actualCoefficients v k) y ⬝ᵥ
        KWL0EstRep.Dop (fun j => KWPrincipalSymbol.symbol j.succ)
          (actualCoefficients v k) y) =
      ∑ j, ∫ y, KWL0EstRep.pd (actualCoefficients v k) j y ⬝ᵥ
        KWL0EstRep.pd (actualCoefficients v k) j y := by
  exact KWL0RegT1.clifford_energy _ spatial_clifford _
    (actualCoefficients_smooth v hv k) (actualCoefficients_compact v hv k)

end KWPrincipalEnergy339
