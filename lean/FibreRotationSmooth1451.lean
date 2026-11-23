import Input2ChargeOnePotentialClifford269
import Mathlib.Analysis.Calculus.ContDiff.WithLp

set_option autoImplicit false

open KWSzaHtail258 Input2PolarTensorCore946 KWStaticKWAlgebra
open scoped ContDiff

namespace Input2TypeKTest441

theorem fibre_rotation_contDiff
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
    (z : CValue) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => Wcs p.1 p.2 z) := by
  have real_smooth (a : Fin 8 → Vec) (r : Fin 8) (k : Fin 3) :
      ContDiff ℝ ∞ (fun p : ℝ × ℝ => Grcs p.1 p.2 a r k) := by
    simp only [hGrcs, hDcs]
    fin_cases r <;> fin_cases k <;> dsimp [Matrix.vecCons] <;>
      repeat' first
      | exact contDiff_const
      | exact contDiff_fst
      | exact contDiff_snd
      | apply ContDiff.add
      | apply ContDiff.sub
      | apply ContDiff.neg
      | apply ContDiff.mul
      | apply ContDiff.pow
  apply (contDiff_piLp 2).mpr
  intro rk
  simp only [hWcs, KWPairPrincipal314.complexify]
  exact (Complex.ofRealCLM.contDiff.comp (real_smooth _ rk.1 rk.2)).add
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (real_smooth _ rk.1 rk.2)))


end Input2TypeKTest441
