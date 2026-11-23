import Input2ChargeOnePotentialClifford269
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv

set_option autoImplicit false

open KWSzaHtail258 Input2PolarTensorCore946 KWStaticKWAlgebra

namespace Input2FibreJet447

theorem fibre_rotation_identity_jet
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
    (D' : Vec → Vec) (hD' : ∀ v : Vec, D' v = ![0, -2 * v 2, 2 * v 1])
    (Ag : (Fin 8 → Vec) → (Fin 8 → Vec))
    (hAg : ∀ w : Fin 8 → Vec, Ag w = ![D' (w 0), D' (w 1) - w 2, D' (w 2) + w 1,
      D' (w 3), D' (w 4), D' (w 5) - w 6, D' (w 6) + w 5, D' (w 7)])
    (gc : CValue → CValue)
    (hgc : ∀ z : CValue, gc z = KWPairPrincipal314.complexify
      (Ag (KWPairPrincipal314.reSlots z)) (Ag (KWPairPrincipal314.imSlots z)))
    (z : CValue) :
    Wcs 1 0 z = z ∧ HasDerivAt (fun s : ℝ => Wcs 1 s z) (gc z) 0 := by
  have hD10 (v : Vec) : Dcs 1 0 v = v := by
    rw [hDcs]
    funext k
    fin_cases k <;> simp
  have hG10 (w : Fin 8 → Vec) : Grcs 1 0 w = w := by
    rw [hGrcs]
    funext r
    fin_cases r <;> simp [hD10]
  have real_derivative (a : Fin 8 → Vec) (r : Fin 8) (k : Fin 3) :
      HasDerivAt (fun s : ℝ => Grcs 1 s a r k) (Ag a r k) 0 := by
    simp only [hGrcs, hDcs, hAg, hD']
    fin_cases r <;> fin_cases k <;> dsimp
    · convert (hasDerivAt_const (0 : ℝ) (a 0 0)) using 1 <;> simp <;> ring
    · convert ((((((hasDerivAt_const (0 : ℝ) (1))).pow 2).sub ((hasDerivAt_id (0 : ℝ)).pow 2)).mul (hasDerivAt_const (0 : ℝ) (a 0 1))).sub ((((hasDerivAt_const (0 : ℝ) (2)).mul (hasDerivAt_id (0 : ℝ))).mul (hasDerivAt_const (0 : ℝ) (1))).mul (hasDerivAt_const (0 : ℝ) (a 0 2)))) using 1 <;> simp <;> ring
    · convert (((((hasDerivAt_const (0 : ℝ) (2)).mul (hasDerivAt_id (0 : ℝ))).mul (hasDerivAt_const (0 : ℝ) (1))).mul (hasDerivAt_const (0 : ℝ) (a 0 1))).add (((((hasDerivAt_const (0 : ℝ) (1))).pow 2).sub ((hasDerivAt_id (0 : ℝ)).pow 2)).mul (hasDerivAt_const (0 : ℝ) (a 0 2)))) using 1 <;> simp <;> ring
    · convert (((hasDerivAt_const (0 : ℝ) (1)).mul (hasDerivAt_const (0 : ℝ) (a 1 0))).sub ((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_const (0 : ℝ) (a 2 0)))) using 1 <;> simp <;> ring
    · convert ((((((hasDerivAt_const (0 : ℝ) (1))).pow 2).sub ((hasDerivAt_id (0 : ℝ)).pow 2)).mul (((hasDerivAt_const (0 : ℝ) (1)).mul (hasDerivAt_const (0 : ℝ) (a 1 1))).sub ((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_const (0 : ℝ) (a 2 1))))).sub ((((hasDerivAt_const (0 : ℝ) (2)).mul (hasDerivAt_id (0 : ℝ))).mul (hasDerivAt_const (0 : ℝ) (1))).mul (((hasDerivAt_const (0 : ℝ) (1)).mul (hasDerivAt_const (0 : ℝ) (a 1 2))).sub ((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_const (0 : ℝ) (a 2 2)))))) using 1 <;> simp <;> ring
    · convert (((((hasDerivAt_const (0 : ℝ) (2)).mul (hasDerivAt_id (0 : ℝ))).mul (hasDerivAt_const (0 : ℝ) (1))).mul (((hasDerivAt_const (0 : ℝ) (1)).mul (hasDerivAt_const (0 : ℝ) (a 1 1))).sub ((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_const (0 : ℝ) (a 2 1))))).add (((((hasDerivAt_const (0 : ℝ) (1))).pow 2).sub ((hasDerivAt_id (0 : ℝ)).pow 2)).mul (((hasDerivAt_const (0 : ℝ) (1)).mul (hasDerivAt_const (0 : ℝ) (a 1 2))).sub ((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_const (0 : ℝ) (a 2 2)))))) using 1 <;> simp <;> ring
    · convert (((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_const (0 : ℝ) (a 1 0))).add ((hasDerivAt_const (0 : ℝ) (1)).mul (hasDerivAt_const (0 : ℝ) (a 2 0)))) using 1 <;> simp <;> ring
    · convert ((((((hasDerivAt_const (0 : ℝ) (1))).pow 2).sub ((hasDerivAt_id (0 : ℝ)).pow 2)).mul (((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_const (0 : ℝ) (a 1 1))).add ((hasDerivAt_const (0 : ℝ) (1)).mul (hasDerivAt_const (0 : ℝ) (a 2 1))))).sub ((((hasDerivAt_const (0 : ℝ) (2)).mul (hasDerivAt_id (0 : ℝ))).mul (hasDerivAt_const (0 : ℝ) (1))).mul (((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_const (0 : ℝ) (a 1 2))).add ((hasDerivAt_const (0 : ℝ) (1)).mul (hasDerivAt_const (0 : ℝ) (a 2 2)))))) using 1 <;> simp <;> ring
    · convert (((((hasDerivAt_const (0 : ℝ) (2)).mul (hasDerivAt_id (0 : ℝ))).mul (hasDerivAt_const (0 : ℝ) (1))).mul (((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_const (0 : ℝ) (a 1 1))).add ((hasDerivAt_const (0 : ℝ) (1)).mul (hasDerivAt_const (0 : ℝ) (a 2 1))))).add (((((hasDerivAt_const (0 : ℝ) (1))).pow 2).sub ((hasDerivAt_id (0 : ℝ)).pow 2)).mul (((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_const (0 : ℝ) (a 1 2))).add ((hasDerivAt_const (0 : ℝ) (1)).mul (hasDerivAt_const (0 : ℝ) (a 2 2)))))) using 1 <;> simp <;> ring
    · convert (hasDerivAt_const (0 : ℝ) (a 3 0)) using 1 <;> simp <;> ring
    · convert ((((((hasDerivAt_const (0 : ℝ) (1))).pow 2).sub ((hasDerivAt_id (0 : ℝ)).pow 2)).mul (hasDerivAt_const (0 : ℝ) (a 3 1))).sub ((((hasDerivAt_const (0 : ℝ) (2)).mul (hasDerivAt_id (0 : ℝ))).mul (hasDerivAt_const (0 : ℝ) (1))).mul (hasDerivAt_const (0 : ℝ) (a 3 2)))) using 1 <;> simp <;> ring
    · convert (((((hasDerivAt_const (0 : ℝ) (2)).mul (hasDerivAt_id (0 : ℝ))).mul (hasDerivAt_const (0 : ℝ) (1))).mul (hasDerivAt_const (0 : ℝ) (a 3 1))).add (((((hasDerivAt_const (0 : ℝ) (1))).pow 2).sub ((hasDerivAt_id (0 : ℝ)).pow 2)).mul (hasDerivAt_const (0 : ℝ) (a 3 2)))) using 1 <;> simp <;> ring
    · convert (hasDerivAt_const (0 : ℝ) (a 4 0)) using 1 <;> simp <;> ring
    · convert ((((((hasDerivAt_const (0 : ℝ) (1))).pow 2).sub ((hasDerivAt_id (0 : ℝ)).pow 2)).mul (hasDerivAt_const (0 : ℝ) (a 4 1))).sub ((((hasDerivAt_const (0 : ℝ) (2)).mul (hasDerivAt_id (0 : ℝ))).mul (hasDerivAt_const (0 : ℝ) (1))).mul (hasDerivAt_const (0 : ℝ) (a 4 2)))) using 1 <;> simp <;> ring
    · convert (((((hasDerivAt_const (0 : ℝ) (2)).mul (hasDerivAt_id (0 : ℝ))).mul (hasDerivAt_const (0 : ℝ) (1))).mul (hasDerivAt_const (0 : ℝ) (a 4 1))).add (((((hasDerivAt_const (0 : ℝ) (1))).pow 2).sub ((hasDerivAt_id (0 : ℝ)).pow 2)).mul (hasDerivAt_const (0 : ℝ) (a 4 2)))) using 1 <;> simp <;> ring
    · convert (((hasDerivAt_const (0 : ℝ) (1)).mul (hasDerivAt_const (0 : ℝ) (a 5 0))).sub ((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_const (0 : ℝ) (a 6 0)))) using 1 <;> simp <;> ring
    · convert ((((((hasDerivAt_const (0 : ℝ) (1))).pow 2).sub ((hasDerivAt_id (0 : ℝ)).pow 2)).mul (((hasDerivAt_const (0 : ℝ) (1)).mul (hasDerivAt_const (0 : ℝ) (a 5 1))).sub ((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_const (0 : ℝ) (a 6 1))))).sub ((((hasDerivAt_const (0 : ℝ) (2)).mul (hasDerivAt_id (0 : ℝ))).mul (hasDerivAt_const (0 : ℝ) (1))).mul (((hasDerivAt_const (0 : ℝ) (1)).mul (hasDerivAt_const (0 : ℝ) (a 5 2))).sub ((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_const (0 : ℝ) (a 6 2)))))) using 1 <;> simp <;> ring
    · convert (((((hasDerivAt_const (0 : ℝ) (2)).mul (hasDerivAt_id (0 : ℝ))).mul (hasDerivAt_const (0 : ℝ) (1))).mul (((hasDerivAt_const (0 : ℝ) (1)).mul (hasDerivAt_const (0 : ℝ) (a 5 1))).sub ((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_const (0 : ℝ) (a 6 1))))).add (((((hasDerivAt_const (0 : ℝ) (1))).pow 2).sub ((hasDerivAt_id (0 : ℝ)).pow 2)).mul (((hasDerivAt_const (0 : ℝ) (1)).mul (hasDerivAt_const (0 : ℝ) (a 5 2))).sub ((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_const (0 : ℝ) (a 6 2)))))) using 1 <;> simp <;> ring
    · convert (((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_const (0 : ℝ) (a 5 0))).add ((hasDerivAt_const (0 : ℝ) (1)).mul (hasDerivAt_const (0 : ℝ) (a 6 0)))) using 1 <;> simp <;> ring
    · convert ((((((hasDerivAt_const (0 : ℝ) (1))).pow 2).sub ((hasDerivAt_id (0 : ℝ)).pow 2)).mul (((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_const (0 : ℝ) (a 5 1))).add ((hasDerivAt_const (0 : ℝ) (1)).mul (hasDerivAt_const (0 : ℝ) (a 6 1))))).sub ((((hasDerivAt_const (0 : ℝ) (2)).mul (hasDerivAt_id (0 : ℝ))).mul (hasDerivAt_const (0 : ℝ) (1))).mul (((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_const (0 : ℝ) (a 5 2))).add ((hasDerivAt_const (0 : ℝ) (1)).mul (hasDerivAt_const (0 : ℝ) (a 6 2)))))) using 1 <;> simp <;> ring
    · convert (((((hasDerivAt_const (0 : ℝ) (2)).mul (hasDerivAt_id (0 : ℝ))).mul (hasDerivAt_const (0 : ℝ) (1))).mul (((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_const (0 : ℝ) (a 5 1))).add ((hasDerivAt_const (0 : ℝ) (1)).mul (hasDerivAt_const (0 : ℝ) (a 6 1))))).add (((((hasDerivAt_const (0 : ℝ) (1))).pow 2).sub ((hasDerivAt_id (0 : ℝ)).pow 2)).mul (((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_const (0 : ℝ) (a 5 2))).add ((hasDerivAt_const (0 : ℝ) (1)).mul (hasDerivAt_const (0 : ℝ) (a 6 2)))))) using 1 <;> simp <;> ring
    · convert (hasDerivAt_const (0 : ℝ) (a 7 0)) using 1 <;> simp <;> ring
    · convert ((((((hasDerivAt_const (0 : ℝ) (1))).pow 2).sub ((hasDerivAt_id (0 : ℝ)).pow 2)).mul (hasDerivAt_const (0 : ℝ) (a 7 1))).sub ((((hasDerivAt_const (0 : ℝ) (2)).mul (hasDerivAt_id (0 : ℝ))).mul (hasDerivAt_const (0 : ℝ) (1))).mul (hasDerivAt_const (0 : ℝ) (a 7 2)))) using 1 <;> simp <;> ring
    · convert (((((hasDerivAt_const (0 : ℝ) (2)).mul (hasDerivAt_id (0 : ℝ))).mul (hasDerivAt_const (0 : ℝ) (1))).mul (hasDerivAt_const (0 : ℝ) (a 7 1))).add (((((hasDerivAt_const (0 : ℝ) (1))).pow 2).sub ((hasDerivAt_id (0 : ℝ)).pow 2)).mul (hasDerivAt_const (0 : ℝ) (a 7 2)))) using 1 <;> simp <;> ring
  constructor
  · rw [hWcs, hG10, hG10]
    apply PiLp.ext
    intro rk
    change (z rk).re + Complex.I * (z rk).im = z rk
    simpa only [mul_comm] using Complex.re_add_im (z rk)
  · rw [hgc]
    let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 8 × Fin 3 => ℂ)
    have h : HasDerivAt (fun s : ℝ => e (Wcs 1 s z))
        (e (KWPairPrincipal314.complexify (Ag (KWPairPrincipal314.reSlots z))
          (Ag (KWPairPrincipal314.imSlots z)))) 0 := by
      apply hasDerivAt_pi.mpr
      intro rk
      simp only [hWcs]
      change HasDerivAt (fun s : ℝ => ((Grcs 1 s (KWPairPrincipal314.reSlots z) rk.1 rk.2 : ℝ) : ℂ) +
        Complex.I * ((Grcs 1 s (KWPairPrincipal314.imSlots z) rk.1 rk.2 : ℝ) : ℂ)) _ 0
      exact ((real_derivative _ rk.1 rk.2).ofReal_comp).add
        (((real_derivative _ rk.1 rk.2).ofReal_comp).const_mul Complex.I)
    simpa only [Function.comp_def, e.symm_apply_apply] using
      e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h

end Input2FibreJet447
