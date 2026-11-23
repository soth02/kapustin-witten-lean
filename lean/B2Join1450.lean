import Input2ChargeOnePotentialClifford269
import Mathlib.Tactic.Module

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

open KWSzaHtail258 Input2PolarTensorCore946 KWStaticKWAlgebra KWA3TransverseSymmetry
  Input2ChargeOnePotentialClifford269
open scoped BigOperators

namespace Input2B2Join439

theorem pack_mix (t u : ℝ) (a b a' b' : Fin 8 → Vec) :
    KWPairPrincipal314.complexify (t • a + u • b) (t • a' + u • b') =
      (t : ℂ) • KWPairPrincipal314.complexify a a' +
      (u : ℂ) • KWPairPrincipal314.complexify b b' := by
  apply PiLp.ext
  intro rk
  simp only [KWPairPrincipal314.complexify, Pi.add_apply, Pi.smul_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul]
  ring

theorem wc_mix (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1)
    (D : Vec → Vec)
    (hD : ∀ v : Vec, D v = ![v 0, (c ^ 2 - s ^ 2) * v 1 - (2 * s * c) * v 2,
      (2 * s * c) * v 1 + (c ^ 2 - s ^ 2) * v 2])
    (Gr : (Fin 8 → Vec) → (Fin 8 → Vec))
    (hGr : ∀ w : Fin 8 → Vec, Gr w = ![D (w 0), D (c • w 1 - s • w 2), D (s • w 1 + c • w 2),
      D (w 3), D (w 4), D (c • w 5 - s • w 6), D (s • w 5 + c • w 6), D (w 7)])
    (Wc : CValue → CValue)
    (hWc : ∀ z : CValue, Wc z = KWPairPrincipal314.complexify
      (Gr (KWPairPrincipal314.reSlots z)) (Gr (KWPairPrincipal314.imSlots z)))
    (t u : ℝ) (x y : CValue) :
    Wc ((t : ℂ) • x + (u : ℂ) • y) = (t : ℂ) • Wc x + (u : ℂ) • Wc y := by
  have grmix (a b : Fin 8 → Vec) : Gr (t • a + u • b) = t • Gr a + u • Gr b := by
    rw [hGr, hGr a, hGr b]
    funext r k
    fin_cases r <;> fin_cases k <;>
      simp [hD, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] <;> ring
  have hr : KWPairPrincipal314.reSlots ((t : ℂ) • x + (u : ℂ) • y) =
      t • KWPairPrincipal314.reSlots x + u • KWPairPrincipal314.reSlots y := by
    funext r k
    simp [KWPairPrincipal314.reSlots, Complex.mul_re]
  have hi : KWPairPrincipal314.imSlots ((t : ℂ) • x + (u : ℂ) • y) =
      t • KWPairPrincipal314.imSlots x + u • KWPairPrincipal314.imSlots y := by
    funext r k
    simp [KWPairPrincipal314.imSlots, Complex.mul_im]
  rw [hWc, hr, hi, grmix, grmix, pack_mix, hWc x, hWc y]

theorem wc_neg_sub (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1)
    (D : Vec → Vec)
    (hD : ∀ v : Vec, D v = ![v 0, (c ^ 2 - s ^ 2) * v 1 - (2 * s * c) * v 2,
      (2 * s * c) * v 1 + (c ^ 2 - s ^ 2) * v 2])
    (Gr : (Fin 8 → Vec) → (Fin 8 → Vec))
    (hGr : ∀ w : Fin 8 → Vec, Gr w = ![D (w 0), D (c • w 1 - s • w 2), D (s • w 1 + c • w 2),
      D (w 3), D (w 4), D (c • w 5 - s • w 6), D (s • w 5 + c • w 6), D (w 7)])
    (Wc : CValue → CValue)
    (hWc : ∀ z : CValue, Wc z = KWPairPrincipal314.complexify
      (Gr (KWPairPrincipal314.reSlots z)) (Gr (KWPairPrincipal314.imSlots z)))
    (x y : CValue) : Wc (-x - y) = -Wc x - Wc y := by
  simpa only [Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul,
    sub_eq_add_neg] using wc_mix c s hcs D hD Gr hGr Wc hWc (-1) (-1) x y

theorem wc_gamma_covariance (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1)
    (D : Vec → Vec)
    (hD : ∀ v : Vec, D v = ![v 0, (c ^ 2 - s ^ 2) * v 1 - (2 * s * c) * v 2,
      (2 * s * c) * v 1 + (c ^ 2 - s ^ 2) * v 2])
    (Gr : (Fin 8 → Vec) → (Fin 8 → Vec))
    (hGr : ∀ w : Fin 8 → Vec, Gr w = ![D (w 0), D (c • w 1 - s • w 2), D (s • w 1 + c • w 2),
      D (w 3), D (w 4), D (c • w 5 - s • w 6), D (s • w 5 + c • w 6), D (w 7)])
    (Wc : CValue → CValue)
    (hWc : ∀ z : CValue, Wc z = KWPairPrincipal314.complexify
      (Gr (KWPairPrincipal314.reSlots z)) (Gr (KWPairPrincipal314.imSlots z)))
    (hprin : ∀ z : CValue,
      Wc (KWPairPrincipal314.principal 0 z) =
          (c : ℂ) • KWPairPrincipal314.principal 0 (Wc z) +
            (s : ℂ) • KWPairPrincipal314.principal 1 (Wc z) ∧
      Wc (KWPairPrincipal314.principal 1 z) =
          -(s : ℂ) • KWPairPrincipal314.principal 0 (Wc z) +
            (c : ℂ) • KWPairPrincipal314.principal 1 (Wc z) ∧
      Wc (KWPairPrincipal314.principal 2 z) = KWPairPrincipal314.principal 2 (Wc z))
    (a b e : ℝ) (y : CValue) :
    Wc (∑ j : Fin 3, (((![a, b, e] : Fin 3 → ℝ) j : ℝ) : ℂ) • KWPairPrincipal314.principal j y) =
      ∑ j : Fin 3, (((![c * a - s * b, s * a + c * b, e] : Fin 3 → ℝ) j : ℝ) : ℂ) •
        KWPairPrincipal314.principal j (Wc y) := by
  have hadd (x z : CValue) : Wc (x + z) = Wc x + Wc z := by
    simpa using wc_mix c s hcs D hD Gr hGr Wc hWc 1 1 x z
  have hsmul (t : ℝ) (x : CValue) : Wc ((t : ℂ) • x) = (t : ℂ) • Wc x := by
    simpa using wc_mix c s hcs D hD Gr hGr Wc hWc t 0 x x
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [hadd, hadd, hsmul, hsmul, hsmul,
    (hprin y).1, (hprin y).2.1, (hprin y).2.2]
  push_cast
  module


theorem model_zeroth_order_rotation_covariance (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1)
    (D : Vec → Vec)
    (hD : ∀ v : Vec, D v = ![v 0, (c ^ 2 - s ^ 2) * v 1 - (2 * s * c) * v 2,
      (2 * s * c) * v 1 + (c ^ 2 - s ^ 2) * v 2])
    (Gr : (Fin 8 → Vec) → (Fin 8 → Vec))
    (hGr : ∀ w : Fin 8 → Vec, Gr w = ![D (w 0), D (c • w 1 - s • w 2), D (s • w 1 + c • w 2),
      D (w 3), D (w 4), D (c • w 5 - s • w 6), D (s • w 5 + c • w 6), D (w 7)])
    (Wc : CValue → CValue)
    (hWc : ∀ z : CValue, Wc z = KWPairPrincipal314.complexify
      (Gr (KWPairPrincipal314.reSlots z)) (Gr (KWPairPrincipal314.imSlots z)))
    (hprin : ∀ z : CValue,
      Wc (KWPairPrincipal314.principal 0 z) =
          (c : ℂ) • KWPairPrincipal314.principal 0 (Wc z) +
            (s : ℂ) • KWPairPrincipal314.principal 1 (Wc z) ∧
      Wc (KWPairPrincipal314.principal 1 z) =
          -(s : ℂ) • KWPairPrincipal314.principal 0 (Wc z) +
            (c : ℂ) • KWPairPrincipal314.principal 1 (Wc z) ∧
      Wc (KWPairPrincipal314.principal 2 z) = KWPairPrincipal314.principal 2 (Wc z))
    (hpot : ∀ (a b e g2 h p q : ℝ) (z : CValue),
      complexPot ![c * a - s * b, s * a + c * b, e] g2 h (c * p - s * q) (s * p + c * q) (Wc z) =
        Wc (complexPot ![a, b, e] g2 h p q z))
    (a b e g2 h : ℝ) (z : CValue) :
    -(∑ j : Fin 3, (((![c * a - s * b, s * a + c * b, e] : Fin 3 → ℝ) j : ℝ) : ℂ) •
        KWPairPrincipal314.principal j
          (complexPot ![c * a - s * b, s * a + c * b, e] g2 h
            (c * a - s * b) (s * a + c * b) (Wc z))) - Wc z =
      Wc (-(∑ j : Fin 3, (((![a, b, e] : Fin 3 → ℝ) j : ℝ) : ℂ) •
        KWPairPrincipal314.principal j (complexPot ![a, b, e] g2 h a b z)) - z) := by
  rw [hpot a b e g2 h a b z, wc_neg_sub c s hcs D hD Gr hGr Wc hWc]
  rw [wc_gamma_covariance c s hcs D hD Gr hGr Wc hWc hprin a b e
    (complexPot ![a, b, e] g2 h a b z)]


end Input2B2Join439
