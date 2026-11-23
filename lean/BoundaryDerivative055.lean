/-
Packet 055 -- the boundary-derivative implication, structural core.

`L-DENSITY-DERIV` needs:  for a SYMMETRIC height-dependent boundary matrix
`T t` with entrywise derivative `T' t`, and a curve `w` with derivative `wd`,

    d/dt ( w(t)ᵀ T(t) w(t) )  =  w(t)ᵀ T'(t) w(t) + 2 wd(t)ᵀ T(t) w(t).

The factor two on the cross term and the transposition step both USE the
symmetry of `T`; the mutation receipt `build/parent/kernelcheck055.json`
records that deleting the factor two leaves 720 nonzero residual entries and
that zeroing `Td1` leaves 360, so neither is cosmetic.

This module is Mathlib-only: it proves the implication for an arbitrary
symmetric entry family, so that the literal `T1055 / Td1055` of
`ModeOneData055.lean` can be substituted once the action-to-entry bridge for
those literals is available.  Nothing here assumes the density identity.
-/
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Algebra.BigOperators.Fin

set_option autoImplicit false

namespace KWDensity055

open Finset

/-- Entry-form quadratic pairing `xᵀ T y`. -/
noncomputable def quadE055 (T : Fin 48 → Fin 48 → ℝ) (x y : Fin 48 → ℝ) : ℝ :=
  ∑ a : Fin 48, ∑ b : Fin 48, x a * (T a b * y b)

/-- The actual product rule for the boundary quadratic form, with the genuine
coefficient derivative `T'` and the genuine curve derivative `wd`.  No
replacement derivative field and no assumed density identity. -/
theorem hasDerivAt_quadE055
    (T T' : ℝ → Fin 48 → Fin 48 → ℝ) (w wd : ℝ → Fin 48 → ℝ) (t : ℝ)
    (hT : ∀ a b, HasDerivAt (fun r => T r a b) (T' t a b) t)
    (hw : ∀ a, HasDerivAt (fun r => w r a) (wd t a) t)
    (hsymm : ∀ a b, T t a b = T t b a) :
    HasDerivAt (fun r => quadE055 (T r) (w r) (w r))
      (quadE055 (T' t) (w t) (w t) + 2 * quadE055 (T t) (wd t) (w t)) t := by
  have step : ∀ a b : Fin 48,
      HasDerivAt (fun r => w r a * (T r a b * w r b))
        (wd t a * (T t a b * w t b)
          + (w t a * (T' t a b * w t b) + w t a * (T t a b * wd t b))) t := by
    intro a b
    have h1 : HasDerivAt (fun r => T r a b * w r b)
        (T' t a b * w t b + T t a b * wd t b) t := (hT a b).mul (hw b)
    have h2 := (hw a).mul h1
    simpa [mul_add, add_assoc] using h2
  have hsum : HasDerivAt (fun r => quadE055 (T r) (w r) (w r))
      (∑ a : Fin 48, ∑ b : Fin 48,
        (wd t a * (T t a b * w t b)
          + (w t a * (T' t a b * w t b) + w t a * (T t a b * wd t b)))) t := by
    unfold quadE055
    exact HasDerivAt.sum (fun a _ => HasDerivAt.sum (fun b _ => step a b))
  -- rearrange the three double sums; the last one equals the first by symmetry
  have hsplit : (∑ a : Fin 48, ∑ b : Fin 48,
        (wd t a * (T t a b * w t b)
          + (w t a * (T' t a b * w t b) + w t a * (T t a b * wd t b))))
      = (∑ a : Fin 48, ∑ b : Fin 48, wd t a * (T t a b * w t b))
        + ((∑ a : Fin 48, ∑ b : Fin 48, w t a * (T' t a b * w t b))
          + ∑ a : Fin 48, ∑ b : Fin 48, w t a * (T t a b * wd t b)) := by
    simp [Finset.sum_add_distrib]
  have hswap : (∑ a : Fin 48, ∑ b : Fin 48, w t a * (T t a b * wd t b))
      = ∑ a : Fin 48, ∑ b : Fin 48, wd t a * (T t a b * w t b) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    rw [hsymm b a]; ring
  have hfin : (∑ a : Fin 48, ∑ b : Fin 48,
      (wd t a * (T t a b * w t b)
        + (w t a * (T' t a b * w t b) + w t a * (T t a b * wd t b))))
      = quadE055 (T' t) (w t) (w t) + 2 * quadE055 (T t) (wd t) (w t) := by
    rw [hsplit, hswap]
    unfold quadE055
    ring
  rw [hfin] at hsum
  exact hsum

end KWDensity055
