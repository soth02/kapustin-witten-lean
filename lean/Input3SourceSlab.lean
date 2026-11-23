import Input3SourcePaired
import MWLitSpModeOdeIffLphysSlabLean805

open GmOffDiagSym159 Input3SeparatedKernel
open MWLitSpModeContract784 (ModeState ModeAdmissible embedModeProfile M3Tmode)
open MWLitLprimePhysicalLinearMap772 (lphysSlab Jop)
set_option autoImplicit false
noncomputable section

namespace Input3SourceHeight

theorem encode_deriv {w : ℝ → ModeState} {s : ℝ} (hw : DifferentiableAt ℝ w s) (k : Fin 24) :
    HasDerivAt (fun t => encode (w t) k) (encode (deriv w s) k) s := by
  have hslot (b : Fin 2) : HasDerivAt (fun t => w t b k) (deriv w s b k) s := by
    let p : ModeState →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj k : (Fin 24 → ℝ) →L[ℝ] ℝ).comp
        (ContinuousLinearMap.proj b : ModeState →L[ℝ] (Fin 24 → ℝ))
    exact p.hasFDerivAt.comp_hasDerivAt s hw.hasDerivAt
  exact (hslot 0).ofReal_comp.sub ((hslot 1).ofReal_comp.const_mul Complex.I)

/-- The derivative of either branch times the original cosine/sine profile, after
applying the proved 805 slab equation and the literal original normal forcing pack. -/
theorem slab_products (n : Lattice) (hn : n ≠ 0) (y : ℝ) {s : ℝ} (hs : s ∈ Set.Ioo (0:ℝ) 4)
    (w g : ℝ → ModeState) (hwa : ModeAdmissible n w) (hga : ModeAdmissible n g)
    (hw : ∀ t ∈ Set.Ioo (0:ℝ) 4, DifferentiableAt ℝ w t)
    (hphys : ∀ p ∈ KWMW268.Q0box 0,
      lphysSlab (embedModeProfile n w) p = Jop (embedModeProfile n g p)) (k : Fin 24) :
    HasDerivAt (fun t => (kPlus n y t).mulVec (encode (w t)) k)
      ((kPlus n y s).mulVec ((cR (KWXprimeU0.M 3).transpose).mulVec (encode (g s))) k) s ∧
    HasDerivAt (fun t => (kMinus n y t).mulVec (encode (w t)) k)
      ((kMinus n y s).mulVec ((cR (KWXprimeU0.M 3).transpose).mulVec (encode (g s))) k) s := by
  have he := (MWLitSpModeOdeIffLphysSlabLean805.mode_ode_iff_lphys_slab n w g hwa hga hw).2
    hphys s hs
  have hres : encode (deriv w s) - (generator n s).mulVec (encode (w s)) =
      (cR (KWXprimeU0.M 3).transpose).mulVec (encode (g s)) := by
    rw [he, encode_generator, encode_normal]
    funext j
    simp only [encode, Pi.sub_apply, Pi.add_apply, Complex.ofReal_add]
    ring
  rw [← hres]
  exact ⟨plus_product n hn y hs.1 _ _ (encode_deriv (hw s hs)) k,
    minus_product n hn y hs.1 _ _ (encode_deriv (hw s hs)) k⟩

end Input3SourceHeight
