import B2Join1450
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Topology.Algebra.Module.FiniteDimension

set_option autoImplicit false

open KWSzaHtail258 Input2PolarTensorCore946 KWStaticKWAlgebra

namespace Input2RotatedFieldJet452

theorem rotated_field_jet (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1)
    (D : Vec → Vec)
    (hD : ∀ v : Vec, D v = ![v 0, (c ^ 2 - s ^ 2) * v 1 - (2 * s * c) * v 2,
      (2 * s * c) * v 1 + (c ^ 2 - s ^ 2) * v 2])
    (Gr : (Fin 8 → Vec) → (Fin 8 → Vec))
    (hGr : ∀ w : Fin 8 → Vec, Gr w = ![D (w 0), D (c • w 1 - s • w 2), D (s • w 1 + c • w 2),
      D (w 3), D (w 4), D (c • w 5 - s • w 6), D (s • w 5 + c • w 6), D (w 7)])
    (Wc : CValue → CValue)
    (hWc : ∀ z : CValue, Wc z = KWPairPrincipal314.complexify
      (Gr (KWPairPrincipal314.reSlots z)) (Gr (KWPairPrincipal314.imSlots z)))
    (f : Euc3 → CValue) (q : Euc3) (hf : DifferentiableAt ℝ f q)
    (g : Euc3 → CValue)
    (hg : ∀ y : Euc3, g y = Wc (f ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm
      (![c * y 0 + s * y 1, -s * y 0 + c * y 1, y 2] : Fin 3 → ℝ))))
    (p : Euc3) (hp0 : p 0 = c * q 0 - s * q 1) (hp1 : p 1 = s * q 0 + c * q 1)
    (hp2 : p 2 = q 2) :
    DifferentiableAt ℝ g p ∧ g p = Wc (f q) ∧
      fderiv ℝ g p ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single 0 1)) =
        (c : ℂ) • Wc (fderiv ℝ f q ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single 0 1))) -
          (s : ℂ) • Wc (fderiv ℝ f q ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single 1 1))) ∧
      fderiv ℝ g p ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single 1 1)) =
        (s : ℂ) • Wc (fderiv ℝ f q ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single 0 1))) +
          (c : ℂ) • Wc (fderiv ℝ f q ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single 1 1))) ∧
      fderiv ℝ g p ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single 2 1)) =
        Wc (fderiv ℝ f q ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single 2 1))) := by
  have hadd (x y : CValue) : Wc (x + y) = Wc x + Wc y := by
    simpa using Input2B2Join439.wc_mix c s hcs D hD Gr hGr Wc hWc 1 1 x y
  have hsmul (t : ℝ) (x : CValue) : Wc (t • x) = t • Wc x := by
    simpa only [Complex.coe_smul, zero_smul, add_zero] using
      Input2B2Join439.wc_mix c s hcs D hD Gr hGr Wc hWc t 0 x x
  let L : CValue →L[ℝ] CValue := LinearMap.toContinuousLinearMap
    { toFun := Wc, map_add' := hadd, map_smul' := hsmul }
  let M : Euc3 →L[ℝ] Euc3 := LinearMap.toContinuousLinearMap
    { toFun := fun y => (_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm
        (![c * y 0 + s * y 1, -s * y 0 + c * y 1, y 2] : Fin 3 → ℝ)
      map_add' := by
        intro x y
        apply PiLp.ext
        intro i
        fin_cases i <;> simp [PiLp.add_apply] <;> ring
      map_smul' := by
        intro t y
        apply PiLp.ext
        intro i
        fin_cases i <;> simp [PiLp.smul_apply] <;> ring }
  have hMp : M p = q := by
    apply PiLp.ext
    intro i
    fin_cases i
    · change c * p 0 + s * p 1 = q 0
      rw [hp0, hp1]
      linear_combination (q 0) * hcs
    · change -s * p 0 + c * p 1 = q 1
      rw [hp0, hp1]
      linear_combination (q 1) * hcs
    · exact hp2
  have heq : g = fun y => L (f (M y)) := funext hg
  have hd : HasFDerivAt g (L.comp ((fderiv ℝ f q).comp M)) p := by
    rw [heq]
    have hf' : HasFDerivAt f (fderiv ℝ f q) (M p) := by
      rw [hMp]
      exact hf.hasFDerivAt
    exact L.hasFDerivAt.comp p (hf'.comp p M.hasFDerivAt)
  have hv : g p = Wc (f q) := by
    rw [heq]
    change L (f (M p)) = _
    rw [hMp]
    rfl
  let e (i : Fin 3) : Euc3 := (_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single i 1)
  have h0 : M (e 0) = c • e 0 - s • e 1 := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [M, e, PiLp.smul_apply, PiLp.sub_apply, Pi.single_apply]
  have h1 : M (e 1) = s • e 0 + c • e 1 := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [M, e, PiLp.smul_apply, PiLp.add_apply, Pi.single_apply]
  have h2 : M (e 2) = e 2 := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [M, e, Pi.single_apply]
  refine ⟨hd.differentiableAt, hv, ?_, ?_, ?_⟩
  · change fderiv ℝ g p (e 0) = _
    rw [hd.fderiv]
    change L (fderiv ℝ f q (M (e 0))) = _
    rw [h0, map_sub, map_smul, map_smul, map_sub, map_smul, map_smul]
    rfl
  · change fderiv ℝ g p (e 1) = _
    rw [hd.fderiv]
    change L (fderiv ℝ f q (M (e 1))) = _
    rw [h1, map_add, map_smul, map_smul, map_add, map_smul, map_smul]
    rfl
  · change fderiv ℝ g p (e 2) = _
    rw [hd.fderiv]
    change L (fderiv ℝ f q (M (e 2))) = _
    rw [h2]
    rfl


end Input2RotatedFieldJet452
