import Input2SeparatedTest433
import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option autoImplicit false

open KWSzaHtail258 Input2PolarTensorCore946
open scoped ContDiff

namespace Input2TypeKTest441

theorem typek_test_contDiffOn (W : ℝ → ℝ → CValue → CValue)
    (hW : ∀ z : CValue, ContDiff ℝ ∞ (fun p : ℝ × ℝ => W p.1 p.2 z))
    (k : ℕ) (φ : CValue) :
    ContDiffOn ℝ ∞ (fun x : Euc3 =>
        ((((x 0 / Real.sqrt (x 0 ^ 2 + x 1 ^ 2) : ℝ) : ℂ) -
          Complex.I * ((x 1 / Real.sqrt (x 0 ^ 2 + x 1 ^ 2) : ℝ) : ℂ)) ^ k) •
        W (x 0 / Real.sqrt (x 0 ^ 2 + x 1 ^ 2)) (x 1 / Real.sqrt (x 0 ^ 2 + x 1 ^ 2)) φ)
      {x : Euc3 | 0 < x 0 ^ 2 + x 1 ^ 2} ∧
    ContDiffOn ℝ ∞ (fun x : Euc3 =>
        ((((x 0 / Real.sqrt (x 0 ^ 2 + x 1 ^ 2) : ℝ) : ℂ) +
          Complex.I * ((x 1 / Real.sqrt (x 0 ^ 2 + x 1 ^ 2) : ℝ) : ℂ)) ^ k) •
        W (x 0 / Real.sqrt (x 0 ^ 2 + x 1 ^ 2)) (x 1 / Real.sqrt (x 0 ^ 2 + x 1 ^ 2)) φ)
      {x : Euc3 | 0 < x 0 ^ 2 + x 1 ^ 2} := by
  have hc (i : Fin 3) : ContDiff ℝ ∞ (fun x : Euc3 => x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).contDiff
  have hq : ContDiff ℝ ∞ (fun x : Euc3 => x 0 ^ 2 + x 1 ^ 2) :=
    ((hc 0).pow 2).add ((hc 1).pow 2)
  have hrho : ContDiffOn ℝ ∞ (fun x : Euc3 => Real.sqrt (x 0 ^ 2 + x 1 ^ 2))
      {x : Euc3 | 0 < x 0 ^ 2 + x 1 ^ 2} :=
    hq.contDiffOn.sqrt (fun x hx => ne_of_gt hx)
  have hrho0 : ∀ x ∈ {x : Euc3 | 0 < x 0 ^ 2 + x 1 ^ 2},
      Real.sqrt (x 0 ^ 2 + x 1 ^ 2) ≠ 0 :=
    fun x hx => ne_of_gt (Real.sqrt_pos.mpr hx)
  have hcos : ContDiffOn ℝ ∞ (fun x : Euc3 => x 0 / Real.sqrt (x 0 ^ 2 + x 1 ^ 2))
      {x : Euc3 | 0 < x 0 ^ 2 + x 1 ^ 2} :=
    (hc 0).contDiffOn.div hrho hrho0
  have hsin : ContDiffOn ℝ ∞ (fun x : Euc3 => x 1 / Real.sqrt (x 0 ^ 2 + x 1 ^ 2))
      {x : Euc3 | 0 < x 0 ^ 2 + x 1 ^ 2} :=
    (hc 1).contDiffOn.div hrho hrho0
  have hWp : ContDiffOn ℝ ∞ (fun x : Euc3 =>
      W (x 0 / Real.sqrt (x 0 ^ 2 + x 1 ^ 2)) (x 1 / Real.sqrt (x 0 ^ 2 + x 1 ^ 2)) φ)
      {x : Euc3 | 0 < x 0 ^ 2 + x 1 ^ 2} :=
    (hW φ).comp_contDiffOn (hcos.prodMk hsin)
  have hcosC : ContDiffOn ℝ ∞ (fun x : Euc3 => ((x 0 / Real.sqrt (x 0 ^ 2 + x 1 ^ 2) : ℝ) : ℂ))
      {x : Euc3 | 0 < x 0 ^ 2 + x 1 ^ 2} :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hcos
  have hsinC : ContDiffOn ℝ ∞ (fun x : Euc3 => ((x 1 / Real.sqrt (x 0 ^ 2 + x 1 ^ 2) : ℝ) : ℂ))
      {x : Euc3 | 0 < x 0 ^ 2 + x 1 ^ 2} :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hsin
  have hsm : ContDiff ℝ ∞ (fun p : ℂ × CValue => p.1 • p.2) :=
    (isBoundedBilinearMap_smul (𝕜 := ℝ) (𝕜' := ℂ) (E := CValue)).contDiff
  exact ⟨hsm.comp_contDiffOn (((hcosC.sub (contDiffOn_const.mul hsinC)).pow k).prodMk hWp),
    hsm.comp_contDiffOn (((hcosC.add (contDiffOn_const.mul hsinC)).pow k).prodMk hWp)⟩

end Input2TypeKTest441
