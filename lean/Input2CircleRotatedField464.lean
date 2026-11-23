import Input2AngularCoreSubmodule336

set_option autoImplicit false

open KWSzaHtail258 Input2PolarTensorCore946 MeasureTheory
open scoped ContDiff

namespace Input2CircleRotatedField464

theorem rotated_field_admissible (c s : ℝ)
    (rho : Sphere3 → Sphere3) (hrhoc : Continuous rho)
    (hrho : ∀ n : Sphere3,
      (rho n : Euc3) 0 = c * (n : Euc3) 0 + s * (n : Euc3) 1 ∧
      (rho n : Euc3) 1 = -(s * (n : Euc3) 0) + c * (n : Euc3) 1 ∧
      (rho n : Euc3) 2 = (n : Euc3) 2)
    (W : CValue →L[ℂ] CValue)
    (f : Euc3 → CValue) (hf : ContDiff ℝ ∞ f)
    (hKf : tsupport (fun n : Sphere3 => f (n : Euc3)) ⊆
      {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})
    (g : Euc3 → CValue)
    (hg : ∀ y : Euc3, g y = W (f ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm
      (![c * y 0 + s * y 1, -s * y 0 + c * y 1, y 2] : Fin 3 → ℝ)))) :
    ContDiff ℝ ∞ g ∧
      tsupport (fun n : Sphere3 => g (n : Euc3)) ⊆
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)} ∧
      ∀ n : Sphere3, g (n : Euc3) = W (f (rho n : Euc3)) := by
  -- (c) representative equality on the sphere
  have hrep : ∀ n : Sphere3, g (n : Euc3) = W (f (rho n : Euc3)) := by
    intro n
    rw [hg]
    obtain ⟨h0, h1, h2⟩ := hrho n
    have hpt : (_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm
        (![c * (n : Euc3) 0 + s * (n : Euc3) 1, -s * (n : Euc3) 0 + c * (n : Euc3) 1,
          (n : Euc3) 2] : Fin 3 → ℝ) = (rho n : Euc3) := by
      apply PiLp.ext
      intro i
      fin_cases i
      · show c * (n : Euc3) 0 + s * (n : Euc3) 1 = (rho n : Euc3) 0
        rw [h0]
      · show -s * (n : Euc3) 0 + c * (n : Euc3) 1 = (rho n : Euc3) 1
        rw [h1]
        ring
      · show (n : Euc3) 2 = (rho n : Euc3) 2
        rw [h2]
    rw [hpt]
  refine ⟨?_, ?_, hrep⟩
  · -- (a) smoothness: g = W ∘ f ∘ L with L real-linear
    have hc : ∀ i : Fin 3, ContDiff ℝ ∞ (fun y : Euc3 => y i) :=
      fun i => ((contDiff_piLp 2).mp contDiff_id) i
    have hL : ContDiff ℝ ∞ (fun y : Euc3 => (_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm
        (![c * y 0 + s * y 1, -s * y 0 + c * y 1, y 2] : Fin 3 → ℝ)) := by
      rw [contDiff_piLp]
      intro i
      fin_cases i
      · exact (contDiff_const.mul (hc 0)).add (contDiff_const.mul (hc 1))
      · exact (contDiff_const.mul (hc 0)).add (contDiff_const.mul (hc 1))
      · exact hc 2
    have hfun : g = fun y : Euc3 => (W.restrictScalars ℝ)
        (f ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm
          (![c * y 0 + s * y 1, -s * y 0 + c * y 1, y 2] : Fin 3 → ℝ))) := funext hg
    rw [hfun]
    exact (W.restrictScalars ℝ).contDiff.comp (hf.comp hL)
  · -- (b) hemisphere support of the sphere restriction
    have hG : (fun n : Sphere3 => g (n : Euc3)) = fun n => W (f (rho n : Euc3)) :=
      funext hrep
    rw [hG]
    intro n hn
    have hsub : Function.support (fun m : Sphere3 => W (f (rho m : Euc3))) ⊆
        rho ⁻¹' Function.support (fun m : Sphere3 => f (m : Euc3)) := by
      intro m hm
      simp only [Function.mem_support, Set.mem_preimage] at hm ⊢
      intro h0
      exact hm (by rw [h0, map_zero])
    have hn' : rho n ∈ tsupport (fun m : Sphere3 => f (m : Euc3)) :=
      hrhoc.closure_preimage_subset _ (closure_mono hsub hn)
    have hpos : 0 < (rho n : Euc3) 2 := hKf hn'
    show 0 < (n : Euc3) 2
    rw [← (hrho n).2.2]
    exact hpos

end Input2CircleRotatedField464
