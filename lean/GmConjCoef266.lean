import GmOffDiagSym159
open scoped BigOperators
open GmOffDiagSym159
set_option autoImplicit false
namespace GmConjCoef266

theorem conj_Ac : Ac.map (starRingEnd ℂ) = Ac := by
  ext a b
  change starRingEnd ℂ (((KWXprimeU0.Acoord a b : ℝ) : ℂ)) = _
  simp only [Complex.conj_ofReal]
  rfl

theorem conj_mult
    (hX : ∀ (n : Fin 3 → ℤ) (j : Fin 3), xi (-n) j = -xi n j)
    (hH : ∀ n : Fin 3 → ℤ, (Hn (-n)).map (starRingEnd ℂ) = Hn n)
    (i : Fin 5) (K L : M24) (n : Fin 3 → ℤ) (y : ℝ)
    (hK : K.map (starRingEnd ℂ) = L) :
    (mult i K (-n) y).map (starRingEnd ℂ) = mult i L n y := by
  have hs (c : ℂ) (X : M24) :
      (c • X).map (starRingEnd ℂ) = starRingEnd ℂ c • X.map (starRingEnd ℂ) :=
    Matrix.map_smul' _ _ _ (map_mul _)
  have hc (j : Fin 3) :
      starRingEnd ℂ (Complex.I * ((y * xi (-n) j : ℝ) : ℂ)) =
        Complex.I * ((y * xi n j : ℝ) : ℂ) := by
    rw [map_mul, Complex.conj_I, Complex.conj_ofReal, hX]
    push_cast
    ring
  unfold mult
  split_ifs
  · exact hK
  · rw [hs, hc, hK]
  · rw [hs, hc, hK]
  · rw [hs, hc, hK]
  · rw [Matrix.map_mul, Matrix.map_add _ (map_add _), hs,
      Complex.conj_ofReal, conj_Ac, hH, hK]

theorem conj_coef266
    (hX : ∀ (n : Fin 3 → ℤ) (j : Fin 3), xi (-n) j = -xi n j)
    (hH : ∀ n : Fin 3 → ℤ, (Hn (-n)).map (starRingEnd ℂ) = Hn n)
    (hP : ∀ (n : Fin 3 → ℤ) (y s : ℝ), (kPlus (-n) y s).map (starRingEnd ℂ) = kPlus n y s)
    (hM : ∀ (n : Fin 3 → ℤ) (y s : ℝ), (kMinus (-n) y s).map (starRingEnd ℂ) = kMinus n y s)
    (i : Fin 5) (p : ℝ × ℝ) (n : Fin 3 → ℤ) :
    (mult i (if p.2 ≤ p.1 then kPlus (-n) p.1 p.2 else kMinus (-n) p.1 p.2) (-n) p.1).map
        (starRingEnd ℂ) =
      mult i (if p.2 ≤ p.1 then kPlus n p.1 p.2 else kMinus n p.1 p.2) n p.1 := by
  apply conj_mult hX hH
  split_ifs
  · exact hP n p.1 p.2
  · exact hM n p.1 p.2
end GmConjCoef266
