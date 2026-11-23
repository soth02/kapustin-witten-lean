import GmRealG266
import GmConjCoef266
import GmConjKernel266
import GmConjSymbol266
open scoped BigOperators
open GmOffDiagSym159 GmOffDiagOverlap159
set_option autoImplicit false
namespace GmLiteralReal271
theorem literal_real271 (i : Fin 5) :
    let a : ℝ × ℝ → (Fin 3 → ℤ) → M24 := fun p m =>
      mult i (if p.2 ≤ p.1 then kPlus m p.1 p.2 else kMinus m p.1 p.2) m p.1
    let Q : Fin 3 → ℝ × ℝ → (Fin 3 → ℝ) → M24 := fun k p r =>
      (dj k r ^ 6)⁻¹ • F216 (Nat.iterate (diff k) 6 (a p)) r
    let G : (ℝ × ℝ) × (Fin 3 → ℝ) → M24 := fun q =>
      if dj 0 q.2 ≠ 0 then Q 0 q.1 q.2
      else if dj 1 q.2 ≠ 0 then Q 1 q.1 q.2
      else if dj 2 q.2 ≠ 0 then Q 2 q.1 q.2
      else F216 (a q.1) q.2
    ∀ (p : ℝ × ℝ) (r : Fin 3 → ℝ),
      (G (p, r)).map (starRingEnd ℂ) = G (p, r) ∧ (G (p, r)).map Complex.im = 0 ∧
        ((G (p, r)).map Complex.re).map (fun x : ℝ => (x : ℂ)) = G (p, r) := by
  intro a Q G
  have hconj : ∀ p n, (a p (-n)).map (starRingEnd ℂ) = a p n := fun p n =>
    GmConjCoef266.conj_coef266 GmConjSymbol266.xi_neg266 GmConjSymbol266.conj_Hn266
      (GmConjKernel266.conj_kPlus266 GmConjSymbol266.lam_neg266 GmConjSymbol266.conj_Tn266)
      (GmConjKernel266.conj_kMinus266 GmConjSymbol266.lam_neg266 GmConjSymbol266.conj_Tn266)
      i p n
  intro p r
  obtain ⟨h1, h2⟩ := GmRealG266.real_G266 a hconj p r
  refine ⟨h1, h2, ?_⟩
  ext k l
  apply Complex.ext
  · rfl
  · simpa only [Matrix.map_apply, Complex.ofReal_im, Matrix.zero_apply] using
      (congrFun (congrFun h2 k) l).symm
end GmLiteralReal271
