import Input3SourceHeight

open GmOffDiagSym159 Input3SeparatedKernel
set_option autoImplicit false
noncomputable section

namespace Input3SourceHeight

theorem mulVec_product (K : ℝ → M24) (G : M24) {s : ℝ}
    (hK : ∀ k l, HasDerivAt (fun t => K t k l) (-((K s * G) k l)) s)
    (u : ℝ → Fin 24 → ℂ) (du : Fin 24 → ℂ)
    (hu : ∀ l, HasDerivAt (fun t => u t l) (du l) s) (k : Fin 24) :
    HasDerivAt (fun t => (K t).mulVec (u t) k)
      ((K s).mulVec (du - G.mulVec (u s)) k) s := by
  have h := HasDerivAt.sum (u := Finset.univ) (fun (l : Fin 24) _ => (hK k l).mul (hu l))
  apply h.congr_deriv
  rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec]
  simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem plus_product (n : Lattice) (hn : n ≠ 0) (y : ℝ) {s : ℝ} (hs : 0 < s)
    (u : ℝ → Fin 24 → ℂ) (du : Fin 24 → ℂ)
    (hu : ∀ l, HasDerivAt (fun t => u t l) (du l) s) (k : Fin 24) :
    HasDerivAt (fun t => (kPlus n y t).mulVec (u t) k)
      ((kPlus n y s).mulVec (du - (generator n s).mulVec (u s)) k) s :=
  mulVec_product _ _ (kPlus_deriv n hn y hs) u du hu k

theorem minus_product (n : Lattice) (hn : n ≠ 0) (y : ℝ) {s : ℝ} (hs : 0 < s)
    (u : ℝ → Fin 24 → ℂ) (du : Fin 24 → ℂ)
    (hu : ∀ l, HasDerivAt (fun t => u t l) (du l) s) (k : Fin 24) :
    HasDerivAt (fun t => (kMinus n y t).mulVec (u t) k)
      ((kMinus n y s).mulVec (du - (generator n s).mulVec (u s)) k) s :=
  mulVec_product _ _ (kMinus_deriv n hn y hs) u du hu k

end Input3SourceHeight
