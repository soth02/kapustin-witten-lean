import Input3SourceModeTerm
import Input3SourceProduct
import Input3FiniteSourceAction

open GmOffDiagSym159 Input3SeparatedKernel Input3SourceHeight Input3FiniteSourceAction
open MeasureTheory Filter Set
open scoped Matrix Interval Topology
set_option autoImplicit false
noncomputable section
namespace Input3SourceInverse

abbrev V := Fin 24 → ℂ
def rhs (n : Lattice) (u g : ℝ → V) (s : ℝ) : V :=
  ((s⁻¹:ℝ):ℂ) • g s + generator n s *ᵥ u s

/-- Green integration by parts in the source variable, at a fixed evaluation height.
The lower and upper traces enter on their corresponding original branches. -/
theorem interior_inverse (n : Lattice) (hn : n ≠ 0) (u g : ℝ → V) {y : ℝ}
    (hy : 0 < y) (hy4 : y < 4)
    (hd : ∀ s ∈ Ioo (0:ℝ) 4, ∀ l, HasDerivAt (fun t => u t l) (rhs n u g s l) s)
    (k : Fin 24) (hI : IntegrableOn (modeTerm 0 n y g k) (Ioo 0 4))
    (hlo : Tendsto (fun s => (kPlus n y s *ᵥ u s) k) (𝓝[>] 0) (𝓝 0))
    (hhi : Tendsto (fun s => (kMinus n y s *ᵥ u s) k) (𝓝[<] 4) (𝓝 0)) :
    (∫ s in Ioo (0:ℝ) 4, modeTerm 0 n y g k s) = u y k := by
  have dplus (s : ℝ) (hs : s ∈ Ioo 0 y) :
      HasDerivAt (fun t => (kPlus n y t *ᵥ u t) k) (modeTerm 0 n y g k s) s := by
    have hp := plus_product n hn y hs.1 u _ (hd s ⟨hs.1,hs.2.trans hy4⟩) k
    simpa [rhs,modeTerm,coeff,mult,hs.2.le,Matrix.mulVec_smul] using hp
  have dminus (s : ℝ) (hs : s ∈ Ioo y 4) :
      HasDerivAt (fun t => (kMinus n y t *ᵥ u t) k) (modeTerm 0 n y g k s) s := by
    have hp := minus_product n hn y (hy.trans hs.1) u _ (hd s ⟨hy.trans hs.1,hs.2⟩) k
    simpa [rhs,modeTerm,coeff,mult,not_le.mpr hs.1,Matrix.mulVec_smul] using hp
  have hIy : IntervalIntegrable (modeTerm 0 n y g k) volume 0 y :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hy.le).2 (hI.mono_set (Ioo_subset_Ioo_right hy4.le))
  have hyI : IntervalIntegrable (modeTerm 0 n y g k) volume y 4 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hy4.le).2 (hI.mono_set (Ioo_subset_Ioo_left hy.le))
  have L := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hy dplus hIy hlo
    (plus_product n hn y hy u _ (hd y ⟨hy,hy4⟩) k).continuousAt.continuousWithinAt
  have R := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hy4 dminus hyI
    (minus_product n hn y hy u _ (hd y ⟨hy,hy4⟩) k).continuousAt.continuousWithinAt hhi
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 4),
    ← intervalIntegral.integral_add_adjacent_intervals hIy hyI,L,R,sub_zero,zero_sub,← sub_eq_add_neg]
  exact congrFun (show (kPlus n y y *ᵥ u y) - (kMinus n y y *ᵥ u y) = u y by
    rw [← Matrix.sub_mulVec,GmOffDiagJump166.jump166 n y hy,Matrix.one_mulVec]) k

end Input3SourceInverse
