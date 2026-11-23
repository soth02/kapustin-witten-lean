import GmFiniteMatrixLift202
import GmCorrectedCoordinate198
import GmAffineEntrySumNorm1301
open scoped BigOperators
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace GmLiteralFiniteMatrix202
theorem literal_finite_matrix_sixjet202 :
    ∀ c : ℝ, 0 < c → c < 2 → ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, ∀ a : Fin n → ℕ,
        (∀ i, a i = 1 ∨ a i = 2) →
      ∀ F G R : Fin n → ℝ → ℝ,
        (∀ i, F i = GmOffDiagSym159.Rp (a i) ∨
          F i = GmOffDiagSym159.Rm (a i)) →
        (∀ i, G i = GmOffDiagSym159.Vp (a i) ∨
          G i = GmOffDiagSym159.Vm (a i)) →
        (∀ i, R i = GmOffDiagSym159.Rp (a i) ∨
          R i = GmOffDiagSym159.Rm (a i)) →
      ∀ y s : ℝ, c ≤ y → y ≤ 4 - c → c ≤ s → s ≤ 4 - c →
      ∀ β : Bool, (if β then s ≤ y else y ≤ s) →
      ∀ σ : Fin n → ℝ, (∀ i, σ i = 1 ∨ σ i = -1) →
      ∀ f : Fin n → ℝ → ℝ,
        (∀ i, f i = (fun t : ℝ => σ i * (if β then
          G i (t * y) * F i (t * s) -
            R i (t * y) * F i (t * s) * GmOffDiagSym159.qa (a i) t
        else
          F i (t * y) * G i (t * s) -
            F i (t * y) * R i (t * s) * GmOffDiagSym159.qa (a i) t))) →
      ∀ q p : Fin n → ℕ, (∀ i, q i + p i ≤ 2) →
      ∀ x B r : ℝ, 0 ≤ B → 0 < x ^ 2 + B →
        r = Real.sqrt (x ^ 2 + B) → 1 ≤ r →
      ∀ u v w z : Fin n → ℝ,
        (∀ i, |u i| ≤ r) → (∀ i, |w i| ≤ r) →
        (∀ i, |v i| ≤ 1) → (∀ i, |z i| ≤ 1) →
      ∀ A : Fin n → Matrix (Fin 24) (Fin 24) ℂ,
        let K : ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun t =>
          ∑ i : Fin n,
            ((f i (Real.sqrt ((x + t) ^ 2 + B)) *
              ((u i + v i * t) / Real.sqrt ((x + t) ^ 2 + B)) ^ q i *
              ((w i + z i * t) / Real.sqrt ((x + t) ^ 2 + B)) ^ p i : ℝ) : ℂ) • A i;
        (∀ h k : Fin 24, ContDiffAt ℝ 6 (fun t : ℝ => K t h k) 0) ∧
        ∀ m : ℕ, m ≤ 6 →
          GmAffineEntrySumNorm1301.N (GmAffineEntrySumNorm1301.J m K) ≤
            (∏ j ∈ Finset.range m, (3 * (j : ℝ) + 5)) *
              ((m : ℝ) + 1) * C * (r⁻¹)^m *
              Real.exp (-(|y - s| * r) / 2) *
              (∑ i : Fin n, GmAffineEntrySumNorm1301.N (A i)) := by
  intro c hc hc2
  obtain ⟨C, hC, coord⟩ := GmCorrectedCoordinate198.signed_corrected_coordinate_sixjet198 c hc hc2
  obtain ⟨D, hD, radial⟩ := GmCorrectedRadial196.signed_corrected_radial_sixjet196 c hc hc2
  refine ⟨C, hC, ?_⟩
  intro n a ha F G R hF hG hR y s hy hy' hs hs' β hβ σ hσ f hf
  intro q p hqp x B r hB hx hr hr1 u v w z hu hw hv hz A
  let g : Fin n → ℝ → ℝ := fun i t =>
    f i (Real.sqrt ((x + t)^2 + B)) *
      ((u i + v i*t) / Real.sqrt ((x+t)^2+B)) ^ q i *
      ((w i + z i*t) / Real.sqrt ((x+t)^2+B)) ^ p i
  have hroot : ContDiffAt ℝ 6 (fun t : ℝ => Real.sqrt ((x+t)^2+B)) 0 := by
    apply ContDiffAt.sqrt
    · exact ((contDiffAt_const.add contDiffAt_id).pow 2).add contDiffAt_const
    · simpa using ne_of_gt hx
  have hroot0 : Real.sqrt ((x+(0:ℝ))^2+B) ≠ 0 := by
    simpa using ne_of_gt (Real.sqrt_pos.2 hx)
  have hg (i : Fin n) : ContDiffAt ℝ 6 (g i) 0 := by
    have hfi := (radial (a i) (ha i) (F i) (G i) (R i) (hF i) (hG i) (hR i)
      y s hy hy' hs hs' β hβ (σ i) (hσ i) (f i) (hf i)).1 r hr1
    have hfi' : ContDiffAt ℝ 6 (f i) (Real.sqrt ((x+0)^2+B)) := by
      simpa only [add_zero, ← hr] using hfi
    exact ((hfi'.comp 0 hroot).mul
      (((contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).div hroot hroot0).pow _)).mul
      (((contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).div hroot hroot0).pow _)
  have transfer := GmFiniteMatrixLift202.finite_matrix_sixjet202 n g A hg
  refine ⟨transfer.1, ?_⟩
  intro m hm
  calc
    _ ≤ ∑ i : Fin n, |iteratedDeriv m (g i) 0| * GmAffineEntrySumNorm1301.N (A i) :=
      (transfer.2 m hm).2
    _ ≤ ∑ i : Fin n,
        ((∏ j ∈ Finset.range m, (3*(j:ℝ)+5)) * ((m:ℝ)+1) * C *
          (r⁻¹)^m * Real.exp (-(|y-s| *r)/2)) * GmAffineEntrySumNorm1301.N (A i) := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_right
        (coord (a i) (ha i) (F i) (G i) (R i) (hF i) (hG i) (hR i)
          y s hy hy' hs hs' β hβ (σ i) (hσ i) (f i) (hf i)
          (q i) (p i) m (hqp i) hm x B (u i) (v i) (w i) (z i) r
          hB hx hr hr1 (hu i) (hw i) (hv i) (hz i))
        (GmAffineEntrySumNorm1301.N_nonneg (A i))
    _ = _ := (Finset.mul_sum _ _ _).symm

end GmLiteralFiniteMatrix202
