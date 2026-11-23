import GmOffDiagOverlap159
import Mathlib.Topology.Instances.Matrix
open scoped BigOperators
open GmOffDiagOverlap159
set_option autoImplicit false
namespace GmConjFourier266

noncomputable def sigma : Matrix (Fin 24) (Fin 24) ℂ →+ Matrix (Fin 24) (Fin 24) ℂ where
  toFun X := X.map (starRingEnd ℂ)
  map_zero' := by ext i j; simp
  map_add' X Y := by ext i j; simp

theorem sigma_cont : Continuous sigma :=
  continuous_id.matrix_map Complex.continuous_conj

theorem sigma_invol : Function.LeftInverse sigma sigma := by
  intro X
  ext i j
  simp [sigma]

theorem sigma_tsum (f : (Fin 3 → ℤ) → Matrix (Fin 24) (Fin 24) ℂ) :
    sigma (∑' n, f n) = ∑' n, sigma (f n) := by
  by_cases hf : Summable f
  · exact hf.map_tsum sigma sigma_cont
  · have hn : ¬ Summable (sigma ∘ f) :=
      fun h => hf ((Summable.map_iff_of_leftInverse sigma sigma sigma_cont sigma_cont sigma_invol).mp h)
    rw [tsum_eq_zero_of_not_summable hf, show (∑' n, sigma (f n)) = 0 from
      tsum_eq_zero_of_not_summable hn]
    exact sigma.map_zero

theorem sigma_smul (c : ℂ) (X : Matrix (Fin 24) (Fin 24) ℂ) :
    sigma (c • X) = (starRingEnd ℂ) c • sigma X := by
  ext i j
  simp [sigma, Matrix.smul_apply, map_mul]

theorem phase_conj (r : Fin 3 → ℝ) (n : Fin 3 → ℤ) :
    (starRingEnd ℂ) (ephase r n) = ephase r (-n) := by
  simp [ephase, ← Complex.exp_conj, Finset.sum_neg_distrib, map_ofNat]

theorem phase_six (r : Fin 3 → ℝ) (n : Fin 3 → ℤ) (k : Fin 3) :
    ephase r (n + (6 : ℤ) • ej k) =
      Complex.exp (((2 * Real.pi * r k : ℝ) : ℂ) * Complex.I) * ephase r n := by
  have hd : (∑ l : Fin 3, (((n + (6 : ℤ) • ej k) l : ℤ) : ℝ) * r l) =
      (∑ l : Fin 3, (n l : ℝ) * r l) + 6 * r k := by
    fin_cases k <;> simp [ej, Fin.sum_univ_three] <;> ring
  unfold ephase
  rw [← Complex.exp_add, hd]
  congr 1
  push_cast
  ring

theorem conj_F216_266 (b : (Fin 3 → ℤ) → Matrix (Fin 24) (Fin 24) ℂ) (r : Fin 3 → ℝ) :
    (F216 b r).map (starRingEnd ℂ) =
      F216 (fun n : Fin 3 → ℤ => (b (-n)).map (starRingEnd ℂ)) r := by
  change sigma (F216 b r) = F216 (fun n => sigma (b (-n))) r
  unfold F216
  rw [sigma_smul, sigma_tsum]
  have hc : (starRingEnd ℂ) (1 / 216 : ℂ) = 1 / 216 := by simp [map_ofNat]
  rw [hc]
  congr 1
  simp_rw [sigma_smul, phase_conj]
  simpa using (Equiv.neg (Fin 3 → ℤ)).tsum_eq
    (fun n => ephase r n • sigma (b (-n)))

theorem F216_shift_six266 (b : (Fin 3 → ℤ) → Matrix (Fin 24) (Fin 24) ℂ) (k : Fin 3)
    (r : Fin 3 → ℝ) :
    F216 (fun n : Fin 3 → ℤ => b (n - (6 : ℤ) • ej k)) r =
      Complex.exp (((2 * Real.pi * r k : ℝ) : ℂ) * Complex.I) • F216 b r := by
  unfold F216
  rw [← (Equiv.addRight ((6 : ℤ) • ej k)).tsum_eq
    (fun n => ephase r n • b (n - (6 : ℤ) • ej k))]
  change (1 / 216 : ℂ) • (∑' n, ephase r (n + (6 : ℤ) • ej k) • b (n + (6 : ℤ) • ej k - (6 : ℤ) • ej k)) = _
  simp only [add_sub_cancel_right]
  simp_rw [phase_six, mul_smul]
  rw [tsum_const_smul'']
  exact smul_comm _ _ _
end GmConjFourier266
