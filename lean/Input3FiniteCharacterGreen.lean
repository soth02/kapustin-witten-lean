import Input3PhysicalCharacterGreen

open MeasureTheory Set
open scoped Interval BigOperators
open GmOffDiagSym159 Input3SeparatedKernel
noncomputable section

namespace Input3ModeJump

def polynomial (S : Finset Lattice) (c : Lattice → ℂ) (r : Fin 3 → ℝ) : ℂ :=
  ∑ n ∈ S, c n * (starRingEnd ℂ) (CubeOrthogonality1160.phase 3 n r)

theorem polynomial_at_source (S : Finset Lattice) (c : Lattice → ℂ) :
    polynomial S c 0 = ∑ n ∈ S, c n := by
  simp [polynomial, CubeOrthogonality1160.phase]

def polynomialRead (S : Finset Lattice) (c : Lattice → ℝ → ℂ) (i : Fin 5) (s : ℝ)
    (k l : Fin 24) (y : ℝ) : ℂ :=
  ∫ r in CubeOrthogonality1160.Q 3,
    polynomial S (fun n => c n y) r * Input3PhysicalKernel.readout i y s k l r

private theorem read_sum (S : Finset Lattice) (c : Lattice → ℝ → ℂ) (i : Fin 5)
    {a s b : ℝ} (ha : 0 < a) (has : a < s) (hsb : s < b) (hb : b ≤ 4) (k l : Fin 24) :
    polynomialRead S c i s k l =ᵐ[volume.restrict (Ι a b)]
      (fun y => ∑ n ∈ S, characterRead i n s k l y * c n y) := by
  apply (ae_restrict_iff' measurableSet_uIoc).mpr
  have hns : ∀ᵐ y : ℝ ∂volume, y ≠ s := by simp [ae_iff]
  have hnb : ∀ᵐ y : ℝ ∂volume, y ≠ b := by simp [ae_iff]
  filter_upwards [hns, hnb] with y hys hyb hy
  rw [uIoc_of_le (has.trans hsb).le] at hy
  have hh (n : Lattice) := (inner_integrable i n (ha.trans hy.1)
    ((lt_of_le_of_ne hy.2 hyb).trans_le hb) (ha.trans has) (hsb.trans_le hb) hys k l).const_mul (c n y)
  unfold polynomialRead polynomial characterRead
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [MeasureTheory.integral_finset_sum S (fun n _ => hh n)]
  apply Finset.sum_congr rfl
  intro n _
  rw [MeasureTheory.integral_const_mul, mul_comm]

/-- Every finite horizontal Fourier test can choose an independent height profile for each
    mode. The source is the value of this physical test at horizontal zero and height s. -/
theorem finite_fourier_green (S : Finset Lattice) (φ : Lattice → ℝ → ℂ)
    {a s b : ℝ} (ha : 0 < a) (has : a < s) (hsb : s < b) (hb : b ≤ 4) (k l : Fin 24)
    (hφ : ∀ n ∈ S, ContDiff ℝ 1 (φ n)) (hφa : ∀ n ∈ S, φ n a = 0) (hφb : ∀ n ∈ S, φ n b = 0) :
    -(∫ y in a..b, polynomialRead S (fun n => deriv (φ n)) 0 s k l y) =
      (∫ y in a..b, ((y⁻¹ : ℝ) : ℂ) * polynomialRead S φ 4 s k l y) +
        (1 : M24) k l * polynomial S (fun n => φ n s) 0 := by
  classical
  have hL := read_sum S (fun n => deriv (φ n)) 0 ha has hsb hb k l
  have hR := read_sum S φ 4 ha has hsb hb k l
  have hr : (fun y => ((y⁻¹ : ℝ) : ℂ) * polynomialRead S φ 4 s k l y) =ᵐ[volume.restrict (Ι a b)]
      (fun y => ∑ n ∈ S, ((y⁻¹ : ℝ) : ℂ) * characterRead 4 n s k l y * φ n y) := by
    filter_upwards [hR] with y hy
    rw [hy, Finset.mul_sum]; simp only [mul_assoc]
  have hi (n : Lattice) (hn : n ∈ S) := physical_character_integrable n ha has hsb hb k l (φ n) (hφ n hn)
  rw [intervalIntegral.integral_congr_ae_restrict hL, intervalIntegral.integral_congr_ae_restrict hr,
    intervalIntegral.integral_finset_sum (fun n hn => (hi n hn).1),
    intervalIntegral.integral_finset_sum (fun n hn => (hi n hn).2),
    polynomial_at_source, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun n hn => physical_character_green n ha has hsb hb k l
    (φ n) (hφ n hn) (hφa n hn) (hφb n hn)

end Input3ModeJump
