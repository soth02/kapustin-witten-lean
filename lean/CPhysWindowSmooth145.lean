import CPhysLiteralOutputSquare140
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option autoImplicit false
open scoped BigOperators Matrix
namespace CPhysWindowSmooth145
open KWCPhys363

theorem entry_mul {f g : ℝ → Mat24}
    (hf : ∀ i j, ContDiffOn ℝ (⊤ : ℕ∞) (fun u => f u i j) (Set.Ioo 0 1))
    (hg : ∀ i j, ContDiffOn ℝ (⊤ : ℕ∞) (fun u => g u i j) (Set.Ioo 0 1)) :
    ∀ i j, ContDiffOn ℝ (⊤ : ℕ∞) (fun u => (f u * g u) i j) (Set.Ioo 0 1) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact ContDiffOn.sum fun k _ => (hf i k).mul (hg k j)

theorem ofReal {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (Set.Ioo 0 1)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun u => (f u : ℂ)) (Set.Ioo 0 1) := by
  exact Complex.ofRealCLM.contDiff.comp_contDiffOn hf

theorem coefficients :
    ContDiffOn ℝ (⊤ : ℕ∞) s (Set.Ioo 0 1) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) a (Set.Ioo 0 1) ∧
    (∀ i j, ContDiffOn ℝ (⊤ : ℕ∞) (fun u => M u i j) (Set.Ioo 0 1)) ∧
    (∀ i j, ContDiffOn ℝ (⊤ : ℕ∞) (fun u => C u i j) (Set.Ioo 0 1)) ∧
    (∀ i j, ContDiffOn ℝ (⊤ : ℕ∞) (fun u => V0 u i j) (Set.Ioo 0 1)) := by
  have hp : ContDiffOn ℝ (⊤ : ℕ∞) p (Set.Ioo 0 1) :=
    contDiffOn_const.sub (contDiffOn_id.pow 2)
  have hq : ContDiffOn ℝ (⊤ : ℕ∞) q (Set.Ioo 0 1) :=
    contDiffOn_const.add ((contDiffOn_id.pow 2).div_const 3)
  have hq0 : ∀ u ∈ Set.Ioo (0 : ℝ) 1, q u ≠ 0 := by
    intro u _; unfold q; positivity
  have hs : ContDiffOn ℝ (⊤ : ℕ∞) s (Set.Ioo 0 1) := by
    apply hp.sqrt
    intro u hu
    have : 0 < p u := by unfold p; nlinarith [hu.1, hu.2]
    exact this.ne'
  have ha : ContDiffOn ℝ (⊤ : ℕ∞) a (Set.Ioo 0 1) :=
    (contDiffOn_const.mul hp).div hq hq0
  have hM : ∀ i j, ContDiffOn ℝ (⊤ : ℕ∞) (fun u => M u i j) (Set.Ioo 0 1) := by
    intro i j
    simp only [M, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact (contDiffOn_id.mul contDiffOn_const).add (hs.mul contDiffOn_const)
  have hC : ∀ i j, ContDiffOn ℝ (⊤ : ℕ∞) (fun u => C u i j) (Set.Ioo 0 1) := by
    intro i j
    simp only [C, Matrix.smul_apply, smul_eq_mul]
    exact (hs.inv (fun u hu => CPhysOutputHermitianSymmetries134.s_ne_zero u hu.1 hu.2)).mul contDiffOn_const
  have hden : ∀ u ∈ Set.Ioo (0 : ℝ) 1, u * q u ≠ 0 :=
    fun u hu => mul_ne_zero hu.1.ne' (hq0 u hu)
  have hV : ∀ i j, ContDiffOn ℝ (⊤ : ℕ∞) (fun u => V0 u i j) (Set.Ioo 0 1) := by
    intro i j
    simp only [V0, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact ((hp.div (contDiffOn_id.mul hq) hden).mul contDiffOn_const).add
      (((contDiffOn_const.add (contDiffOn_const.mul (contDiffOn_id.pow 2))).div
        (contDiffOn_id.mul hq) hden).mul contDiffOn_const)
  exact ⟨hs, ha, hM, hC, hV⟩

theorem B_smooth : ∀ i j,
    ContDiffOn ℝ (⊤ : ℕ∞) (fun u => ((M u).transpose * C u) i j) (Set.Ioo 0 1) :=
  entry_mul (fun i j => coefficients.2.2.1 j i) coefficients.2.2.2.1

theorem R_smooth : ∀ i j,
    ContDiffOn ℝ (⊤ : ℕ∞) (fun u => ((M u).transpose * C u * (G + a u • L) +
      (M u).transpose * V0 u - (1 / 2 : ℝ) • (1 : Mat24)) i j) (Set.Ioo 0 1) := by
  have hF : ∀ i j, ContDiffOn ℝ (⊤ : ℕ∞) (fun u => (G + a u • L) i j) (Set.Ioo 0 1) := by
    intro i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact contDiffOn_const.add (coefficients.2.1.mul contDiffOn_const)
  intro i j
  exact (((entry_mul B_smooth hF) i j).add
    ((entry_mul (fun i j => coefficients.2.2.1 j i) coefficients.2.2.2.2) i j)).sub contDiffOn_const

theorem profile_deriv_continuous (n : ℤ) (g : P) (hg : Dn n g) :
    ∀ i, ContinuousOn (fun u => heightDeriv g u i) (Set.Ioo 0 1) := by
  have he := CPhysDomainInteriorSmooth106.domain_extend_contDiffOn_interior n g hg
  intro i
  exact (contDiffOn_pi.1 he i).continuousOn_deriv_of_isOpen isOpen_Ioo (by exact_mod_cast le_top)

end CPhysWindowSmooth145
