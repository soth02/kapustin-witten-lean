import CPhysOutputTnPrincipalSplit115
import CPhysLiteralOutputSquare140
import CPhysOutputHermitianSymmetries134
import CPhysDomainInteriorSmooth106
import CPhysCurrentCoefficientDerivative146
import CPhysWindowSmooth145
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option autoImplicit false
open MeasureTheory
open scoped BigOperators Matrix
namespace CPhysSignedBilinearGreenWindow160
open KWCPhys363
open CPhysOutputHermitianSymmetries134 (lift)

/-- Algebra on arbitrary local jets; no analytic premises. -/
theorem jet_identity (Xc Z : Matrix (Fin 24) (Fin 24) ℂ)
    (u v d1 d2 : C24) (alpha beta : ℝ)
    (hX : Xcᴴ = -Xc) (hZ : Z - Zᴴ = (beta : ℂ) • Xc) :
    star u ⬝ᵥ ((alpha : ℂ) • (Xc *ᵥ d2) + Z *ᵥ v + (1/2 : ℂ) • v) -
      star ((alpha : ℂ) • (Xc *ᵥ d1) + Z *ᵥ u + (1/2 : ℂ) • u) ⬝ᵥ v =
    (alpha : ℂ) * (star d1 ⬝ᵥ (Xc *ᵥ v) + star u ⬝ᵥ (Xc *ᵥ d2)) +
      (beta : ℂ) * (star u ⬝ᵥ (Xc *ᵥ v)) := by
  have hz : star u ⬝ᵥ (Z *ᵥ v) - star (Z *ᵥ u) ⬝ᵥ v =
      (beta : ℂ) * (star u ⬝ᵥ (Xc *ᵥ v)) := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, ← dotProduct_sub,
      ← Matrix.sub_mulVec, hZ, Matrix.smul_mulVec_assoc, dotProduct_smul]
    rfl
  have hx : star (Xc *ᵥ d1) ⬝ᵥ v = -(star d1 ⬝ᵥ (Xc *ᵥ v)) := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, hX, Matrix.neg_mulVec,
      dotProduct_neg]
  simp only [star_add, star_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
    smul_dotProduct, Complex.star_def, Complex.conj_ofReal, map_div₀, map_ofNat,
    map_one, smul_eq_mul]
  rw [hx]
  linear_combination hz

theorem output_as_mulVec (n : ℤ) (g : P) (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) :
    let B := (M h).transpose * C h
    let R := B * (G + a h • L) + (M h).transpose * V0 h - (1/2 : ℝ) • (1 : Mat24)
    let Z : Matrix (Fin 24) (Fin 24) ℂ := fun i j =>
      (R i j : ℂ) + Complex.I * (n : ℂ) * (B i j : ℂ)
    Tn n g h = ((-s h : ℝ) : ℂ) • (lift X *ᵥ heightDeriv g h) +
      Z *ᵥ extend g h + (1/2 : ℂ) • extend g h := by
  intro B R Z
  have hZe : Z *ᵥ extend g h = mv R (extend g h) +
      (Complex.I * (n : ℂ)) • mv B (extend g h) := by
    have hZ : Z = lift R + (Complex.I * (n : ℂ)) • lift B := by ext i j; rfl
    rw [hZ, Matrix.add_mulVec, Matrix.smul_mulVec_assoc,
      CPhysLiteralOutputSquare140.mv_eq_mulVec, CPhysLiteralOutputSquare140.mv_eq_mulVec]
  have hout := CPhysLiteralOutputSquare140.output_split n g h hh0 hh1
  rw [CPhysLiteralOutputSquare140.mv_eq_mulVec X, ← hZe] at hout
  linear_combination hout

theorem current_hasDerivAt
    (n : ℤ) (g1 g2 : P) (hg1 : Dn n g1) (hg2 : Dn n g2)
    (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) :
    HasDerivAt (fun u => (-s u) * (∑ i : Fin 24,
      star (extend g1 u i) * mv X (extend g2 u) i).re)
      (((∑ i : Fin 24, star (extend g1 h i) * Tn n g2 h i) -
         (∑ i : Fin 24, star (Tn n g1 h i) * extend g2 h i)).re) h := by
  have hd1 : DifferentiableAt ℝ (extend g1) h :=
    ((CPhysDomainInteriorSmooth106.domain_extend_contDiffOn_interior n g1 hg1).contDiffAt
      (Ioo_mem_nhds hh0 hh1)).differentiableAt (by exact_mod_cast le_top)
  have hd2 : DifferentiableAt ℝ (extend g2) h :=
    ((CPhysDomainInteriorSmooth106.domain_extend_contDiffOn_interior n g2 hg2).contDiffAt
      (Ioo_mem_nhds hh0 hh1)).differentiableAt (by exact_mod_cast le_top)
  have he1 : ∀ i, HasDerivAt (fun u => extend g1 u i) (heightDeriv g1 h i) h :=
    fun i => (differentiableAt_pi.1 hd1 i).hasDerivAt
  have he2 : ∀ i, HasDerivAt (fun u => extend g2 u i) (heightDeriv g2 h i) h :=
    fun i => (differentiableAt_pi.1 hd2 i).hasDerivAt
  have hmv : ∀ i, HasDerivAt (fun u => mv X (extend g2 u) i)
      (mv X (heightDeriv g2 h) i) h := by
    intro i
    exact HasDerivAt.sum fun k _ => (he2 k).const_mul (X i k : ℂ)
  have hsum : HasDerivAt (fun u => ∑ i : Fin 24,
      star (extend g1 u i) * mv X (extend g2 u) i)
      (∑ i : Fin 24, (star (heightDeriv g1 h i) * mv X (extend g2 h) i +
        star (extend g1 h i) * mv X (heightDeriv g2 h) i)) h :=
    HasDerivAt.sum fun i _ =>
      (CPhysLiteralCurrentDerivative140.star_hasDerivAt (he1 i)).mul (hmv i)
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt h hsum
  simp only [Function.comp_def, Complex.reCLM_apply] at hre
  have hcur := (CPhysCurrentCoefficientDerivative146.s_hasDerivAt h hh0 hh1).neg.mul hre
  let B : Mat24 := (M h).transpose * C h
  let R : Mat24 := B * (G + a h • L) + (M h).transpose * V0 h - (1/2 : ℝ) • (1 : Mat24)
  let Z : Matrix (Fin 24) (Fin 24) ℂ := fun i j =>
    (R i j : ℂ) + Complex.I * (n : ℂ) * (B i j : ℂ)
  have hZ : Z - Zᴴ = ((h / s h : ℝ) : ℂ) • lift X :=
    CPhysOutputHermitianSymmetries134.literal_output_skew_defect n h hh0 hh1
  have ha := jet_identity (lift X) Z (extend g1 h) (extend g2 h)
    (heightDeriv g1 h) (heightDeriv g2 h) (-s h) (h/s h)
    CPhysLiteralOutputSquare140.lift_X_conjTranspose hZ
  have ho1 : Tn n g1 h = ((-s h : ℝ) : ℂ) • (lift X *ᵥ heightDeriv g1 h) +
      Z *ᵥ extend g1 h + (1/2 : ℂ) • extend g1 h := output_as_mulVec n g1 h hh0 hh1
  have ho2 : Tn n g2 h = ((-s h : ℝ) : ℂ) • (lift X *ᵥ heightDeriv g2 h) +
      Z *ᵥ extend g2 h + (1/2 : ℂ) • extend g2 h := output_as_mulVec n g2 h hh0 hh1
  rw [← ho1, ← ho2] at ha
  have har := congrArg Complex.re ha
  simp only [← CPhysLiteralOutputSquare140.mv_eq_mulVec, dotProduct, Pi.star_apply,
    Finset.sum_add_distrib, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at har
  convert hcur using 1
  rw [har]
  simp only [neg_div, neg_neg, Finset.sum_add_distrib, Complex.add_re]
  ring

theorem literal_signed_bilinear_green_window
    (n : ℤ) (g1 g2 : P) (hg1 : Dn n g1) (hg2 : Dn n g2)
    (b c : ℝ) (hb : 0 < b) (hbc : b < c) (hc : c < 1) :
    let J : ℝ → ℝ := fun u =>
      (-(s u)) * (∑ i : Fin 24,
        star (extend g1 u i) * mv X (extend g2 u) i).re;
    let D : ℝ → ℝ := fun u =>
      ((∑ i : Fin 24,
        star (extend g1 u i) * Tn n g2 u i) -
          (∑ i : Fin 24,
            star (Tn n g1 u i) * extend g2 u i)).re;
    (∫ u in b..c, D u) = J c - J b := by
  intro J D
  have hw : Set.Icc b c ⊆ Set.Ioo (0 : ℝ) 1 := by
    intro u hu; exact ⟨hb.trans_le hu.1, hu.2.trans_lt hc⟩
  have hE1 := contDiffOn_pi.1
    (CPhysDomainInteriorSmooth106.domain_extend_contDiffOn_interior n g1 hg1)
  have hE2 := contDiffOn_pi.1
    (CPhysDomainInteriorSmooth106.domain_extend_contDiffOn_interior n g2 hg2)
  have hQ : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => (∑ i : Fin 24,
      star (extend g1 u i) * mv X (extend g2 u) i).re) (Set.Ioo 0 1) := by
    have hmvSmooth : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞)
        (fun u => mv X (extend g2 u) i) (Set.Ioo 0 1) := by
      intro i
      exact ContDiffOn.sum fun k _ =>
        (contDiffOn_const : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun _ : ℝ => (X i k : ℂ)) (Set.Ioo 0 1)).mul (hE2 k)
    have hsum : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => ∑ i : Fin 24,
        star (extend g1 u i) * mv X (extend g2 u) i) (Set.Ioo 0 1) :=
      ContDiffOn.sum (s := Finset.univ) fun i _ =>
      (Complex.conjCLE.contDiff.comp_contDiffOn (hE1 i)).mul
        (hmvSmooth i)
    exact Complex.reCLM.contDiff.comp_contDiffOn hsum
  have hJ : ContDiffOn ℝ (⊤ : ℕ∞) J (Set.Ioo 0 1) :=
    CPhysWindowSmooth145.coefficients.1.neg.mul hQ
  have hjp : ContinuousOn (deriv J) (Set.Ioo 0 1) :=
    hJ.continuousOn_deriv_of_isOpen isOpen_Ioo (by exact_mod_cast le_top)
  have hder : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt J (D u) u :=
    fun u hu => current_hasDerivAt n g1 g2 hg1 hg2 u hu.1 hu.2
  have hint : IntervalIntegrable (deriv J) volume b c :=
    ContinuousOn.intervalIntegrable_of_Icc hbc.le (hjp.mono hw)
  calc
    (∫ u in b..c, D u) = ∫ u in b..c, deriv J u := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le hbc.le] at hu
      exact (hder u (hw hu)).deriv.symm
    _ = J c - J b := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hbc.le
        (hJ.continuousOn.mono hw) _ hint
      intro u hu
      have hu01 : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨hb.trans hu.1, hu.2.trans hc⟩
      exact (hder u hu01).differentiableAt.hasDerivAt
end CPhysSignedBilinearGreenWindow160
