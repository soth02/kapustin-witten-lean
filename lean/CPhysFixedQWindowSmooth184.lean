import CPhysZeroFixedCorrection169Application
import CPhysWindowSmooth145
import CPhysRealZeroDomainInclusion107
set_option autoImplicit false
open scoped BigOperators Matrix
namespace CPhysFixedQWindowSmooth184
open KWCPhys363 CPhysZeroFixedCorrection169Application

theorem polynomial_comp_smooth (P : Polynomial ℝ) (t : ℝ → ℝ)
    (ht : ContDiffOn ℝ (⊤ : ℕ∞) t (Set.Ioo 0 1)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun u => P.eval (t u)) (Set.Ioo 0 1) := by
  simp only [Polynomial.eval_eq_sum_range]
  exact ContDiffOn.sum fun k _ => contDiffOn_const.mul (ht.pow k)

theorem chart_smooth : ContDiffOn ℝ (⊤ : ℕ∞) heightChart (Set.Ioo 0 1) := by
  have hden : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 1 + s u ≠ 0 := by
    intro u _
    have hs : 0 ≤ s u := Real.sqrt_nonneg _
    linarith
  exact contDiffOn_id.div (contDiffOn_const.add CPhysWindowSmooth145.coefficients.1) hden

theorem chart_nonzero (u : ℝ) (hu : u ∈ Set.Ioo (0 : ℝ) 1) : heightChart u ≠ 0 := by
  have hs : 0 ≤ s u := Real.sqrt_nonneg _
  exact div_ne_zero hu.1.ne' (by linarith)

theorem fixedQ_smooth : ∀ i j,
    ContDiffOn ℝ (⊤ : ℕ∞) (fun u => fixedQ u i j) (Set.Ioo 0 1) := by
  have hE : ∀ i j, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun u => ((heightChart u)⁻¹ • evalMatrix (heightChart u)) i j) (Set.Ioo 0 1) := by
    intro i j
    simp only [Matrix.smul_apply, smul_eq_mul, evalMatrix]
    exact (chart_smooth.inv chart_nonzero).mul
      (polynomial_comp_smooth (polynomialMatrix i j) heightChart chart_smooth)
  have hleft : ∀ i j, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun u => (basis * gramInv * ((heightChart u)⁻¹ • evalMatrix (heightChart u))) i j)
      (Set.Ioo 0 1) :=
    CPhysWindowSmooth145.entry_mul (fun _ _ => contDiffOn_const) hE
  have hright : ∀ i j, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun u => (basis * gramInv * ((heightChart u)⁻¹ • evalMatrix (heightChart u)) * gramInv) i j)
      (Set.Ioo 0 1) :=
    CPhysWindowSmooth145.entry_mul hleft (fun _ _ => contDiffOn_const)
  exact CPhysWindowSmooth145.entry_mul hright (fun _ _ => contDiffOn_const)

theorem current_smooth (g : P0) (hg : D0r g) :
    let B : ℝ → Mat24 := fun u => (M u).transpose * C u;
    let R : ℝ → Mat24 := fun u =>
      B u * (G + (a u) • L) + (M u).transpose * V0 u - (1 / 2 : ℝ) • 1;
    let K : ℝ → Mat24 := fun u => (s u) • (X * R u);
    let r : ℝ → R24 := fun u i => (extend (realInclusion g) u i).re;
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun u => ∑ i : Fin 24, r u i * ((K u + fixedQ u).mulVec (r u)) i)
      (Set.Ioo 0 1) := by
  intro B R K r
  have hf := CPhysRealZeroDomainInclusion107.real_zero_domain_to_complex g hg
  have he := CPhysDomainInteriorSmooth106.domain_extend_contDiffOn_interior 0 (realInclusion g) hf
  have hr : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun u => r u i) (Set.Ioo 0 1) := fun i =>
    Complex.reCLM.contDiff.comp_contDiffOn (contDiffOn_pi.1 he i)
  have hK : ∀ i j, ContDiffOn ℝ (⊤ : ℕ∞) (fun u => K u i j) (Set.Ioo 0 1) := by
    intro i j
    simp only [K, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
    exact CPhysWindowSmooth145.coefficients.1.mul
      (ContDiffOn.sum fun k _ => contDiffOn_const.mul (CPhysWindowSmooth145.R_smooth k j))
  simp only [Matrix.mulVec, dotProduct]
  exact ContDiffOn.sum fun i _ => (hr i).mul
    (ContDiffOn.sum fun j _ => ((hK i j).add (fixedQ_smooth i j)).mul (hr j))
end CPhysFixedQWindowSmooth184
