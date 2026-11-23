import KerRealE1SymbolBridge924
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pi

set_option autoImplicit false
noncomputable section
namespace KerRealSmoothTestComposition927
open KerRealE1SymbolBridge924
open scoped ContDiff Matrix

noncomputable def formalAdjoint (F : Z → E) (z : Z) : E :=
  - ∑ j : Fin 3, Matrix.toEuclideanLin ((KerRealE1Clifford922.A j).transpose)
      (dvec F z j)

noncomputable def laplacian (F : Z → E) (z : Z) : E :=
  ∑ j : Fin 3, dvec (fun q => dvec F q j) z j

/-- The literal componentwise coordinate derivative is a directional Fréchet derivative. -/
theorem dvec_of_hasFDerivAt {F : Z → E} {F' : Z →L[ℝ] E} {z : Z}
    (hF : HasFDerivAt F F' z) (j : Fin 3) :
    dvec F z j = F' (Pi.single j 1) := by
  ext k
  change deriv (fun s => F (Function.update z j s) k) (z j) = (F' (Pi.single j 1)) k
  have hp := (EuclideanSpace.proj k : E →L[ℝ] ℝ).hasFDerivAt.comp z hF
  have hl := hp.comp_hasDerivAt_of_eq (z j) (hasDerivAt_update z j (z j))
    (by simp)
  exact hl.deriv

theorem dvec_eq_fderiv {F : Z → E} (hF : Differentiable ℝ F) (z : Z) (j : Fin 3) :
    dvec F z j = fderiv ℝ F z (Pi.single j 1) :=
  dvec_of_hasFDerivAt (hF z).hasFDerivAt j

theorem contDiff_dvec {F : Z → E} (hF : ContDiff ℝ (∞ : WithTop ℕ∞) F)
    (j : Fin 3) : ContDiff ℝ (∞ : WithTop ℕ∞) (fun q => dvec F q j) := by
  have he : (fun q => dvec F q j) = (fun q => fderiv ℝ F q (Pi.single j 1)) :=
    funext (fun q => dvec_eq_fderiv (hF.differentiable (by simp)) q j)
  rw [he]
  exact (hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem dvec_dvec_eq {F : Z → E} (hF : ContDiff ℝ (∞ : WithTop ℕ∞) F)
    (z : Z) (i j : Fin 3) :
    dvec (fun q => dvec F q j) z i =
      fderiv ℝ (fderiv ℝ F) z (Pi.single i 1) (Pi.single j 1) := by
  have he : (fun q => dvec F q j) = (fun q => fderiv ℝ F q (Pi.single j 1)) :=
    funext (fun q => dvec_eq_fderiv (hF.differentiable (by simp)) q j)
  rw [he]
  have hd := ((hF.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z).hasFDerivAt
  have ha := hd.clm_apply (hasFDerivAt_const (Pi.single j (1 : ℝ)) z)
  simpa using dvec_of_hasFDerivAt ha i

theorem dvec_comm {F : Z → E} (hF : ContDiff ℝ (∞ : WithTop ℕ∞) F)
    (z : Z) (i j : Fin 3) :
    dvec (fun q => dvec F q j) z i = dvec (fun q => dvec F q i) z j := by
  rw [dvec_dvec_eq hF, dvec_dvec_eq hF]
  exact (hF.contDiffAt.isSymmSndFDerivAt (by
    simp only [minSmoothness_of_isRCLikeNormedField]
    change ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
    exact WithTop.coe_le_coe.mpr le_top)).eq _ _

theorem dvec_principal {F : Z → E} (hF : ContDiff ℝ (∞ : WithTop ℕ∞) F)
    (z : Z) (i : Fin 3) :
    dvec (principal F) z i = ∑ j : Fin 3,
      Matrix.toEuclideanLin (KerRealE1Clifford922.A j)
        (dvec (fun q => dvec F q j) z i) := by
  let C (j : Fin 3) : E →L[ℝ] E :=
    (Matrix.toEuclideanLin (KerRealE1Clifford922.A j)).toContinuousLinearMap
  have he : principal F = (fun q => ∑ j : Fin 3, C j (dvec F q j)) :=
    funext (principal_bridge F)
  have hd (j : Fin 3) := ((contDiff_dvec hF j).differentiable (by simp) z).hasFDerivAt
  have hs := HasFDerivAt.sum (u := Finset.univ)
    (fun j _ => (C j).hasFDerivAt.comp z (hd j))
  simp only [Function.comp_apply] at hs
  rw [he, dvec_of_hasFDerivAt hs]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply]
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (C j) (dvec_of_hasFDerivAt (hd j) i).symm

theorem matrix_action_mul (M N : KerRealE1Clifford922.Mat) (v : E) :
    Matrix.toEuclideanLin (M * N) v =
      Matrix.toEuclideanLin M (Matrix.toEuclideanLin N v) := by
  ext k
  change ((M * N) *ᵥ (fun r => v r)) k = (M *ᵥ (N *ᵥ (fun r => v r))) k
  rw [Matrix.mulVec_mulVec]

theorem clifford_action (i j : Fin 3) (v : E) :
    Matrix.toEuclideanLin ((KerRealE1Clifford922.A i).transpose)
        (Matrix.toEuclideanLin (KerRealE1Clifford922.A j) v) +
    Matrix.toEuclideanLin ((KerRealE1Clifford922.A j).transpose)
        (Matrix.toEuclideanLin (KerRealE1Clifford922.A i) v) =
      if i = j then (2 : ℝ) • v else 0 := by
  rw [← matrix_action_mul, ← matrix_action_mul, ← LinearMap.add_apply, ← map_add]
  rw [KerRealE1Clifford922.clifford_left]
  split_ifs <;> simp [Matrix.toEuclideanLin_apply, Matrix.one_mulVec]

theorem clifford_diagonal (i : Fin 3) (v : E) :
    Matrix.toEuclideanLin ((KerRealE1Clifford922.A i).transpose)
      (Matrix.toEuclideanLin (KerRealE1Clifford922.A i) v) = v := by
  have h := clifford_action i i v
  simp only [ite_true] at h
  ext k
  have hk := congrArg (fun w : E => w k) h
  change _ + _ = (2 : ℝ) * v k at hk
  linarith

/-- Only the symmetric second jet is used by the finite contraction. -/
theorem clifford_contract (H : Fin 3 → Fin 3 → E)
    (hH : ∀ i j, H i j = H j i) :
    (∑ i : Fin 3, ∑ j : Fin 3,
      Matrix.toEuclideanLin ((KerRealE1Clifford922.A i).transpose)
        (Matrix.toEuclideanLin (KerRealE1Clifford922.A j) (H i j))) =
      ∑ i : Fin 3, H i i := by
  have h01 := clifford_action 0 1 (H 0 1)
  have h02 := clifford_action 0 2 (H 0 2)
  have h12 := clifford_action 1 2 (H 1 2)
  norm_num at h01 h02 h12
  simp only [Fin.sum_univ_three, clifford_diagonal]
  rw [hH 1 0, hH 2 0, hH 2 1]
  ext k
  have hk01 := congrArg (fun w : E => w k) h01
  have hk02 := congrArg (fun w : E => w k) h02
  have hk12 := congrArg (fun w : E => w k) h12
  change _ + _ = (0 : ℝ) at hk01 hk02 hk12
  simp only [PiLp.add_apply]
  linear_combination hk01 + hk02 + hk12

theorem formalAdjoint_principal (F : Z → E)
    (hF : ContDiff ℝ (∞ : WithTop ℕ∞) F) (z : Z) :
    formalAdjoint (principal F) z = - laplacian F z := by
  unfold formalAdjoint laplacian
  simp_rw [dvec_principal hF, map_sum]
  congr 1
  exact clifford_contract (fun i j => dvec (fun q => dvec F q j) z i)
    (fun i j => dvec_comm hF z i j)

end KerRealSmoothTestComposition927
