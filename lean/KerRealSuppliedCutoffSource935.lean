import KerRealE1SymbolBridge924
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Algebra.Support
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ContDiff
namespace KerRealSuppliedCutoffSource935

abbrev Z := KerRealE1SymbolBridge924.Z
abbrev E := KerRealE1SymbolBridge924.E
noncomputable def ball (R : ℝ) : Set Z :=
  {z | 0 < R ∧ (∑ j : Fin 3, (z j)^2) < R^2}
noncomputable def localized (chi : Z → ℝ) (F : Z → E) : Z → E :=
  fun z => chi z • F z
noncomputable def source (chi : Z → ℝ) (F : Z → E) : Z → E :=
  KerRealE1SymbolBridge924.principal (localized chi F)

open scoped Topology
open KerRealE1SymbolBridge924

theorem ball_open (R : ℝ) : IsOpen (ball R) := by
  unfold ball
  exact isOpen_const.inter (isOpen_lt (continuous_finset_sum _ fun j _ =>
    (continuous_apply j).pow 2) continuous_const)

theorem ball_subset (R : ℝ) (hR : R = 1 ∨ R = (3/4 : ℝ)) :
    ball R ⊆ ball 1 := by
  intro z hz
  rcases hR with rfl | rfl
  · exact hz
  · rcases hz with ⟨_, hz⟩
    constructor
    · norm_num
    · norm_num at hz ⊢
      linarith

theorem line_deriv (F : Z → E) (z : Z) (j : Fin 3)
    (hF : DifferentiableAt ℝ F z) :
    HasDerivAt (fun s => F (Function.update z j s))
      (fderiv ℝ F z (Pi.single j 1)) (z j) := by
  have hf : HasFDerivAt F (fderiv ℝ F z) (Function.update z j (z j)) := by
    simpa only [Function.update_eq_self] using hF.hasFDerivAt
  have h := hf.comp_hasDerivAt (z j) (hasDerivAt_update z j (z j))
  simpa only [Function.update_eq_self] using h

theorem dvec_of_line (F : Z → E) (z : Z) (j : Fin 3) (v : E)
    (hv : HasDerivAt (fun s => F (Function.update z j s)) v (z j)) :
    dvec F z j = v := by
  ext k
  exact ((EuclideanSpace.proj k).hasFDerivAt.comp_hasDerivAt (z j) hv).deriv

theorem dvec_eq_fderiv (F : Z → E) (z : Z) (j : Fin 3)
    (hF : DifferentiableAt ℝ F z) :
    dvec F z j = fderiv ℝ F z (Pi.single j 1) :=
  dvec_of_line F z j _ (line_deriv F z j hF)

theorem principal_smooth (G : Z → E) (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (principal G) := by
  have hd (j : Fin 3) : ContDiff ℝ ∞ (fun z => dvec G z j) := by
    have he : (fun z => dvec G z j) =
        (fun z => fderiv ℝ G z (Pi.single j 1)) := by
      funext z
      exact dvec_eq_fderiv G z j (hG.differentiable (by simp)).differentiableAt
    rw [he]
    exact (hG.fderiv_right (by simp)).clm_apply contDiff_const
  have he : principal G = fun z => ∑ j : Fin 3,
      Matrix.toEuclideanLin (KerRealE1Clifford922.A j) (dvec G z j) :=
    funext (principal_bridge G)
  rw [he]
  apply ContDiff.sum
  intro j _
  exact (Matrix.toEuclideanLin (KerRealE1Clifford922.A j)).toContinuousLinearMap.contDiff.comp (hd j)

theorem principal_zero_near (G : Z → E) (z : Z)
    (hz : G =ᶠ[𝓝 z] 0) : principal G z = 0 := by
  have hd (j : Fin 3) : dvec G z j = 0 := by
    apply dvec_of_line
    apply (hasDerivAt_const (z j) (0 : E)).congr_of_eventuallyEq
    have ht : ContinuousAt (Function.update z j) (z j) :=
      (hasDerivAt_update z j (z j)).continuousAt
    have ht' : Filter.Tendsto (Function.update z j) (𝓝 (z j)) (𝓝 z) := by
      simpa only [Function.update_eq_self] using ht.tendsto
    have he := hz.comp_tendsto ht'
    exact he
  rw [principal_bridge]
  simp only [hd, map_zero, Finset.sum_const_zero]

theorem principal_product (chi : Z → ℝ) (F : Z → E) (z : Z)
    (hc : DifferentiableAt ℝ chi z) (hF : DifferentiableAt ℝ F z) :
    principal (localized chi F) z =
      symbol (fun j => coordDeriv chi z j) (F z) + chi z • principal F z := by
  have hp (j : Fin 3) : dvec (localized chi F) z j =
      coordDeriv chi z j • F z + chi z • dvec F z j := by
    have hf : HasFDerivAt chi (fderiv ℝ chi z) (Function.update z j (z j)) := by
      simpa only [Function.update_eq_self] using hc.hasFDerivAt
    have hc' := hf.comp_hasDerivAt (z j) (hasDerivAt_update z j (z j))
    simp only [Function.update_eq_self] at hc'
    have hcd : coordDeriv chi z j = fderiv ℝ chi z (Pi.single j 1) := hc'.deriv
    rw [dvec_eq_fderiv F z j hF, hcd]
    apply dvec_of_line
    simpa only [localized, Function.comp_apply, Function.update_eq_self, add_comm] using hc'.smul (line_deriv F z j hF)
  rw [principal_bridge, principal_bridge]
  simp only [hp, map_add, map_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
  congr 1
  ext k
  simp [symbol, symbolMatrix, Matrix.toEuclideanLin_apply, Matrix.mulVec,
    dotProduct, Finset.sum_mul, Finset.mul_sum, Finset.sum_comm, mul_assoc]

theorem localized_smooth (R : ℝ) (hR : R = 1 ∨ R = (3/4 : ℝ))
    (chi : Z → ℝ) (F : Z → E) (hc : ContDiff ℝ ∞ chi)
    (hs : tsupport chi ⊆ ball R) (hF : ContDiffOn ℝ ∞ F (ball 1)) :
    ContDiff ℝ ∞ (localized chi F) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ tsupport chi
  · exact hc.contDiffAt.smul (hF.contDiffAt ((ball_open 1).mem_nhds
      (ball_subset R hR (hs hz))))
  · apply (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq
    filter_upwards [not_mem_tsupport_iff_eventuallyEq.mp hz] with q hq
    simp only [localized, hq, Pi.zero_apply, zero_smul]

theorem source_support (chi : Z → ℝ) (F : Z → E) :
    tsupport (source chi F) ⊆ tsupport chi := by
  classical
  apply closure_minimal _ (isClosed_tsupport chi)
  intro z hz
  by_contra hn
  have he : localized chi F =ᶠ[𝓝 z] 0 := by
    filter_upwards [not_mem_tsupport_iff_eventuallyEq.mp hn] with q hq
    simp only [localized, hq, Pi.zero_apply, zero_smul]
  exact hz (principal_zero_near (localized chi F) z he)


theorem supplied_cutoff_source
    (R : ℝ) (hR : R = 1 ∨ R = (3/4 : ℝ))
    (chi : Z → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hchi : ContDiff ℝ ∞ chi) (hcompact : HasCompactSupport chi)
    (hrange : ∀ z : Z, 0 ≤ chi z ∧ chi z ≤ 1)
    (hsupport : tsupport chi ⊆ ball R)
    (hgradient : ∀ z : Z,
      Real.sqrt (∑ j : Fin 3, (KerRealE1SymbolBridge924.coordDeriv chi z j)^2) ≤ M)
    (F : Z → E) (V : Z → (E →L[ℝ] E)) (K : ℝ) (hK : 0 ≤ K)
    (hF : ContDiffOn ℝ ∞ F (ball 1))
    (hV : AEStronglyMeasurable V (volume.restrict (ball 1)))
    (hF2 : IntegrableOn (fun z => ‖F z‖^2) (ball 1) volume)
    (hsystem : ∀ z ∈ ball 1, ‖V z‖ ≤ K ∧
      KerRealE1SymbolBridge924.principal F z + (V z) (F z) = 0) :
    ContDiff ℝ ∞ (localized chi F) ∧
    HasCompactSupport (localized chi F) ∧
    ContDiff ℝ ∞ (source chi F) ∧
    tsupport (source chi F) ⊆ tsupport chi ∧
    (∀ z ∈ ball R,
      source chi F z =
        KerRealE1SymbolBridge924.symbol
          (fun j => KerRealE1SymbolBridge924.coordDeriv chi z j) (F z) -
        chi z • (V z) (F z) ∧
      ‖source chi F z‖ ≤ (M + K) * ‖F z‖) ∧
    (∀ z : Z, z ∉ ball R → source chi F z = 0) := by
  have hG := localized_smooth R hR chi F hchi hsupport hF
  refine ⟨hG, ?_, principal_smooth _ hG, source_support chi F, ?_, ?_⟩
  · exact hcompact.smul_right
  · intro z hz
    have hz1 := ball_subset R hR hz
    have hFz := hF.contDiffAt ((ball_open 1).mem_nhds hz1)
    have he := principal_product chi F z
      (hchi.differentiable (by simp)).differentiableAt
      (hFz.differentiableAt (by simp))
    have hs := (hsystem z hz1).2
    have hid : source chi F z =
        symbol (fun j => coordDeriv chi z j) (F z) - chi z • (V z) (F z) := by
      change principal (localized chi F) z = _
      rw [he, eq_neg_of_add_eq_zero_left hs, smul_neg, sub_eq_add_neg]
    refine ⟨hid, ?_⟩
    rw [hid]
    calc
      _ ≤ ‖symbol (fun j => coordDeriv chi z j) (F z)‖ + ‖chi z • (V z) (F z)‖ := norm_sub_le _ _
      _ ≤ M * ‖F z‖ + K * ‖F z‖ := by
        apply add_le_add
        · rw [symbol_norm]
          exact mul_le_mul_of_nonneg_right (hgradient z) (norm_nonneg _)
        · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hrange z).1]
          calc
            _ ≤ 1 * ‖(V z) (F z)‖ := mul_le_mul_of_nonneg_right (hrange z).2 (norm_nonneg _)
            _ ≤ K * ‖F z‖ := by
              rw [one_mul]
              exact ((V z).le_opNorm (F z)).trans
                (mul_le_mul_of_nonneg_right (hsystem z hz1).1 (norm_nonneg _))
      _ = _ := by ring
  · intro z hz
    have hn : z ∉ tsupport (source chi F) := fun hm =>
      hz (hsupport (source_support chi F hm))
    exact (not_mem_tsupport_iff_eventuallyEq.mp hn).self_of_nhds

end KerRealSuppliedCutoffSource935
