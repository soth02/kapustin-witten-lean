import KerRealFirstTestIntegrability945
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ContDiff
namespace KerRealFirstTestEquality948
abbrev Z := KerRealE1SymbolBridge924.Z
abbrev P := Fin 2 → ℝ
open KerRealPuncturedKernel933 KerRealE1SymbolBridge924

theorem newtonian_mul_test_integrable (phi : Z → ℝ)
    (hphi : ContDiff ℝ (∞ : WithTop ℕ∞) phi) (hc : HasCompactSupport phi) :
    Integrable (fun t : Z => newtonian t * phi t) (volume : Measure Z) := by
  have hn := KerRealNewtonianLocalIntegrability942.newtonian_integrableOn_compact
    (tsupport phi) hc
  apply (integrableOn_iff_integrable_of_support_subset (s := tsupport phi) ?_).mp
    (hn.mul_continuousOn hphi.continuous.continuousOn hc)
  intro t ht
  by_contra h
  have hz : phi t = 0 := by
    by_contra hp
    exact h (subset_tsupport phi hp)
  exact ht (by simp only [hz, mul_zero])

theorem newtonian_update_hasDerivAt (t : Z) (ht : t ≠ 0) (j : Fin 3) :
    HasDerivAt (fun s => newtonian (Function.update t j s)) (-kappa t j) (t j) := by
  have hs := radiusSq_update_deriv t j
  have hr := hs.sqrt (by simpa using ne_of_gt (radiusSq_pos t ht))
  have hd := (hr.const_mul (4 * Real.pi)).inv
    (by simpa [radius] using
      mul_ne_zero (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0)
        (ne_of_gt Real.pi_pos)) (ne_of_gt (radius_pos t ht)))
  have hh : DifferentiableAt ℝ (fun s => newtonian (Function.update t j s)) (t j) :=
    hd.differentiableAt
  have he : deriv (fun s => newtonian (Function.update t j s)) (t j) = -kappa t j :=
    coordDeriv_newtonian t ht j
  rw [← he]
  exact hh.hasDerivAt

theorem insert_ne_zero (j : Fin 3) (p : P) (hp : p ≠ 0) (s : ℝ) :
    j.insertNth s p ≠ (0 : Z) := by
  intro h
  apply hp
  funext i
  have hi := congrFun h (j.succAbove i)
  simpa using hi

theorem slice_newtonian_hasDerivAt (j : Fin 3) (p : P) (hp : p ≠ 0) (s : ℝ) :
    HasDerivAt (fun x => newtonian (j.insertNth x p))
      (-kappa (j.insertNth s p) j) s := by
  have h := newtonian_update_hasDerivAt (j.insertNth s p) (insert_ne_zero j p hp s) j
  simpa only [Fin.update_insertNth, Fin.insertNth_apply_same] using h

theorem slice_test_hasDerivAt (j : Fin 3) (phi : Z → ℝ)
    (hphi : ContDiff ℝ (∞ : WithTop ℕ∞) phi) (p : P) (s : ℝ) :
    HasDerivAt (fun x => phi (j.insertNth x p))
      (coordDeriv phi (j.insertNth s p) j) s := by
  have hf := (hphi.differentiable (by simp) (j.insertNth s p)).hasFDerivAt
  have h := hf.comp_hasDerivAt_of_eq s (hasDerivAt_update (j.insertNth s p) j s)
    (by simp)
  have he := KerRealFirstTestIntegrability945.coordDeriv_eq_fderiv phi hphi
    (j.insertNth s p) j
  rw [he]
  simpa only [Function.comp_def, Fin.update_insertNth] using h

theorem newtonian_first_test_equality
    (j : Fin 3) (phi : Z → ℝ)
    (hphi : ContDiff ℝ (∞ : WithTop ℕ∞) phi) (hc : HasCompactSupport phi) :
    (∫ t : Z, kappa t j * phi t ∂(volume : Measure Z)) =
      ∫ t : Z, newtonian t * coordDeriv phi t j ∂(volume : Measure Z) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) j
  have hm : MeasurePreserving e.symm (volume : Measure (ℝ × P)) (volume : Measure Z) :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) j).symm
  obtain ⟨hk, hd⟩ := KerRealFirstTestIntegrability945.newtonian_first_test_integrable
    j phi hphi hc
  have hn := newtonian_mul_test_integrable phi hphi hc
  have hk' : Integrable (fun q : ℝ × P => kappa (j.insertNth q.1 q.2) j *
      phi (j.insertNth q.1 q.2)) volume :=
    (hm.integrable_comp_emb e.symm.measurableEmbedding).mpr hk
  have hd' : Integrable (fun q : ℝ × P => newtonian (j.insertNth q.1 q.2) *
      coordDeriv phi (j.insertNth q.1 q.2) j) volume :=
    (hm.integrable_comp_emb e.symm.measurableEmbedding).mpr hd
  have hn' : Integrable (fun q : ℝ × P => newtonian (j.insertNth q.1 q.2) *
      phi (j.insertNth q.1 q.2)) volume :=
    (hm.integrable_comp_emb e.symm.measurableEmbedding).mpr hn
  have hpn : ∀ᵐ p : P ∂volume, p ≠ 0 := by
    simpa only [Set.mem_singleton_iff] using
      (Set.countable_singleton (0 : P)).ae_not_mem (volume : Measure P)
  have heq : ∀ᵐ p : P ∂volume,
      (∫ s : ℝ, kappa (j.insertNth s p) j * phi (j.insertNth s p)) =
        ∫ s : ℝ, newtonian (j.insertNth s p) * coordDeriv phi (j.insertNth s p) j := by
    filter_upwards [hk'.prod_left_ae, hd'.prod_left_ae, hn'.prod_left_ae,
      hpn] with p hkp hdp hnp hp
    have hi := integral_bilinear_hasDerivAt_right_eq_neg_left_of_integrable
      (L := ContinuousLinearMap.mul ℝ ℝ)
      (slice_newtonian_hasDerivAt j p hp) (slice_test_hasDerivAt j phi hphi p)
      hdp (by simpa only [ContinuousLinearMap.mul_apply', neg_mul, Pi.neg_apply] using hkp.neg) hnp
    simpa only [ContinuousLinearMap.mul_apply', neg_mul, integral_neg, neg_neg] using hi.symm
  calc
    _ = ∫ q : ℝ × P, kappa (j.insertNth q.1 q.2) j * phi (j.insertNth q.1 q.2) :=
      (hm.integral_comp e.symm.measurableEmbedding _).symm
    _ = ∫ p : P, ∫ s : ℝ, kappa (j.insertNth s p) j * phi (j.insertNth s p) :=
      integral_prod_symm _ hk'
    _ = ∫ p : P, ∫ s : ℝ, newtonian (j.insertNth s p) *
        coordDeriv phi (j.insertNth s p) j := integral_congr_ae heq
    _ = ∫ q : ℝ × P, newtonian (j.insertNth q.1 q.2) *
        coordDeriv phi (j.insertNth q.1 q.2) j := (integral_prod_symm _ hd').symm
    _ = _ := hm.integral_comp e.symm.measurableEmbedding
      (fun t : Z => newtonian t * coordDeriv phi t j)

end KerRealFirstTestEquality948
