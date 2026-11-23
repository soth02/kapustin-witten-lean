import MeshIntegral332

set_option autoImplicit false
noncomputable section
namespace HRKError335
open MeasureTheory Set HRKFiniteRank314 HRKMesh332

/-- L2 norm square of a class as the integral of its representative. -/
theorem class_norm_sq (R : ℝ) (f : Lp F 2 (mu R)) :
    ‖f‖ ^ 2 = ∫ z, ‖f z‖ ^ 2 ∂mu R := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun z => real_inner_self_eq_norm_sq (f z))

/-- The representative of `pnClass`, stated with `pnClass` itself (unfolded by ascription). -/
theorem pnClass_coeFn (R : ℝ) (N : ℕ) (w : SP → F) :
    (pnClass R N w : SP → F) =ᵐ[mu R] pnField R N w := by
  unfold pnClass
  exact (pnField_memLp R N w).coeFn_toLp

/-- Representative norm identity for the error class. -/
theorem error_class_norm_sq (R : ℝ) (N : ℕ) (w : SP → F)
    (f : Lp F 2 (mu R)) (hrep : (f : SP → F) =ᵐ[mu R] w) :
    ‖f - pnClass R N w‖ ^ 2 =
      ∫ z in KWEnergyRestrict170.Uset R, ‖w z - pnField R N w z‖ ^ 2 := by
  rw [class_norm_sq]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub f (pnClass R N w), hrep,
    pnClass_coeFn R N w] with z hsub hf hp
  simp only [Pi.sub_apply] at hsub
  rw [hsub, hf, hp]

/-- RK-B literal L2 mesh error on the actual witness clauses. -/
theorem rkB_error (R : ℝ) (hR : 0 ≤ R) (N : ℕ) (hN : 1 ≤ N)
    (w : SP → F) (hw : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) w)
    (hc : HasCompactSupport w) (hs : tsupport w ⊆ KWEnergyRestrict170.Uset R)
    (he : KWEnergyRestrict170.h1EnergyOn (KWEnergyRestrict170.Uset R) w ≤ 1)
    (f : Lp F 2 (mu R)) (hrep : (f : SP → F) =ᵐ[mu R] w) :
    ‖f - pnClass R N w‖ ≤ Real.sqrt 3 * (2 * (2 * R + 2) / (N : ℝ)) := by
  have _hc := hc
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by simp)
  have hb := mesh_error_integral R hR N hN w hw1 hs he
  rw [← error_class_norm_sq R N w f hrep] at hb
  have hsqrt : (Real.sqrt 3 * ell R N) ^ 2 = 3 * ell R N ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hpos := mul_nonneg (Real.sqrt_nonneg 3) (ell_pos R hR N hN).le
  have hbound : ‖f - pnClass R N w‖ ≤ Real.sqrt 3 * ell R N := by
    nlinarith [norm_nonneg (f - pnClass R N w)]
  simpa only [ell, L] using hbound

/-- Application to every member of the literal Rellich family. -/
theorem rkB_error_family (R : ℝ) (hR : 0 ≤ R) (N : ℕ) (hN : 1 ≤ N)
    (f : Lp F 2 (mu R)) (hf : f ∈ KWEnergyRestrict170.rkFamily R) :
    ∃ w : SP → F, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) w ∧ HasCompactSupport w ∧
      tsupport w ⊆ KWEnergyRestrict170.Uset R ∧
      KWEnergyRestrict170.h1EnergyOn (KWEnergyRestrict170.Uset R) w ≤ 1 ∧
      (f : SP → F) =ᵐ[mu R] w ∧
      ‖f - pnClass R N w‖ ≤ Real.sqrt 3 * (2 * (2 * R + 2) / (N : ℝ)) := by
  obtain ⟨w, hw, hc, hs, he, hrep⟩ := hf
  exact ⟨w, hw, hc, hs, he, hrep, rkB_error R hR N hN w hw hc hs he f hrep⟩

end HRKError335
