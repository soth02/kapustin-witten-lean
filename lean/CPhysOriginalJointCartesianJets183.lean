import CPhysOriginalRadialCartesianDilation167
import CPhysOriginalRadialCartesianWitness167
import CPhysOriginalRadialDerivativeDomain167
import CPhysCartesianFourierAverage066
import Mathlib.Analysis.Normed.Group.Bounded

set_option autoImplicit false
open scoped BigOperators ContDiff
open KWCPhys363
namespace CPhysOriginalJointCartesianJets183

/-- Joint exponential dilation and its specified Euler witness, on all Cartesian space. -/
theorem joint_dilation_euler_contDiff
    (F : Cartesian → C24) (hF : ContDiff ℝ (∞ : WithTop ℕ∞) F) :
    ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun tx : ℝ × Cartesian => Real.exp (tx.1 / 2) • F (Real.exp tx.1 • tx.2)) ∧
    ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun tx : ℝ × Cartesian => Real.exp (tx.1 / 2) •
        ((1 / 2 : ℝ) • F (Real.exp tx.1 • tx.2) +
          fderiv ℝ F (Real.exp tx.1 • tx.2) (Real.exp tx.1 • tx.2))) := by
  have hdil : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun tx : ℝ × Cartesian => Real.exp tx.1 • tx.2) :=
    contDiff_fst.exp.smul contDiff_snd
  have hb : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun tx : ℝ × Cartesian => Real.exp (tx.1 / 2)) :=
    (contDiff_fst.div_const 2).exp
  have hD : ContDiff ℝ (∞ : WithTop ℕ∞) (fderiv ℝ F) :=
    hF.fderiv_right (by simp)
  exact ⟨hb.smul (hF.comp hdil), hb.smul
    ((contDiff_const.smul (hF.comp hdil)).add ((hD.comp hdil).clm_apply hdil))⟩

theorem original_joint_cartesian_contDiff_one
    (v : KWA3StaticSlices.SliceCorrection)
    (hv : KWA3SliceCore.SliceCore v) (n : ℤ) :
    ContDiff ℝ (1 : WithTop ℕ∞)
      (fun tx : ℝ × Cartesian => CPhysOriginalFourierDomain069.average v n tx.1 tx.2) ∧
    ContDiff ℝ (1 : WithTop ℕ∞)
      (fun tx : ℝ × Cartesian => CPhysOriginalRadialDerivativeDomain167.radialWitness v n tx.1 tx.2) := by
  let F0 : Cartesian → C24 := CPhysOriginalFourierDomain069.average v n 0
  have hF0 : ContDiff ℝ (∞ : WithTop ℕ∞) F0 :=
    CPhysCartesianFourierAverage066.fourier_average_contDiff v hv n 0
  obtain ⟨hA, hE⟩ := joint_dilation_euler_contDiff F0 hF0
  have hfun : (fun tx : ℝ × Cartesian =>
      CPhysOriginalFourierDomain069.average v n tx.1 tx.2) =
      (fun tx : ℝ × Cartesian => Real.exp (tx.1 / 2) • F0 (Real.exp tx.1 • tx.2)) := by
    funext tx
    exact CPhysOriginalRadialCartesianDilation167.original_average_dilation v n tx.1 tx.2
  constructor
  · rw [hfun]
    exact hA.of_le (by simp)
  · exact hE.of_le (by simp)

/-- The partial spatial derivative is jointly continuous in operator norm.
This uses joint C1, rather than separate smoothness of the time slices. -/
theorem spatial_fderiv_continuous (F : ℝ × Cartesian → C24)
    (hF : ContDiff ℝ (1 : WithTop ℕ∞) F) :
    Continuous (fun tx : ℝ × Cartesian => fderiv ℝ (fun x => F (tx.1, x)) tx.2) := by
  have haux : ContDiff ℝ (1 : WithTop ℕ∞)
      (Function.uncurry (fun tx : ℝ × Cartesian => fun x : Cartesian => F (tx.1, x))) :=
    hF.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  exact Continuous.fderiv haux continuous_snd (by simp)

/-- The meridian remains continuous at its pole; no derivative of sqrt is used. -/
theorem meridian_continuous : Continuous (fun h : ℝ => (![s h, 0, h] : Cartesian)) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [s, p] <;> fun_prop

/-- A continuous map has one nonnegative bound on the whole closed cylinder.
The set is compact even when it is empty; no selected point is needed. -/
theorem compact_cylinder_norm_bound {E : Type*} [NormedAddCommGroup E]
    (F : ℝ × ℝ → E) (hF : Continuous F) (lo hi δ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc lo hi, ∀ h ∈ Set.Icc δ 1, ‖F (t, h)‖ ≤ C := by
  have hK : IsCompact (Set.Icc lo hi ×ˢ Set.Icc δ 1) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := (hK.image hF).isBounded.exists_norm_le
  refine ⟨max 0 C, le_max_left _ _, ?_⟩
  intro t ht h hh
  exact (hC (F (t, h)) (Set.mem_image_of_mem F ⟨ht, hh⟩)).trans (le_max_right _ _)

theorem common_compact_jet_bound
    (F G : ℝ → Cartesian → C24)
    (hF : ContDiff ℝ (1 : WithTop ℕ∞) (Function.uncurry F))
    (hG : ContDiff ℝ (1 : WithTop ℕ∞) (Function.uncurry G))
    (lo hi δ : ℝ) :
    ∃ K0 K1 : ℝ, 0 ≤ K0 ∧ 0 ≤ K1 ∧
      ∀ t ∈ Set.Icc lo hi, ∀ h ∈ Set.Icc δ 1,
        let x : Cartesian := ![s h, 0, h];
        ‖F t x‖ ≤ K0 ∧ ‖G t x‖ ≤ K0 ∧
        ‖fderiv ℝ (F t) x‖ ≤ K1 ∧ ‖fderiv ℝ (G t) x‖ ≤ K1 := by
  let γ : ℝ × ℝ → ℝ × Cartesian := fun th => (th.1, ![s th.2, 0, th.2])
  have hγ : Continuous γ := continuous_fst.prodMk (meridian_continuous.comp continuous_snd)
  obtain ⟨A0, hA0, hAb⟩ := compact_cylinder_norm_bound
    (fun th => F th.1 (![s th.2, 0, th.2]))
    (hF.continuous.comp hγ) lo hi δ
  obtain ⟨E0, hE0, hEb⟩ := compact_cylinder_norm_bound
    (fun th => G th.1 (![s th.2, 0, th.2]))
    (hG.continuous.comp hγ) lo hi δ
  obtain ⟨A1, hA1, hAdb⟩ := compact_cylinder_norm_bound
    (fun th => fderiv ℝ (F th.1) (![s th.2, 0, th.2]))
    ((spatial_fderiv_continuous _ hF).comp hγ) lo hi δ
  obtain ⟨E1, hE1, hEdb⟩ := compact_cylinder_norm_bound
    (fun th => fderiv ℝ (G th.1) (![s th.2, 0, th.2]))
    ((spatial_fderiv_continuous _ hG).comp hγ) lo hi δ
  refine ⟨max A0 E0, max A1 E1, hA0.trans (le_max_left _ _),
    hA1.trans (le_max_left _ _), ?_⟩
  intro t ht h hh
  exact ⟨(hAb t ht h hh).trans (le_max_left _ _),
    (hEb t ht h hh).trans (le_max_right _ _),
    (hAdb t ht h hh).trans (le_max_left _ _),
    (hEdb t ht h hh).trans (le_max_right _ _)⟩

theorem original_common_compact_cartesian_jet_bound
    (v : KWA3StaticSlices.SliceCorrection)
    (hv : KWA3SliceCore.SliceCore v) (n : ℤ)
    (lo hi δ : ℝ) (hlo : lo < hi) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ K0 K1 : ℝ, 0 ≤ K0 ∧ 0 ≤ K1 ∧
      ∀ t ∈ Set.Icc lo hi, ∀ h ∈ Set.Icc δ 1,
        let x : Cartesian := ![s h, 0, h];
        ‖CPhysOriginalFourierDomain069.average v n t x‖ ≤ K0 ∧
        ‖CPhysOriginalRadialDerivativeDomain167.radialWitness v n t x‖ ≤ K0 ∧
        ‖fderiv ℝ (CPhysOriginalFourierDomain069.average v n t) x‖ ≤ K1 ∧
        ‖fderiv ℝ (CPhysOriginalRadialDerivativeDomain167.radialWitness v n t) x‖ ≤ K1 := by
  obtain ⟨hA, hE⟩ := original_joint_cartesian_contDiff_one v hv n
  exact common_compact_jet_bound (CPhysOriginalFourierDomain069.average v n)
    (CPhysOriginalRadialDerivativeDomain167.radialWitness v n) hA hE lo hi δ

end CPhysOriginalJointCartesianJets183
