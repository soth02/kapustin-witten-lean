import CPhysFixedQWindowSmooth184
import CPhysRealZeroMatrixMultiplier165
import CPhysZeroFixedCorrection169Application
import CPhysWindowSmooth145
import CPhysDomainAnDensityContinuity115
import CPhysDomainBnDensityContinuity119
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
set_option autoImplicit false
open MeasureTheory
open scoped BigOperators Matrix
namespace CPhysRealZeroFixedMultiplierWindow184
open KWCPhys363
theorem literal_fixed_multiplier_window
    (g : P0) (hg : D0r g)
    (b c : ℝ) (hb : 0 < b) (hbc : b < c) (hc : c < 1) :
    let ε : ℝ := 1 / 100;
    let B : ℝ → Mat24 := fun u => (M u).transpose * C u;
    let R : ℝ → Mat24 := fun u =>
      B u * (G + (a u) • L) + (M u).transpose * V0 u - (1 / 2 : ℝ) • 1;
    let K : ℝ → Mat24 := fun u => (s u) • (X * R u);
    let Kp : ℝ → Mat24 := fun u i j => deriv (fun v => K v i j) u;
    let Qcorr : ℝ → Mat24 := CPhysZeroFixedCorrection169Application.fixedQ;
    let Qp : ℝ → Mat24 := fun u i j => deriv (fun v => Qcorr v i j) u;
    let V : ℝ → Mat24 := fun u =>
      (1 / 4 + 1 / u ^ 2 : ℝ) • (1 : Mat24) + (p u)⁻¹ • (G.transpose * G);
    let U : ℝ → Mat24 := fun u =>
      (R u).transpose * R u - Kp u - ε • V u - Qp u;
    let E : ℝ → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun u i j =>
      Fin.addCases
        (fun ri : Fin 24 => Fin.addCases
          (fun q : Fin 24 => (((1 - ε) * p u) • (1 : Mat24)) ri q)
          (fun q : Fin 24 => -(Qcorr u ri q)) j)
        (fun ri : Fin 24 => Fin.addCases
          (fun q : Fin 24 => -(Qcorr u ri q))
          (fun q : Fin 24 => U u ri q) j) i;
    let f : P := realInclusion g;
    let r : ℝ → R24 := fun u i => (extend f u i).re;
    let jet : ℝ → (Fin (24 + 24) → ℝ) := fun u =>
      Fin.addCases (fun i => (heightDeriv f u i).re) (fun i => r u i);
    let J : ℝ → ℝ := fun u =>
      ∑ i : Fin 24, r u i * ((K u + Qcorr u).mulVec (r u)) i;
    let O : ℝ → ℝ := fun u => square (Tn 0 f u - (1 / 2 : ℂ) • extend f u);
    let A0 : ℝ → ℝ := fun u => AnDensity 0 f u;
    let D : ℝ → ℝ := fun u =>
      ∑ i : Fin (24 + 24), jet u i * ((E u).mulVec (jet u)) i;
    IntervalIntegrable O volume b c ∧
      IntervalIntegrable A0 volume b c ∧
      IntervalIntegrable D volume b c ∧
      IntervalIntegrable (deriv J) volume b c ∧
      (∫ u in b..c, O u) - ε * (∫ u in b..c, A0 u) =
        (∫ u in b..c, D u) + J c - J b := by
  intro ε B R K Kp Qcorr Qp V U E f r jet J O A0 D
  have hw : Set.Icc b c ⊆ Set.Ioo (0 : ℝ) 1 := by
    intro u hu
    exact ⟨hb.trans_le hu.1, hu.2.trans_lt hc⟩
  have hf : Dn 0 f := CPhysRealZeroDomainInclusion107.real_zero_domain_to_complex g hg
  have hJ : ContDiffOn ℝ (⊤ : ℕ∞) J (Set.Ioo 0 1) :=
    CPhysFixedQWindowSmooth184.current_smooth g hg
  have hjp : ContinuousOn (deriv J) (Set.Ioo 0 1) :=
    hJ.continuousOn_deriv_of_isOpen isOpen_Ioo (by exact_mod_cast le_top)
  have hjint : IntervalIntegrable (deriv J) volume b c :=
    ContinuousOn.intervalIntegrable_of_Icc hbc.le (hjp.mono hw)
  have hFTC : (∫ u in b..c, deriv J u) = J c - J b := by
    apply intervalIntegral.integral_deriv_eq_sub _ hjint
    intro u hu
    rw [Set.uIcc_of_le hbc.le] at hu
    exact (hJ.contDiffAt (Ioo_mem_nhds (hw hu).1 (hw hu).2)).differentiableAt
      (by exact_mod_cast le_top)
  have hO : ContinuousOn O (Set.Ioo 0 1) :=
    CPhysDomainBnDensityContinuity119.domain_bnDensity_continuousOn_interior 0 f hf
  have hA : ContinuousOn A0 (Set.Ioo 0 1) :=
    CPhysDomainAnDensityContinuity115.domain_anDensity_continuousOn_interior 0 f hf
  have hid : ∀ u ∈ Set.Ioo (0 : ℝ) 1, O u - ε * A0 u - deriv J u = D u := by
    intro u hu
    have hq := CPhysZeroFixedCorrection169Application.fixed_family u hu.1 hu.2
    exact CPhysRealZeroMatrixMultiplier165.actual_real_zero_matrix_multiplier_identity
      g hg u hu.1 hu.2 Qcorr (Qp u)
      (fun i j => (hq.2.2 i j).differentiableAt.hasDerivAt) hq.1
  have hD : ContinuousOn D (Set.Ioo 0 1) := by
    apply ((hO.sub (continuousOn_const.mul hA)).sub hjp).congr
    intro u hu
    exact (hid u hu).symm
  have hoint : IntervalIntegrable O volume b c :=
    ContinuousOn.intervalIntegrable_of_Icc hbc.le (hO.mono hw)
  have haint : IntervalIntegrable A0 volume b c :=
    ContinuousOn.intervalIntegrable_of_Icc hbc.le (hA.mono hw)
  have hdint : IntervalIntegrable D volume b c :=
    ContinuousOn.intervalIntegrable_of_Icc hbc.le (hD.mono hw)
  refine ⟨hoint, haint, hdint, hjint, ?_⟩
  calc
    (∫ u in b..c, O u) - ε * (∫ u in b..c, A0 u) =
        ∫ u in b..c, O u - ε * A0 u := by
      rw [intervalIntegral.integral_sub hoint (haint.const_mul ε),
        intervalIntegral.integral_const_mul]
    _ = ∫ u in b..c, D u + deriv J u := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le hbc.le] at hu
      have h := hid u (hw hu)
      change O u - ε * A0 u = D u + deriv J u
      linarith
    _ = (∫ u in b..c, D u) + (∫ u in b..c, deriv J u) :=
      intervalIntegral.integral_add hdint hjint
    _ = (∫ u in b..c, D u) + J c - J b := by rw [hFTC]; ring
end CPhysRealZeroFixedMultiplierWindow184
