import ZexCurrent606
import CPhysRealZeroFixedMultiplierWindow184
import CPhysRealZeroFixedCorrectionPole174
import CPhysZeroFixedCorrection169Application
import CPhysOutputCurrentIdentification144
import CPhysRiccatiMassBound162
import CPhysDomainAnDensityIntegrable138
import CPhysDomainBnDensityIntegrable125
set_option autoImplicit false
open MeasureTheory Filter
open scoped BigOperators Matrix
namespace CPhysRealZeroFixedMultiplierExhaustion184
open KWCPhys363
theorem literal_zero_bound_of_fixed_coupled_psd :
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
    (∀ u : ℝ, 0 < u → u < 1 → ∀ x : Fin (24 + 24) → ℝ,
      0 ≤ ∑ i : Fin (24 + 24), x i * ((E u).mulVec x) i) →
      KWMW43Channels.ZeroBound c_phys (10 : ℝ) := by
  intro ε B R K Kp Qcorr Qp V U E hPSD
  intro g hg
  change An 0 (realInclusion g) ≤ ENNReal.ofReal ((10 : ℝ) ^ 2) *
    Bn 0 (realInclusion g)
  let f : P := realInclusion g
  let r : ℝ → R24 := fun u i => (extend f u i).re
  let jet : ℝ → (Fin (24 + 24) → ℝ) := fun u =>
    Fin.addCases (fun i => (heightDeriv f u i).re) (fun i => r u i)
  let J : ℝ → ℝ := fun u =>
    ∑ i : Fin 24, r u i * ((K u + Qcorr u).mulVec (r u)) i
  let O : ℝ → ℝ := fun u => square (Tn 0 f u - (1 / 2 : ℂ) • extend f u)
  let A0 : ℝ → ℝ := fun u => AnDensity 0 f u
  let D : ℝ → ℝ := fun u =>
    ∑ i : Fin (24 + 24), jet u i * ((E u).mulVec (jet u)) i
  have hf : Dn 0 f := CPhysRealZeroDomainInclusion107.real_zero_domain_to_complex g hg
  have hA := CPhysDomainAnDensityIntegrable138.domain_anDensity_integrable 0 f hf
  have hO := CPhysDomainBnDensityIntegrable125.domain_bnDensity_integrable 0 f hf
  obtain ⟨η, hη, hcol⟩ := hf.2
  obtain ⟨b, hb, hbmax⟩ := exists_between (lt_min hη zero_lt_one)
  have hbη : b < η := hbmax.trans_le (min_le_left _ _)
  have hb1 : b < 1 := hbmax.trans_le (min_le_right _ _)
  have hcolA : ∀ u ∈ Set.Icc (0 : ℝ) b, A0 u = 0 := by
    intro u hu
    have he := CPhysDomainPoleJetBound122.collar_extend_zero f η hcol u
      (hu.2.trans_lt hbη)
    have hd := CPhysDomainPoleJetBound122.collar_heightDeriv_zero f η hcol u
      (hu.2.trans_lt hbη)
    simp [A0, AnDensity, he, hd, angular, mv, square]
  have heb := CPhysDomainPoleJetBound122.collar_extend_zero f η hcol b hbη
  have hJb : J b = 0 := by simp [J, r, heb]
  have hKlim := real_K_current_limit g hg
  have hQlim := real_Q_current_limit g hg
  have hJlim : Tendsto J (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds (0 : ℝ)) := by
    have hadd := hKlim.add hQlim
    simp only [add_zero] at hadd
    apply hadd.congr
    intro u
    exact (total_current_split (K u) (Qcorr u) (r u)).symm
  have hreal : (∫ u in Set.Ioo (0 : ℝ) 1, ε * A0 u) ≤
      (∫ u in Set.Ioo (0 : ℝ) 1, O u) := by
    apply CPhysRiccatiMassBound162.exhaust_window (fun u => ε * A0 u) O J b hb hb1
      (hA.const_mul ε) hO (fun _ => CPhysRiccatiMassBound162.square_nonneg _)
    · intro u hu
      rw [hcolA u hu, mul_zero]
    · exact hJlim
    · intro c hbc hc
      have hw := CPhysRealZeroFixedMultiplierWindow184.literal_fixed_multiplier_window
        g hg b c hb hbc hc
      change IntervalIntegrable O volume b c ∧ IntervalIntegrable A0 volume b c ∧
        IntervalIntegrable D volume b c ∧ IntervalIntegrable (deriv J) volume b c ∧
        (∫ u in b..c, O u) - ε * (∫ u in b..c, A0 u) =
          (∫ u in b..c, D u) + J c - J b at hw
      have hDn : 0 ≤ ∫ u in b..c, D u := by
        apply intervalIntegral.integral_nonneg hbc.le
        intro u hu
        exact hPSD u (hb.trans_le hu.1) (hu.2.trans_lt hc) (jet u)
      rw [intervalIntegral.integral_const_mul]
      have hid := hw.2.2.2.2
      rw [hJb] at hid
      linarith
  rw [integral_const_mul] at hreal
  have h100 : (∫ u in Set.Ioo (0 : ℝ) 1, A0 u) ≤
      100 * (∫ u in Set.Ioo (0 : ℝ) 1, O u) := by
    dsimp only [ε] at hreal
    linarith
  rw [CPhysDomainAnDensityIntegrable138.domain_An_eq_ofReal_integral 0 f hf,
    CPhysDomainBnDensityIntegrable125.domain_Bn_eq_ofReal_integral 0 f hf]
  have hE := ENNReal.ofReal_le_ofReal h100
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 100)] at hE
  norm_num only [show (10 : ℝ)^2 = 100 by norm_num]
  exact hE

end CPhysRealZeroFixedMultiplierExhaustion184
