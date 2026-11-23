import CPhysData
import CPhysFrame007
import KWMW43BG2Explicit293
set_option autoImplicit false
open KWCPhys363
open scoped Matrix
namespace CPhysOriginalBackgroundSphericalCoefficients223

/-- `kr` is linear in its fibre factor (scalar multiples). -/
theorem kr_smul_right (B : Mat8) (c : ℝ) (D : Mat3) : kr B (c • D) = c • kr B D := by
  ext i k
  simp only [kr, Matrix.smul_apply, smul_eq_mul]
  ring

theorem fibre_zero : fibre 0 = 0 := by decide
theorem fibre_one : fibre 1 = 1 := by decide
theorem fibre_two : fibre 2 = 2 := by decide

/-- The pure linear-algebra step of the Higgs clause: `kr` linearity, no analysis. -/
theorem higgs_lin (P c sn R : ℝ) :
    kr Kmat0 ((P * c) • adXf + (P * sn) • adYf) +
      kr Kmat1 ((-(P * sn)) • adXf + (P * c) • adYf) + kr Kmat2 (R • adT) =
    P • (c • (kr Kmat0 adXf + kr Kmat1 adYf) + sn • (kr Kmat0 adYf - kr Kmat1 adXf)) +
      R • kr Kmat2 adT := by
  ext i k
  simp only [kr, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem original_background_spherical_coefficients
    (t h φ : ℝ) (hh0 : 0 < h) (hh1 : h < 1) :
    let ρ : ℝ := Real.exp t;
    let z : KWA3StaticSlices.SpatialPoint :=
      ρ • ![s h * Real.cos φ, s h * Real.sin φ, h];
    let ac : Fin 4 → R24 := fun i k =>
      KWEnergyStepC3H2Model315.bg2.1 z i (fibre k);
    let ph : Fin 4 → R24 := fun i k =>
      KWEnergyStepC3H2Model315.bg2.2 z i (fibre k);
    let Γφ : Mat24 := (s h)⁻¹ •
      ((-Real.sin φ) • X + Real.cos φ • Y);
    let Tx : Mat24 := kr Kmat0 adXf + kr Kmat1 adYf;
    let Ty : Mat24 := kr Kmat0 adYf - kr Kmat1 adXf;
    let Tt : Mat24 := kr Kmat2 adT;
    ρ • (X * kr (1 : Mat8) (ad (ac 1)) +
      Y * kr (1 : Mat8) (ad (ac 2))) = a h • (Γφ * L) ∧
    ρ • (kr Kmat0 (ad (ph 1)) + kr Kmat1 (ad (ph 2)) +
      kr Kmat2 (ad (ph 0))) =
      (p h / (h * q h)) •
        (Real.cos (2 * φ) • Tx + Real.sin (2 * φ) • Ty) +
      ((1 + 3 * h ^ 2) / (h * q h)) • Tt := by
  intro ρ z ac ph Γφ Tx Ty Tt
  -- scalar chart facts
  have hρ : 0 < ρ := Real.exp_pos t
  have hp : 0 < p h := by unfold p; nlinarith
  have hs : 0 < s h := Real.sqrt_pos.mpr hp
  have hss : s h ^ 2 = p h := by
    show Real.sqrt (p h) ^ 2 = p h
    exact Real.sq_sqrt hp.le
  have hss' : s h ^ 2 = 1 - h ^ 2 := hss
  have hq : 0 < q h := by unfold q; positivity
  have hsc : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
  have hρ0 : ρ ≠ 0 := hρ.ne'
  have hs0 : s h ≠ 0 := hs.ne'
  have hq0 : q h ≠ 0 := hq.ne'
  have hh0' : h ≠ 0 := hh0.ne'
  have hz0 : z 0 = ρ * (s h * Real.cos φ) := by
    show (ρ • ![s h * Real.cos φ, s h * Real.sin φ, h]) 0 = _
    simp
  have hz1 : z 1 = ρ * (s h * Real.sin φ) := by
    show (ρ • ![s h * Real.cos φ, s h * Real.sin φ, h]) 1 = _
    simp
  have hz2 : z 2 = ρ * h := by
    show (ρ • ![s h * Real.cos φ, s h * Real.sin φ, h]) 2 = _
    simp
  have hz2pos : 0 < z 2 := by rw [hz2]; positivity
  have hQ : KWMW43BG2Explicit293.Q z = ρ ^ 2 * q h := by
    unfold KWMW43BG2Explicit293.Q q
    rw [hz0, hz1, hz2]
    linear_combination (ρ ^ 2 * s h ^ 2) * hsc + ρ ^ 2 * hss'
  have hnum : z 0 ^ 2 + z 1 ^ 2 + 4 * z 2 ^ 2 = ρ ^ 2 * (1 + 3 * h ^ 2) := by
    rw [hz0, hz1, hz2]
    linear_combination (ρ ^ 2 * s h ^ 2) * hsc + ρ ^ 2 * hss'
  -- the EXACT accepted bg2 value law at this positive-height point
  obtain ⟨hA, hPhi⟩ := KWMW43BG2Explicit293.bg2_explicit z hz2pos
  have eA : ∀ i k, ac i k = KWMW43BG2Explicit293.explicitA z i (fibre k) := by
    intro i k
    show KWEnergyStepC3H2Model315.bg2.1 z i (fibre k) = _
    rw [hA]
  have eP : ∀ i k, ph i k = KWMW43BG2Explicit293.explicitPhi z i (fibre k) := by
    intro i k
    show KWEnergyStepC3H2Model315.bg2.2 z i (fibre k) = _
    rw [hPhi]
  -- scalar coefficients
  have h1 : ρ * (2 * z 1 / KWMW43BG2Explicit293.Q z) = a h * ((s h)⁻¹ * -Real.sin φ) := by
    rw [hz1, hQ]; unfold a; rw [← hss]; field_simp; ring
  have h2 : ρ * (-2 * z 0 / KWMW43BG2Explicit293.Q z) = a h * ((s h)⁻¹ * Real.cos φ) := by
    rw [hz0, hQ]; unfold a; rw [← hss]; field_simp; ring
  have hb : ρ * ((z 0 ^ 2 - z 1 ^ 2) / (z 2 * KWMW43BG2Explicit293.Q z)) =
      p h / (h * q h) * Real.cos (2 * φ) := by
    rw [hz0, hz1, hz2, hQ, Real.cos_two_mul', ← hss]; field_simp; ring
  have hc : ρ * (2 * z 0 * z 1 / (z 2 * KWMW43BG2Explicit293.Q z)) =
      p h / (h * q h) * Real.sin (2 * φ) := by
    rw [hz0, hz1, hz2, hQ, Real.sin_two_mul, ← hss]; field_simp; ring
  have hd : ρ * ((z 0 ^ 2 + z 1 ^ 2 + 4 * z 2 ^ 2) / (z 2 * KWMW43BG2Explicit293.Q z)) =
      (1 + 3 * h ^ 2) / (h * q h) := by
    rw [hnum, hz2, hQ]; field_simp; ring
  -- 3x3 fibre identities
  have hA1 : ρ • ad (ac 1) = (a h * ((s h)⁻¹ * -Real.sin φ)) • adT := by
    rw [← h1]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ad, adT, eA, fibre_zero, fibre_one, fibre_two, KWMW43BG2Explicit293.explicitA]
  have hA2 : ρ • ad (ac 2) = (a h * ((s h)⁻¹ * Real.cos φ)) • adT := by
    rw [← h2]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ad, adT, eA, fibre_zero, fibre_one, fibre_two, KWMW43BG2Explicit293.explicitA]
  have hP1 : ρ • ad (ph 1) = (p h / (h * q h) * Real.cos (2 * φ)) • adXf +
      (p h / (h * q h) * Real.sin (2 * φ)) • adYf := by
    rw [← hb, ← hc]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ad, adXf, adYf, eP, fibre_zero, fibre_one, fibre_two,
        KWMW43BG2Explicit293.explicitPhi]
  have hP2 : ρ • ad (ph 2) = (-(p h / (h * q h) * Real.sin (2 * φ))) • adXf +
      (p h / (h * q h) * Real.cos (2 * φ)) • adYf := by
    rw [← hb, ← hc]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ad, adXf, adYf, eP, fibre_zero, fibre_one, fibre_two,
        KWMW43BG2Explicit293.explicitPhi]
    all_goals ring
  have hP0 : ρ • ad (ph 0) = ((1 + 3 * h ^ 2) / (h * q h)) • adT := by
    rw [← hd]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ad, adT, eP, fibre_zero, fibre_one, fibre_two,
        KWMW43BG2Explicit293.explicitPhi]
  constructor
  · rw [smul_add ρ, ← Matrix.mul_smul X ρ, ← Matrix.mul_smul Y ρ,
      ← kr_smul_right (1 : Mat8) ρ (ad (ac 1)), ← kr_smul_right (1 : Mat8) ρ (ad (ac 2)),
      hA1, hA2, kr_smul_right, kr_smul_right, Matrix.mul_smul, Matrix.mul_smul]
    show _ = a h • (((s h)⁻¹ • ((-Real.sin φ) • X + Real.cos φ • Y)) * kr 1 adT)
    simp only [Matrix.smul_mul, Matrix.add_mul, smul_add, smul_smul]
  · rw [smul_add ρ, smul_add ρ, ← kr_smul_right Kmat0 ρ (ad (ph 1)),
      ← kr_smul_right Kmat1 ρ (ad (ph 2)), ← kr_smul_right Kmat2 ρ (ad (ph 0)),
      hP1, hP2, hP0]
    exact higgs_lin _ _ _ _

end CPhysOriginalBackgroundSphericalCoefficients223
