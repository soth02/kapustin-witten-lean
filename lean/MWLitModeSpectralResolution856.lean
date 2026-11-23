import MWLitSpModeContract784
set_option autoImplicit false
noncomputable section
open scoped Matrix
namespace MWLitModeSpectralResolution856
open MWLitSpModeContract784

noncomputable def spectralProjector : Fin 4 → Matrix (Fin 24) (Fin 24) ℚ :=
  ![E1coord, E2coord, Em1coord, Em2coord]
noncomputable def spectralEigenvalue : Fin 4 → ℚ := ![1, 2, -1, -2]

theorem spectral_sum :
    E1coord + E2coord + Em1coord + Em2coord = (1 : Matrix (Fin 24) (Fin 24) ℚ) := by
  have h1 : E1coord + Em1coord = (1 / 3 : ℚ) • (4 - KWXprimeU0.A2lit) := by
    unfold E1coord Em1coord
    rw [← smul_add, ← mul_add]
    have ha : (1 + KWXprimeU0.Alit) + (1 - KWXprimeU0.Alit) =
        (2 : ℚ) • (1 : Matrix (Fin 24) (Fin 24) ℚ) := by
      rw [two_smul]; abel
    rw [ha, mul_smul_comm, mul_one, smul_smul, show (1 / 6 : ℚ) * 2 = 1 / 3 by norm_num]
  have h2 : E2coord + Em2coord = (1 / 3 : ℚ) • (KWXprimeU0.A2lit - 1) := by
    unfold E2coord Em2coord
    rw [← smul_add, ← mul_add]
    have ha : (2 + KWXprimeU0.Alit) + (2 - KWXprimeU0.Alit) =
        (4 : ℚ) • (1 : Matrix (Fin 24) (Fin 24) ℚ) := by
      rw [show (4 : ℚ) = 2 + 2 by norm_num, add_smul, two_smul]
      noncomm_ring
      simp only [zsmul_eq_mul, Int.cast_neg, Int.cast_ofNat]
      norm_num
    rw [ha, mul_smul_comm, mul_one, smul_smul, show (1 / 12 : ℚ) * 4 = 1 / 3 by norm_num]
  have h12 : E1coord + E2coord + Em1coord + Em2coord =
      (E1coord + Em1coord) + (E2coord + Em2coord) := by abel
  have h3 : (4 - KWXprimeU0.A2lit) + (KWXprimeU0.A2lit - 1) =
      (3 : ℚ) • (1 : Matrix (Fin 24) (Fin 24) ℚ) := by
    rw [show (3 : ℚ) = 2 + 1 by norm_num, add_smul, two_smul, one_smul]
    noncomm_ring
    simp only [zsmul_eq_mul, Int.cast_neg, Int.cast_ofNat]
    norm_num
  rw [h12, h1, h2, ← smul_add, h3, smul_smul, show (1 / 3 : ℚ) * 3 = 1 by norm_num, one_smul]

theorem spectral_product (i j : Fin 4) :
    spectralProjector i * spectralProjector j =
      if i = j then spectralProjector i else 0 := by
  have hQ : (KWXprimeU0.Alit * KWXprimeU0.Alit) * (KWXprimeU0.Alit * KWXprimeU0.Alit) -
      5 * (KWXprimeU0.Alit * KWXprimeU0.Alit) + 4 = 0 := by
    rw [KWXprimeU0.Alit_sq, KWXprimeU0.A2lit_quartic]
  have e0L : KWXprimeU0.Alit * ((4 - KWXprimeU0.Alit * KWXprimeU0.Alit) * (1 + KWXprimeU0.Alit)) =
      (4 - KWXprimeU0.Alit * KWXprimeU0.Alit) * (1 + KWXprimeU0.Alit) -
      ((KWXprimeU0.Alit * KWXprimeU0.Alit) * (KWXprimeU0.Alit * KWXprimeU0.Alit) -
        5 * (KWXprimeU0.Alit * KWXprimeU0.Alit) + 4) := by
    noncomm_ring
  have e1L : KWXprimeU0.Alit * ((KWXprimeU0.Alit * KWXprimeU0.Alit - 1) * (2 + KWXprimeU0.Alit)) =
      ((KWXprimeU0.Alit * KWXprimeU0.Alit - 1) * (2 + KWXprimeU0.Alit) +
        (KWXprimeU0.Alit * KWXprimeU0.Alit - 1) * (2 + KWXprimeU0.Alit)) +
      ((KWXprimeU0.Alit * KWXprimeU0.Alit) * (KWXprimeU0.Alit * KWXprimeU0.Alit) -
        5 * (KWXprimeU0.Alit * KWXprimeU0.Alit) + 4) := by
    noncomm_ring
    simp only [zsmul_eq_mul, Int.cast_neg, Int.cast_ofNat]
    norm_num
  have e2L : KWXprimeU0.Alit * ((4 - KWXprimeU0.Alit * KWXprimeU0.Alit) * (1 - KWXprimeU0.Alit)) =
      -((4 - KWXprimeU0.Alit * KWXprimeU0.Alit) * (1 - KWXprimeU0.Alit)) +
      ((KWXprimeU0.Alit * KWXprimeU0.Alit) * (KWXprimeU0.Alit * KWXprimeU0.Alit) -
        5 * (KWXprimeU0.Alit * KWXprimeU0.Alit) + 4) := by
    noncomm_ring
  have e3L : KWXprimeU0.Alit * ((KWXprimeU0.Alit * KWXprimeU0.Alit - 1) * (2 - KWXprimeU0.Alit)) =
      -((KWXprimeU0.Alit * KWXprimeU0.Alit - 1) * (2 - KWXprimeU0.Alit) +
        (KWXprimeU0.Alit * KWXprimeU0.Alit - 1) * (2 - KWXprimeU0.Alit)) -
      ((KWXprimeU0.Alit * KWXprimeU0.Alit) * (KWXprimeU0.Alit * KWXprimeU0.Alit) -
        5 * (KWXprimeU0.Alit * KWXprimeU0.Alit) + 4) := by
    noncomm_ring
    simp only [zsmul_eq_mul, Int.cast_neg, Int.cast_ofNat]
    norm_num
  have hE1 : KWXprimeU0.Alit * E1coord = (1 : ℚ) • E1coord := by
    unfold E1coord
    rw [← KWXprimeU0.Alit_sq, mul_smul_comm, e0L, hQ, sub_zero, one_smul]
  have hE2 : KWXprimeU0.Alit * E2coord = (2 : ℚ) • E2coord := by
    unfold E2coord
    rw [← KWXprimeU0.Alit_sq, mul_smul_comm, e1L, hQ, add_zero,
      smul_comm (2 : ℚ) (1 / 12 : ℚ), two_smul]
  have hEm1 : KWXprimeU0.Alit * Em1coord = (-1 : ℚ) • Em1coord := by
    unfold Em1coord
    rw [← KWXprimeU0.Alit_sq, mul_smul_comm, e2L, hQ, add_zero,
      smul_comm (-1 : ℚ) (1 / 6 : ℚ), neg_one_smul]
  have hEm2 : KWXprimeU0.Alit * Em2coord = (-2 : ℚ) • Em2coord := by
    unfold Em2coord
    rw [← KWXprimeU0.Alit_sq, mul_smul_comm, e3L, hQ, sub_zero,
      smul_comm (-2 : ℚ) (1 / 12 : ℚ), show (-2 : ℚ) = -(2 : ℚ) by norm_num, neg_smul, two_smul]
  have hmul (M : Matrix (Fin 24) (Fin 24) ℚ) (c : ℚ) (h1 : KWXprimeU0.Alit * M = c • M) :
      E1coord * M = ((1 / 6 : ℚ) * (1 + c) * (4 - c * c)) • M ∧
      E2coord * M = ((1 / 12 : ℚ) * (2 + c) * (c * c - 1)) • M ∧
      Em1coord * M = ((1 / 6 : ℚ) * (1 - c) * (4 - c * c)) • M ∧
      Em2coord * M = ((1 / 12 : ℚ) * (2 - c) * (c * c - 1)) • M := by
    have h2 : KWXprimeU0.A2lit * M = (c * c) • M := by
      rw [← KWXprimeU0.Alit_sq, mul_assoc, h1, mul_smul_comm, h1, smul_smul]
    have f1p : (1 + KWXprimeU0.Alit) * M = (1 + c) • M := by
      rw [add_mul, one_mul, h1, add_smul, one_smul]
    have f1m : (1 - KWXprimeU0.Alit) * M = (1 - c) • M := by
      rw [sub_mul, one_mul, h1, sub_smul, one_smul]
    have f2p : (2 + KWXprimeU0.Alit) * M = (2 + c) • M := by
      rw [add_mul, two_mul, h1, add_smul, two_smul]
    have f2m : (2 - KWXprimeU0.Alit) * M = (2 - c) • M := by
      rw [sub_mul, two_mul, h1, sub_smul, two_smul]
    have fA1 : (KWXprimeU0.A2lit - 1) * M = (c * c - 1) • M := by
      rw [sub_mul, one_mul, h2, sub_smul, one_smul]
    have h4M : (4 : Matrix (Fin 24) (Fin 24) ℚ) * M = (4 : ℚ) • M := by
      have h4eq : (4 : Matrix (Fin 24) (Fin 24) ℚ) = 2 + 2 := by norm_num
      rw [h4eq, add_mul, two_mul, show (4 : ℚ) = 2 + 2 by norm_num, add_smul, two_smul]
    have f4A : (4 - KWXprimeU0.A2lit) * M = (4 - c * c) • M := by
      rw [sub_mul, h4M, h2, sub_smul]
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold E1coord
      rw [smul_mul_assoc, mul_assoc, f1p, mul_smul_comm, f4A, smul_smul, smul_smul]
    · unfold E2coord
      rw [smul_mul_assoc, mul_assoc, f2p, mul_smul_comm, fA1, smul_smul, smul_smul]
    · unfold Em1coord
      rw [smul_mul_assoc, mul_assoc, f1m, mul_smul_comm, f4A, smul_smul, smul_smul]
    · unfold Em2coord
      rw [smul_mul_assoc, mul_assoc, f2m, mul_smul_comm, fA1, smul_smul, smul_smul]
  fin_cases i <;> fin_cases j
  · change E1coord * E1coord = E1coord
    rw [(hmul E1coord 1 hE1).1, show (1 / 6 : ℚ) * (1 + 1) * (4 - 1 * 1) = 1 by norm_num, one_smul]
  · change E1coord * E2coord = 0
    rw [(hmul E2coord 2 hE2).1, show (1 / 6 : ℚ) * (1 + 2) * (4 - 2 * 2) = 0 by norm_num, zero_smul]
  · change E1coord * Em1coord = 0
    rw [(hmul Em1coord (-1) hEm1).1, show (1 / 6 : ℚ) * (1 + -1) * (4 - -1 * -1) = 0 by norm_num, zero_smul]
  · change E1coord * Em2coord = 0
    rw [(hmul Em2coord (-2) hEm2).1, show (1 / 6 : ℚ) * (1 + -2) * (4 - -2 * -2) = 0 by norm_num, zero_smul]
  · change E2coord * E1coord = 0
    rw [(hmul E1coord 1 hE1).2.1, show (1 / 12 : ℚ) * (2 + 1) * (1 * 1 - 1) = 0 by norm_num, zero_smul]
  · change E2coord * E2coord = E2coord
    rw [(hmul E2coord 2 hE2).2.1, show (1 / 12 : ℚ) * (2 + 2) * (2 * 2 - 1) = 1 by norm_num, one_smul]
  · change E2coord * Em1coord = 0
    rw [(hmul Em1coord (-1) hEm1).2.1, show (1 / 12 : ℚ) * (2 + -1) * (-1 * -1 - 1) = 0 by norm_num, zero_smul]
  · change E2coord * Em2coord = 0
    rw [(hmul Em2coord (-2) hEm2).2.1, show (1 / 12 : ℚ) * (2 + -2) * (-2 * -2 - 1) = 0 by norm_num, zero_smul]
  · change Em1coord * E1coord = 0
    rw [(hmul E1coord 1 hE1).2.2.1, show (1 / 6 : ℚ) * (1 - 1) * (4 - 1 * 1) = 0 by norm_num, zero_smul]
  · change Em1coord * E2coord = 0
    rw [(hmul E2coord 2 hE2).2.2.1, show (1 / 6 : ℚ) * (1 - 2) * (4 - 2 * 2) = 0 by norm_num, zero_smul]
  · change Em1coord * Em1coord = Em1coord
    rw [(hmul Em1coord (-1) hEm1).2.2.1, show (1 / 6 : ℚ) * (1 - -1) * (4 - -1 * -1) = 1 by norm_num, one_smul]
  · change Em1coord * Em2coord = 0
    rw [(hmul Em2coord (-2) hEm2).2.2.1, show (1 / 6 : ℚ) * (1 - -2) * (4 - -2 * -2) = 0 by norm_num, zero_smul]
  · change Em2coord * E1coord = 0
    rw [(hmul E1coord 1 hE1).2.2.2, show (1 / 12 : ℚ) * (2 - 1) * (1 * 1 - 1) = 0 by norm_num, zero_smul]
  · change Em2coord * E2coord = 0
    rw [(hmul E2coord 2 hE2).2.2.2, show (1 / 12 : ℚ) * (2 - 2) * (2 * 2 - 1) = 0 by norm_num, zero_smul]
  · change Em2coord * Em1coord = 0
    rw [(hmul Em1coord (-1) hEm1).2.2.2, show (1 / 12 : ℚ) * (2 - -1) * (-1 * -1 - 1) = 0 by norm_num, zero_smul]
  · change Em2coord * Em2coord = Em2coord
    rw [(hmul Em2coord (-2) hEm2).2.2.2, show (1 / 12 : ℚ) * (2 - -2) * (-2 * -2 - 1) = 1 by norm_num, one_smul]

theorem spectral_eigen (i : Fin 4) :
    KWXprimeU0.Acoord * spectralProjector i = spectralEigenvalue i • spectralProjector i ∧
    spectralProjector i * KWXprimeU0.Acoord = spectralEigenvalue i • spectralProjector i := by
  have hQ : (KWXprimeU0.Alit * KWXprimeU0.Alit) * (KWXprimeU0.Alit * KWXprimeU0.Alit) -
      5 * (KWXprimeU0.Alit * KWXprimeU0.Alit) + 4 = 0 := by
    rw [KWXprimeU0.Alit_sq, KWXprimeU0.A2lit_quartic]
  have e0L : KWXprimeU0.Alit * ((4 - KWXprimeU0.Alit * KWXprimeU0.Alit) * (1 + KWXprimeU0.Alit)) =
      (4 - KWXprimeU0.Alit * KWXprimeU0.Alit) * (1 + KWXprimeU0.Alit) -
      ((KWXprimeU0.Alit * KWXprimeU0.Alit) * (KWXprimeU0.Alit * KWXprimeU0.Alit) -
        5 * (KWXprimeU0.Alit * KWXprimeU0.Alit) + 4) := by
    noncomm_ring
  have e0R : ((4 - KWXprimeU0.Alit * KWXprimeU0.Alit) * (1 + KWXprimeU0.Alit)) * KWXprimeU0.Alit =
      KWXprimeU0.Alit * ((4 - KWXprimeU0.Alit * KWXprimeU0.Alit) * (1 + KWXprimeU0.Alit)) := by
    noncomm_ring
  have e1L : KWXprimeU0.Alit * ((KWXprimeU0.Alit * KWXprimeU0.Alit - 1) * (2 + KWXprimeU0.Alit)) =
      ((KWXprimeU0.Alit * KWXprimeU0.Alit - 1) * (2 + KWXprimeU0.Alit) +
        (KWXprimeU0.Alit * KWXprimeU0.Alit - 1) * (2 + KWXprimeU0.Alit)) +
      ((KWXprimeU0.Alit * KWXprimeU0.Alit) * (KWXprimeU0.Alit * KWXprimeU0.Alit) -
        5 * (KWXprimeU0.Alit * KWXprimeU0.Alit) + 4) := by
    noncomm_ring
    simp only [zsmul_eq_mul, Int.cast_neg, Int.cast_ofNat]
    norm_num
  have e1R : ((KWXprimeU0.Alit * KWXprimeU0.Alit - 1) * (2 + KWXprimeU0.Alit)) * KWXprimeU0.Alit =
      KWXprimeU0.Alit * ((KWXprimeU0.Alit * KWXprimeU0.Alit - 1) * (2 + KWXprimeU0.Alit)) := by
    noncomm_ring
  have e2L : KWXprimeU0.Alit * ((4 - KWXprimeU0.Alit * KWXprimeU0.Alit) * (1 - KWXprimeU0.Alit)) =
      -((4 - KWXprimeU0.Alit * KWXprimeU0.Alit) * (1 - KWXprimeU0.Alit)) +
      ((KWXprimeU0.Alit * KWXprimeU0.Alit) * (KWXprimeU0.Alit * KWXprimeU0.Alit) -
        5 * (KWXprimeU0.Alit * KWXprimeU0.Alit) + 4) := by
    noncomm_ring
  have e2R : ((4 - KWXprimeU0.Alit * KWXprimeU0.Alit) * (1 - KWXprimeU0.Alit)) * KWXprimeU0.Alit =
      KWXprimeU0.Alit * ((4 - KWXprimeU0.Alit * KWXprimeU0.Alit) * (1 - KWXprimeU0.Alit)) := by
    noncomm_ring
  have e3L : KWXprimeU0.Alit * ((KWXprimeU0.Alit * KWXprimeU0.Alit - 1) * (2 - KWXprimeU0.Alit)) =
      -((KWXprimeU0.Alit * KWXprimeU0.Alit - 1) * (2 - KWXprimeU0.Alit) +
        (KWXprimeU0.Alit * KWXprimeU0.Alit - 1) * (2 - KWXprimeU0.Alit)) -
      ((KWXprimeU0.Alit * KWXprimeU0.Alit) * (KWXprimeU0.Alit * KWXprimeU0.Alit) -
        5 * (KWXprimeU0.Alit * KWXprimeU0.Alit) + 4) := by
    noncomm_ring
    simp only [zsmul_eq_mul, Int.cast_neg, Int.cast_ofNat]
    norm_num
  have e3R : ((KWXprimeU0.Alit * KWXprimeU0.Alit - 1) * (2 - KWXprimeU0.Alit)) * KWXprimeU0.Alit =
      KWXprimeU0.Alit * ((KWXprimeU0.Alit * KWXprimeU0.Alit - 1) * (2 - KWXprimeU0.Alit)) := by
    noncomm_ring
  fin_cases i
  · change KWXprimeU0.Acoord * E1coord = (1 : ℚ) • E1coord ∧
      E1coord * KWXprimeU0.Acoord = (1 : ℚ) • E1coord
    unfold E1coord
    rw [KWXprimeU0.Acoord_eq, ← KWXprimeU0.Alit_sq]
    refine ⟨?_, ?_⟩
    · rw [mul_smul_comm, e0L, hQ, sub_zero, one_smul]
    · rw [smul_mul_assoc, e0R, e0L, hQ, sub_zero, one_smul]
  · change KWXprimeU0.Acoord * E2coord = (2 : ℚ) • E2coord ∧
      E2coord * KWXprimeU0.Acoord = (2 : ℚ) • E2coord
    unfold E2coord
    rw [KWXprimeU0.Acoord_eq, ← KWXprimeU0.Alit_sq]
    refine ⟨?_, ?_⟩
    · rw [mul_smul_comm, e1L, hQ, add_zero, smul_comm (2 : ℚ) (1 / 12 : ℚ), two_smul]
    · rw [smul_mul_assoc, e1R, e1L, hQ, add_zero, smul_comm (2 : ℚ) (1 / 12 : ℚ), two_smul]
  · change KWXprimeU0.Acoord * Em1coord = (-1 : ℚ) • Em1coord ∧
      Em1coord * KWXprimeU0.Acoord = (-1 : ℚ) • Em1coord
    unfold Em1coord
    rw [KWXprimeU0.Acoord_eq, ← KWXprimeU0.Alit_sq]
    refine ⟨?_, ?_⟩
    · rw [mul_smul_comm, e2L, hQ, add_zero, smul_comm (-1 : ℚ) (1 / 6 : ℚ), neg_one_smul]
    · rw [smul_mul_assoc, e2R, e2L, hQ, add_zero, smul_comm (-1 : ℚ) (1 / 6 : ℚ), neg_one_smul]
  · change KWXprimeU0.Acoord * Em2coord = (-2 : ℚ) • Em2coord ∧
      Em2coord * KWXprimeU0.Acoord = (-2 : ℚ) • Em2coord
    unfold Em2coord
    rw [KWXprimeU0.Acoord_eq, ← KWXprimeU0.Alit_sq]
    refine ⟨?_, ?_⟩
    · rw [mul_smul_comm, e3L, hQ, sub_zero, smul_comm (-2 : ℚ) (1 / 12 : ℚ),
        show (-2 : ℚ) = -(2 : ℚ) by norm_num, neg_smul, two_smul]
    · rw [smul_mul_assoc, e3R, e3L, hQ, sub_zero, smul_comm (-2 : ℚ) (1 / 12 : ℚ),
        show (-2 : ℚ) = -(2 : ℚ) by norm_num, neg_smul, two_smul]

theorem positive_projection : E1coord + E2coord = KWXprimeU0.PiCoord := by
  have h1 : E1coord = (1 / 12 : ℚ) • ((4 - KWXprimeU0.A2lit) * (1 + KWXprimeU0.Alit) +
      (4 - KWXprimeU0.A2lit) * (1 + KWXprimeU0.Alit)) := by
    unfold E1coord
    rw [show (1 / 6 : ℚ) = (1 / 12 : ℚ) * (2 : ℚ) by norm_num, mul_smul, two_smul]
  have h6 : (1 / 2 : ℚ) • (1 : Matrix (Fin 24) (Fin 24) ℚ) =
      (1 / 12 : ℚ) • (6 : Matrix (Fin 24) (Fin 24) ℚ) := by
    rw [show (1 / 2 : ℚ) = (1 / 12 : ℚ) * (2 + 2 + 2 : ℚ) by norm_num,
      mul_smul, add_smul, add_smul, two_smul]
    congr 1
    norm_num
  have h2 : KWXprimeU0.PiCoord = (1 / 12 : ℚ) • ((6 : Matrix (Fin 24) (Fin 24) ℚ) +
      (7 * KWXprimeU0.Alit - KWXprimeU0.A2lit * KWXprimeU0.Alit)) := by
    rw [KWXprimeU0.PiCoord_eq_lit, smul_add, smul_smul,
      show (1 / 2 : ℚ) * (1 / 6) = 1 / 12 by norm_num, h6, ← smul_add]
  have h3 : ((4 - KWXprimeU0.A2lit) * (1 + KWXprimeU0.Alit) +
      (4 - KWXprimeU0.A2lit) * (1 + KWXprimeU0.Alit)) +
      (KWXprimeU0.A2lit - 1) * (2 + KWXprimeU0.Alit) =
      (6 : Matrix (Fin 24) (Fin 24) ℚ) +
      (7 * KWXprimeU0.Alit - KWXprimeU0.A2lit * KWXprimeU0.Alit) := by
    noncomm_ring
    simp only [zsmul_eq_mul, Int.cast_neg, Int.cast_ofNat]
    norm_num
    rw [show (6 : Matrix (Fin 24) (Fin 24) ℚ) = 8 + -2 by norm_num]
    abel
  rw [h1, E2coord, ← smul_add, h3, ← h2]

theorem slot_resolution (v : ModeState) :
    slotMat (cast24 E1coord) v + slotMat (cast24 E2coord) v +
      slotMat (cast24 Em1coord) v + slotMat (cast24 Em2coord) v = v := by
  have hcast_add (P Q : Matrix (Fin 24) (Fin 24) ℚ) : cast24 (P + Q) = cast24 P + cast24 Q :=
    map_add (Rat.castHom ℝ).mapMatrix P Q
  have hcast_one : cast24 1 = 1 :=
    map_one (Rat.castHom ℝ).mapMatrix
  have hslot_add (P Q : Matrix (Fin 24) (Fin 24) ℝ) :
      slotMat (P + Q) v = slotMat P v + slotMat Q v := by
    funext s
    exact Matrix.add_mulVec P Q (v s)
  have hslot_one : slotMat 1 v = v := by
    funext s
    exact Matrix.one_mulVec (v s)
  calc slotMat (cast24 E1coord) v + slotMat (cast24 E2coord) v +
        slotMat (cast24 Em1coord) v + slotMat (cast24 Em2coord) v
    _ = slotMat (cast24 (E1coord + E2coord + Em1coord + Em2coord)) v := by
        rw [hcast_add, hcast_add, hcast_add, hslot_add, hslot_add, hslot_add]
    _ = slotMat (cast24 1) v := by rw [spectral_sum]
    _ = v := by rw [hcast_one, hslot_one]

theorem amode_spectral_slot (i : Fin 4) (v : ModeState) :
    Amode (slotMat (cast24 (spectralProjector i)) v) =
      (spectralEigenvalue i : ℝ) • slotMat (cast24 (spectralProjector i)) v ∧
    slotMat (cast24 (spectralProjector i)) (Amode v) =
      (spectralEigenvalue i : ℝ) • slotMat (cast24 (spectralProjector i)) v := by
  have hcast_mul (P Q : Matrix (Fin 24) (Fin 24) ℚ) : cast24 (P * Q) = cast24 P * cast24 Q :=
    map_mul (Rat.castHom ℝ).mapMatrix P Q
  have hcast_smul (q : ℚ) (P : Matrix (Fin 24) (Fin 24) ℚ) :
      cast24 (q • P) = (q : ℝ) • cast24 P :=
    Matrix.map_smul' _ _ _ (fun a b => Rat.cast_mul a b)
  have hslot_mul (P Q : Matrix (Fin 24) (Fin 24) ℝ) :
      slotMat P (slotMat Q v) = slotMat (P * Q) v := by
    funext s
    exact Matrix.mulVec_mulVec (v s) P Q
  have hslot_smul (c : ℝ) (P : Matrix (Fin 24) (Fin 24) ℝ) :
      slotMat (c • P) v = c • slotMat P v := by
    funext s
    exact Matrix.smul_mulVec_assoc c P (v s)
  refine ⟨?_, ?_⟩
  · unfold Amode
    rw [hslot_mul, ← hcast_mul, (spectral_eigen i).1, hcast_smul, hslot_smul]
  · unfold Amode
    rw [hslot_mul, ← hcast_mul, (spectral_eigen i).2, hcast_smul, hslot_smul]

theorem amode_resolution (v : ModeState) :
    Amode v = slotMat (cast24 E1coord) v + (2 : ℝ) • slotMat (cast24 E2coord) v -
      slotMat (cast24 Em1coord) v - (2 : ℝ) • slotMat (cast24 Em2coord) v := by
  have h0 : Amode (slotMat (cast24 E1coord) v) = ((1 : ℚ) : ℝ) • slotMat (cast24 E1coord) v :=
    (amode_spectral_slot 0 v).1
  have h1 : Amode (slotMat (cast24 E2coord) v) = ((2 : ℚ) : ℝ) • slotMat (cast24 E2coord) v :=
    (amode_spectral_slot 1 v).1
  have h2 : Amode (slotMat (cast24 Em1coord) v) = ((-1 : ℚ) : ℝ) • slotMat (cast24 Em1coord) v :=
    (amode_spectral_slot 2 v).1
  have h3 : Amode (slotMat (cast24 Em2coord) v) = ((-2 : ℚ) : ℝ) • slotMat (cast24 Em2coord) v :=
    (amode_spectral_slot 3 v).1
  calc Amode v
    _ = Amode (slotMat (cast24 E1coord) v + slotMat (cast24 E2coord) v +
          slotMat (cast24 Em1coord) v + slotMat (cast24 Em2coord) v) :=
        congrArg Amode (slot_resolution v).symm
    _ = Amode (slotMat (cast24 E1coord) v) + Amode (slotMat (cast24 E2coord) v) +
          Amode (slotMat (cast24 Em1coord) v) + Amode (slotMat (cast24 Em2coord) v) := by
        rw [map_add, map_add, map_add]
    _ = ((1 : ℚ) : ℝ) • slotMat (cast24 E1coord) v + ((2 : ℚ) : ℝ) • slotMat (cast24 E2coord) v +
          ((-1 : ℚ) : ℝ) • slotMat (cast24 Em1coord) v + ((-2 : ℚ) : ℝ) • slotMat (cast24 Em2coord) v := by
        rw [h0, h1, h2, h3]
    _ = slotMat (cast24 E1coord) v + (2 : ℝ) • slotMat (cast24 E2coord) v -
          slotMat (cast24 Em1coord) v - (2 : ℝ) • slotMat (cast24 Em2coord) v := by
        rw [show ((1 : ℚ) : ℝ) = 1 by norm_num, show ((2 : ℚ) : ℝ) = 2 by norm_num,
          show ((-1 : ℚ) : ℝ) = -1 by norm_num, show ((-2 : ℚ) : ℝ) = -(2 : ℝ) by norm_num,
          one_smul, neg_one_smul, neg_smul, ← sub_eq_add_neg, ← sub_eq_add_neg]

end MWLitModeSpectralResolution856
