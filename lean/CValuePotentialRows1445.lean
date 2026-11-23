import Input2ChargeOnePotentialClifford269

set_option autoImplicit false

open KWStaticKWAlgebra KWA3TransverseSymmetry Input2ChargeOnePotentialClifford269

namespace Input2CValuePotential410.RealRows

set_option maxHeartbeats 800000 in
/-- Row 0 of `potential_rotation_covariance_rows03`. -/
theorem potential_rotation_covariance_row0 (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1)
    (D : Vec → Vec)
    (hD : ∀ v : Vec, D v = ![v 0, (c ^ 2 - s ^ 2) * v 1 - (2 * s * c) * v 2,
      (2 * s * c) * v 1 + (c ^ 2 - s ^ 2) * v 2])
    (Gr : (Fin 8 → Vec) → (Fin 8 → Vec))
    (hGr : ∀ w : Fin 8 → Vec, Gr w = ![D (w 0), D (c • w 1 - s • w 2), D (s • w 1 + c • w 2),
      D (w 3), D (w 4), D (c • w 5 - s • w 6), D (s • w 5 + c • w 6), D (w 7)])
    (a b g2 h p q : ℝ) (w : Fin 8 → Vec) :
    reconstructedPotential ![c * a - s * b, s * a + c * b, g2] h (c * p - s * q) (s * p + c * q)
        (Gr w) 0 =
      Gr (reconstructedPotential ![a, b, g2] h p q w) 0 := by
  rw [pot_closed_row0 (c * a - s * b) (s * a + c * b) g2 h (c * p - s * q) (s * p + c * q) (Gr w),
    hGr w, hGr (reconstructedPotential ![a, b, g2] h p q w),
    pot_closed_row0 a b g2 h p q w, pot_closed_row1 a b g2 h p q w,
    pot_closed_row2 a b g2 h p q w, pot_closed_row3 a b g2 h p q w]
  simp only [hD]
  funext k
  fin_cases k
  · simp [Matrix.vecHead, Matrix.vecTail, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
      linear_combination (h*(c^2 + s^2 + 1)*(p*(w 5 2) - p*(w 6 1) - q*(w 5 1) - q*(w 6 2))) * hcs
  · simp [Matrix.vecHead, Matrix.vecTail, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
      linear_combination (a*c^2*(w 2 2) + 2*a*c*s*(w 2 1) - a*s^2*(w 2 2) - b*c^2*(w 1 2) - 2*b*c*s*(w 1 1) + b*s^2*(w 1 2)) * hcs
  · simp [Matrix.vecHead, Matrix.vecTail, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
      linear_combination (-a*c^2*(w 2 1) + 2*a*c*s*(w 2 2) + a*s^2*(w 2 1) + b*c^2*(w 1 1) - 2*b*c*s*(w 1 2) - b*s^2*(w 1 1)) * hcs

set_option maxHeartbeats 800000 in
/-- Row 1 of `potential_rotation_covariance_rows03`. -/
theorem potential_rotation_covariance_row1 (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1)
    (D : Vec → Vec)
    (hD : ∀ v : Vec, D v = ![v 0, (c ^ 2 - s ^ 2) * v 1 - (2 * s * c) * v 2,
      (2 * s * c) * v 1 + (c ^ 2 - s ^ 2) * v 2])
    (Gr : (Fin 8 → Vec) → (Fin 8 → Vec))
    (hGr : ∀ w : Fin 8 → Vec, Gr w = ![D (w 0), D (c • w 1 - s • w 2), D (s • w 1 + c • w 2),
      D (w 3), D (w 4), D (c • w 5 - s • w 6), D (s • w 5 + c • w 6), D (w 7)])
    (a b g2 h p q : ℝ) (w : Fin 8 → Vec) :
    reconstructedPotential ![c * a - s * b, s * a + c * b, g2] h (c * p - s * q) (s * p + c * q)
        (Gr w) 1 =
      Gr (reconstructedPotential ![a, b, g2] h p q w) 1 := by
  rw [pot_closed_row1 (c * a - s * b) (s * a + c * b) g2 h (c * p - s * q) (s * p + c * q) (Gr w),
    hGr w, hGr (reconstructedPotential ![a, b, g2] h p q w),
    pot_closed_row0 a b g2 h p q w, pot_closed_row1 a b g2 h p q w,
    pot_closed_row2 a b g2 h p q w, pot_closed_row3 a b g2 h p q w]
  simp only [hD]
  funext k
  fin_cases k
  · simp [Matrix.vecHead, Matrix.vecTail, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
      linear_combination (h*(-c*p*(w 3 1) + c*p*(w 4 2) - c*q*(w 3 2) - c*q*(w 4 1) + p*s*(w 3 2) + p*s*(w 4 1) - q*s*(w 3 1) + q*s*(w 4 2))) * hcs
  · simp [Matrix.vecHead, Matrix.vecTail, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
      linear_combination (-h*(c*p*(w 3 0) + c*q*(w 4 0) + p*s*(w 4 0) - q*s*(w 3 0))) * hcs
  · simp [Matrix.vecHead, Matrix.vecTail, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
      linear_combination (-h*(-c*p*(w 4 0) + c*q*(w 3 0) + p*s*(w 3 0) + q*s*(w 4 0))) * hcs

set_option maxHeartbeats 800000 in
/-- Row 2 of `potential_rotation_covariance_rows03`. -/
theorem potential_rotation_covariance_row2 (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1)
    (D : Vec → Vec)
    (hD : ∀ v : Vec, D v = ![v 0, (c ^ 2 - s ^ 2) * v 1 - (2 * s * c) * v 2,
      (2 * s * c) * v 1 + (c ^ 2 - s ^ 2) * v 2])
    (Gr : (Fin 8 → Vec) → (Fin 8 → Vec))
    (hGr : ∀ w : Fin 8 → Vec, Gr w = ![D (w 0), D (c • w 1 - s • w 2), D (s • w 1 + c • w 2),
      D (w 3), D (w 4), D (c • w 5 - s • w 6), D (s • w 5 + c • w 6), D (w 7)])
    (a b g2 h p q : ℝ) (w : Fin 8 → Vec) :
    reconstructedPotential ![c * a - s * b, s * a + c * b, g2] h (c * p - s * q) (s * p + c * q)
        (Gr w) 2 =
      Gr (reconstructedPotential ![a, b, g2] h p q w) 2 := by
  rw [pot_closed_row2 (c * a - s * b) (s * a + c * b) g2 h (c * p - s * q) (s * p + c * q) (Gr w),
    hGr w, hGr (reconstructedPotential ![a, b, g2] h p q w),
    pot_closed_row0 a b g2 h p q w, pot_closed_row1 a b g2 h p q w,
    pot_closed_row2 a b g2 h p q w, pot_closed_row3 a b g2 h p q w]
  simp only [hD]
  funext k
  fin_cases k
  · simp [Matrix.vecHead, Matrix.vecTail, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
      linear_combination (-h*(c*p*(w 3 2) + c*p*(w 4 1) - c*q*(w 3 1) + c*q*(w 4 2) + p*s*(w 3 1) - p*s*(w 4 2) + q*s*(w 3 2) + q*s*(w 4 1))) * hcs
  · simp [Matrix.vecHead, Matrix.vecTail, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
      linear_combination (h*(-c*p*(w 4 0) + c*q*(w 3 0) + p*s*(w 3 0) + q*s*(w 4 0))) * hcs
  · simp [Matrix.vecHead, Matrix.vecTail, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
      linear_combination (-h*(c*p*(w 3 0) + c*q*(w 4 0) + p*s*(w 4 0) - q*s*(w 3 0))) * hcs

set_option maxHeartbeats 800000 in
/-- Row 3 of `potential_rotation_covariance_rows03`. -/
theorem potential_rotation_covariance_row3 (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1)
    (D : Vec → Vec)
    (hD : ∀ v : Vec, D v = ![v 0, (c ^ 2 - s ^ 2) * v 1 - (2 * s * c) * v 2,
      (2 * s * c) * v 1 + (c ^ 2 - s ^ 2) * v 2])
    (Gr : (Fin 8 → Vec) → (Fin 8 → Vec))
    (hGr : ∀ w : Fin 8 → Vec, Gr w = ![D (w 0), D (c • w 1 - s • w 2), D (s • w 1 + c • w 2),
      D (w 3), D (w 4), D (c • w 5 - s • w 6), D (s • w 5 + c • w 6), D (w 7)])
    (a b g2 h p q : ℝ) (w : Fin 8 → Vec) :
    reconstructedPotential ![c * a - s * b, s * a + c * b, g2] h (c * p - s * q) (s * p + c * q)
        (Gr w) 3 =
      Gr (reconstructedPotential ![a, b, g2] h p q w) 3 := by
  rw [pot_closed_row3 (c * a - s * b) (s * a + c * b) g2 h (c * p - s * q) (s * p + c * q) (Gr w),
    hGr w, hGr (reconstructedPotential ![a, b, g2] h p q w),
    pot_closed_row0 a b g2 h p q w, pot_closed_row1 a b g2 h p q w,
    pot_closed_row2 a b g2 h p q w, pot_closed_row3 a b g2 h p q w]
  simp only [hD]
  funext k
  fin_cases k
  · simp [Matrix.vecHead, Matrix.vecTail, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
      linear_combination (h*(c^2 + s^2 + 1)*(p*(w 1 1) + p*(w 2 2) + q*(w 1 2) - q*(w 2 1))) * hcs
  · simp [Matrix.vecHead, Matrix.vecTail, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
      linear_combination (-a*c^2*(w 5 2) - 2*a*c*s*(w 5 1) + a*s^2*(w 5 2) - b*c^2*(w 6 2) - 2*b*c*s*(w 6 1) + b*s^2*(w 6 2)) * hcs
  · simp [Matrix.vecHead, Matrix.vecTail, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
      linear_combination (a*c^2*(w 5 1) - 2*a*c*s*(w 5 2) - a*s^2*(w 5 1) + b*c^2*(w 6 1) - 2*b*c*s*(w 6 2) - b*s^2*(w 6 1)) * hcs

set_option maxHeartbeats 800000 in
theorem potential_rotation_covariance_row4 (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1)
    (D : Vec → Vec)
    (hD : ∀ v : Vec, D v = ![v 0, (c ^ 2 - s ^ 2) * v 1 - (2 * s * c) * v 2,
      (2 * s * c) * v 1 + (c ^ 2 - s ^ 2) * v 2])
    (Gr : (Fin 8 → Vec) → (Fin 8 → Vec))
    (hGr : ∀ w : Fin 8 → Vec, Gr w = ![D (w 0), D (c • w 1 - s • w 2), D (s • w 1 + c • w 2),
      D (w 3), D (w 4), D (c • w 5 - s • w 6), D (s • w 5 + c • w 6), D (w 7)])
    (a b g2 h p q : ℝ) (w : Fin 8 → Vec) :
    reconstructedPotential ![c * a - s * b, s * a + c * b, g2] h (c * p - s * q) (s * p + c * q)
        (Gr w) 4 =
      Gr (reconstructedPotential ![a, b, g2] h p q w) 4 := by
  have hc2 : c ^ 2 = 1 - s ^ 2 := by linarith
  have hc3 : c ^ 3 = c * (1 - s ^ 2) := by calc
    c ^ 3 = c * c ^ 2 := by ring
    _ = c * (1 - s ^ 2) := by rw [hc2]
  have hc4 : c ^ 4 = (1 - s ^ 2) ^ 2 := by calc
    c ^ 4 = (c ^ 2) ^ 2 := by ring
    _ = (1 - s ^ 2) ^ 2 := by rw [hc2]
  funext k
  fin_cases k <;>
    simp [hGr, hD, pot_closed_row0, pot_closed_row1, pot_closed_row2,
      pot_closed_row3, pot_closed_row4, pot_closed_row5, pot_closed_row6,
      pot_closed_row7] <;>
    ring_nf <;> simp only [hc4, hc3, hc2] <;> ring

set_option maxHeartbeats 800000 in
theorem potential_rotation_covariance_row5 (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1)
    (D : Vec → Vec)
    (hD : ∀ v : Vec, D v = ![v 0, (c ^ 2 - s ^ 2) * v 1 - (2 * s * c) * v 2,
      (2 * s * c) * v 1 + (c ^ 2 - s ^ 2) * v 2])
    (Gr : (Fin 8 → Vec) → (Fin 8 → Vec))
    (hGr : ∀ w : Fin 8 → Vec, Gr w = ![D (w 0), D (c • w 1 - s • w 2), D (s • w 1 + c • w 2),
      D (w 3), D (w 4), D (c • w 5 - s • w 6), D (s • w 5 + c • w 6), D (w 7)])
    (a b g2 h p q : ℝ) (w : Fin 8 → Vec) :
    reconstructedPotential ![c * a - s * b, s * a + c * b, g2] h (c * p - s * q) (s * p + c * q)
        (Gr w) 5 =
      Gr (reconstructedPotential ![a, b, g2] h p q w) 5 := by
  have hc2 : c ^ 2 = 1 - s ^ 2 := by linarith
  have hc3 : c ^ 3 = c * (1 - s ^ 2) := by calc
    c ^ 3 = c * c ^ 2 := by ring
    _ = c * (1 - s ^ 2) := by rw [hc2]
  have hc4 : c ^ 4 = (1 - s ^ 2) ^ 2 := by calc
    c ^ 4 = (c ^ 2) ^ 2 := by ring
    _ = (1 - s ^ 2) ^ 2 := by rw [hc2]
  funext k
  fin_cases k <;>
    simp [hGr, hD, pot_closed_row0, pot_closed_row1, pot_closed_row2,
      pot_closed_row3, pot_closed_row4, pot_closed_row5, pot_closed_row6,
      pot_closed_row7] <;>
    ring_nf <;> simp only [hc4, hc3, hc2] <;> ring

set_option maxHeartbeats 800000 in
theorem potential_rotation_covariance_row6 (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1)
    (D : Vec → Vec)
    (hD : ∀ v : Vec, D v = ![v 0, (c ^ 2 - s ^ 2) * v 1 - (2 * s * c) * v 2,
      (2 * s * c) * v 1 + (c ^ 2 - s ^ 2) * v 2])
    (Gr : (Fin 8 → Vec) → (Fin 8 → Vec))
    (hGr : ∀ w : Fin 8 → Vec, Gr w = ![D (w 0), D (c • w 1 - s • w 2), D (s • w 1 + c • w 2),
      D (w 3), D (w 4), D (c • w 5 - s • w 6), D (s • w 5 + c • w 6), D (w 7)])
    (a b g2 h p q : ℝ) (w : Fin 8 → Vec) :
    reconstructedPotential ![c * a - s * b, s * a + c * b, g2] h (c * p - s * q) (s * p + c * q)
        (Gr w) 6 =
      Gr (reconstructedPotential ![a, b, g2] h p q w) 6 := by
  have hc2 : c ^ 2 = 1 - s ^ 2 := by linarith
  have hc3 : c ^ 3 = c * (1 - s ^ 2) := by calc
    c ^ 3 = c * c ^ 2 := by ring
    _ = c * (1 - s ^ 2) := by rw [hc2]
  have hc4 : c ^ 4 = (1 - s ^ 2) ^ 2 := by calc
    c ^ 4 = (c ^ 2) ^ 2 := by ring
    _ = (1 - s ^ 2) ^ 2 := by rw [hc2]
  funext k
  fin_cases k <;>
    simp [hGr, hD, pot_closed_row0, pot_closed_row1, pot_closed_row2,
      pot_closed_row3, pot_closed_row4, pot_closed_row5, pot_closed_row6,
      pot_closed_row7] <;>
    ring_nf <;> simp only [hc4, hc3, hc2] <;> ring

set_option maxHeartbeats 800000 in
theorem potential_rotation_covariance_row7 (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1)
    (D : Vec → Vec)
    (hD : ∀ v : Vec, D v = ![v 0, (c ^ 2 - s ^ 2) * v 1 - (2 * s * c) * v 2,
      (2 * s * c) * v 1 + (c ^ 2 - s ^ 2) * v 2])
    (Gr : (Fin 8 → Vec) → (Fin 8 → Vec))
    (hGr : ∀ w : Fin 8 → Vec, Gr w = ![D (w 0), D (c • w 1 - s • w 2), D (s • w 1 + c • w 2),
      D (w 3), D (w 4), D (c • w 5 - s • w 6), D (s • w 5 + c • w 6), D (w 7)])
    (a b g2 h p q : ℝ) (w : Fin 8 → Vec) :
    reconstructedPotential ![c * a - s * b, s * a + c * b, g2] h (c * p - s * q) (s * p + c * q)
        (Gr w) 7 =
      Gr (reconstructedPotential ![a, b, g2] h p q w) 7 := by
  have hc2 : c ^ 2 = 1 - s ^ 2 := by linarith
  have hc3 : c ^ 3 = c * (1 - s ^ 2) := by calc
    c ^ 3 = c * c ^ 2 := by ring
    _ = c * (1 - s ^ 2) := by rw [hc2]
  have hc4 : c ^ 4 = (1 - s ^ 2) ^ 2 := by calc
    c ^ 4 = (c ^ 2) ^ 2 := by ring
    _ = (1 - s ^ 2) ^ 2 := by rw [hc2]
  funext k
  fin_cases k <;>
    simp [hGr, hD, pot_closed_row0, pot_closed_row1, pot_closed_row2,
      pot_closed_row3, pot_closed_row4, pot_closed_row5, pot_closed_row6,
      pot_closed_row7] <;>
    ring_nf <;> simp only [hc4, hc3, hc2] <;> ring

end Input2CValuePotential410.RealRows
