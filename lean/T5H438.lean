import Bridge416

/-!
# Job energy-stepc3-t5higgs-lean-438 (ENERGY-STEPC3-T5HIGGS-Lean)

* (b) `Pr_eq`, `Pi_eq`: at `insertTime 0 z`, `Pr + i Pi = c zeta + zeta^2` (`c = 2p`, `p = center d j`);
  `dPhi1_eq`, `dPhi2_eq`: the Higgs slots 1-2 of `dPhi` are `(0, Re D, Im D)` and `(0, -Im D, Re D)`,
  `D = e^{-u} (c zeta + zeta^2) - c zeta / (|c| y R)`.
* (c) `exp_neg_sub_one_le`: `|e^{-h} - 1| <= 2|h|` for `|h| <= 1/2`; `phase_le`; `key_bound`:
  `y |D| <= 2 eta + 2|zeta|/|c|` on `zeta != 0` from the `FBound` clause.
* (d) `T5Higgs_holds`, `PT392_of_P7GradE_only`, `knotSmall083_of_P7GradE_only`.
-/

set_option autoImplicit false

noncomputable section

namespace KWEnergyStepC3T5Higgs438

open KWEnergyStepC3S10Lean298 KWEnergyStepC3AK083N361 KWEnergyStepC3SeamSmall379 KWEnergyStepC3PtDiff402
open KWEnergyStepC3PT392Bridge416 KWStaticKWAlgebra KWKnotModel110

/-- `zeta = (x - p) + i w` at a spatial point. -/
def zet (p : ℝ) (z : KWA3StaticSlices.SpatialPoint) : ℂ := ⟨z 0 - p, z 1⟩

/-- `c zeta + zeta^2`, `c = 2p`. -/
def Pc (p : ℝ) (z : KWA3StaticSlices.SpatialPoint) : ℂ := ((2 * p : ℝ) : ℂ) * zet p z + zet p z ^ 2

/-- `D = e^{-u} (c zeta + zeta^2) - c zeta / (|c| y R)`, by components. -/
def Dc (d : KWTargetApproximation.Data) (p : ℝ) (z : KWA3StaticSlices.SpatialPoint) : ℂ :=
  ⟨Real.exp (-d.scalar (qOf z)) * (Pc p z).re - 2 * p * (z 0 - p) / (|2 * p| * (z 2 * knotR p z)),
    Real.exp (-d.scalar (qOf z)) * (Pc p z).im - 2 * p * z 1 / (|2 * p| * (z 2 * knotR p z))⟩

theorem Dc_eq (d : KWTargetApproximation.Data) (p : ℝ) (z : KWA3StaticSlices.SpatialPoint) :
    Dc d p z = (Real.exp (-d.scalar (qOf z)) : ℂ) * Pc p z -
      ((2 * p / (|2 * p| * (z 2 * knotR p z)) : ℝ) : ℂ) * zet p z := by
  apply Complex.ext <;>
    simp only [Dc, zet, Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul] <;> ring

theorem center_sq (d : KWTargetApproximation.Data) (j : Fin 2) :
    KWTargetApproximation.center d j ^ 2 = d.a ^ 2 := by
  unfold KWTargetApproximation.center; split_ifs <;> ring

theorem poly_eq (d : KWTargetApproximation.Data) (x w : ℝ) :
    KWComplexRootPotential.polynomial (KWTargetApproximation.roots d) x w =
      (⟨x, w⟩ : ℂ) ^ 2 - (d.a : ℂ) ^ 2 := by
  apply Complex.ext <;>
    simp [KWComplexRootPotential.polynomial, KWComplexRootPotential.factor, KWTargetApproximation.roots,
      pow_two] <;> ring

theorem sq_sub_eq (d : KWTargetApproximation.Data) (j : Fin 2) (z : KWA3StaticSlices.SpatialPoint) :
    (⟨z 0, z 1⟩ : ℂ) ^ 2 - (d.a : ℂ) ^ 2 = Pc (KWTargetApproximation.center d j) z := by
  have h := center_sq d j
  apply Complex.ext <;> simp [Pc, zet, pow_two]
  · linear_combination h
  · ring

/-- **(b)** Higgs-slot identification at `insertTime 0 z`: `Pr = Re (c zeta + zeta^2)`. -/
theorem Pr_eq (d : KWTargetApproximation.Data) (j : Fin 2) (z : KWA3StaticSlices.SpatialPoint) :
    KWTargetApproximation.Pr d (KWA3StaticSlices.insertTime 0 z) = (Pc (KWTargetApproximation.center d j) z).re := by
  rw [← sq_sub_eq d j z, ← poly_eq]
  rfl

/-- **(b)** `Pi = Im (c zeta + zeta^2)`. -/
theorem Pi_eq (d : KWTargetApproximation.Data) (j : Fin 2) (z : KWA3StaticSlices.SpatialPoint) :
    KWTargetApproximation.Pi d (KWA3StaticSlices.insertTime 0 z) = (Pc (KWTargetApproximation.center d j) z).im := by
  rw [← sq_sub_eq d j z, ← poly_eq]
  rfl

theorem higgs_eq (d : KWTargetApproximation.Data) (j : Fin 2) (z : KWA3StaticSlices.SpatialPoint) :
    (KWA3StaticSlices.staticSliceBackground d).2 z =
      staticPhi (Real.exp (-d.scalar (qOf z))) (Pc (KWTargetApproximation.center d j) z).re
        (Pc (KWTargetApproximation.center d j) z).im
        (fun i => KWStaticKWReconstruction.gradient (KWTargetApproximation.U d) i
          (KWA3StaticSlices.insertTime 0 z)) := by
  rw [← Pr_eq d j z, ← Pi_eq d j z]
  rfl

/-- **(b)** slot 1 of `dPhi`. -/
theorem dPhi1_eq (d : KWTargetApproximation.Data) (j : Fin 2) (z : KWA3StaticSlices.SpatialPoint) :
    dPhi d (KWTargetApproximation.center d j) z 1 =
      ![0, (Dc d (KWTargetApproximation.center d j) z).re, (Dc d (KWTargetApproximation.center d j) z).im] := by
  unfold dPhi
  rw [higgs_eq d j z]
  funext k
  fin_cases k <;> simp [staticPhi, knotPhi, knotC, Dc] <;> ring

/-- **(b)** slot 2 of `dPhi`. -/
theorem dPhi2_eq (d : KWTargetApproximation.Data) (j : Fin 2) (z : KWA3StaticSlices.SpatialPoint) :
    dPhi d (KWTargetApproximation.center d j) z 2 =
      ![0, -(Dc d (KWTargetApproximation.center d j) z).im, (Dc d (KWTargetApproximation.center d j) z).re] := by
  unfold dPhi
  rw [higgs_eq d j z]
  funext k
  fin_cases k <;> simp [staticPhi, knotPhi, knotC, Dc] <;> ring

theorem abs_slot_le (d : KWTargetApproximation.Data) (j : Fin 2) (z : KWA3StaticSlices.SpatialPoint)
    (i : Fin 4) (hi : i = 1 ∨ i = 2) (k : Fin 3) :
    |dPhi d (KWTargetApproximation.center d j) z i k| ≤ ‖Dc d (KWTargetApproximation.center d j) z‖ := by
  have hre := Complex.abs_re_le_norm (Dc d (KWTargetApproximation.center d j) z)
  have him := Complex.abs_im_le_norm (Dc d (KWTargetApproximation.center d j) z)
  have h0 := norm_nonneg (Dc d (KWTargetApproximation.center d j) z)
  rcases hi with rfl | rfl
  · rw [dPhi1_eq]; fin_cases k <;> simp [hre, him, h0]
  · rw [dPhi2_eq]; fin_cases k <;> simp [hre, him, h0, abs_neg]

/-! ## (c) the analytic estimates -/

/-- **(c)** `|e^{-h} - 1| ≤ 2|h|` for `|h| ≤ 1/2`. -/
theorem exp_neg_sub_one_le (h : ℝ) (hh : |h| ≤ 1 / 2) : |Real.exp (-h) - 1| ≤ 2 * |h| := by
  have := Real.abs_exp_sub_one_le (x := -h) (by rw [abs_neg]; linarith)
  rwa [abs_neg] at this

/-- Phase comparison: `|A/|A| - B/|B|| ≤ 2|A - B|/|B|`. -/
theorem phase_le (A B : ℂ) (hA : A ≠ 0) (hB : B ≠ 0) :
    ‖((‖A‖⁻¹ : ℝ) : ℂ) * A - ((‖B‖⁻¹ : ℝ) : ℂ) * B‖ ≤ 2 * ‖A - B‖ / ‖B‖ := by
  have hA' : 0 < ‖A‖ := norm_pos_iff.mpr hA
  have hB' : 0 < ‖B‖ := norm_pos_iff.mpr hB
  have e : ((‖A‖⁻¹ : ℝ) : ℂ) * A - ((‖B‖⁻¹ : ℝ) : ℂ) * B =
      ((‖A‖⁻¹ - ‖B‖⁻¹ : ℝ) : ℂ) * A + ((‖B‖⁻¹ : ℝ) : ℂ) * (A - B) := by push_cast; ring
  rw [e]
  refine le_trans (norm_add_le _ _) ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hB')]
  have h1 : |‖A‖⁻¹ - ‖B‖⁻¹| * ‖A‖ = |‖B‖ - ‖A‖| / ‖B‖ := by
    rw [show ‖A‖⁻¹ - ‖B‖⁻¹ = (‖B‖ - ‖A‖) / (‖A‖ * ‖B‖) by field_simp, abs_div,
      abs_of_pos (mul_pos hA' hB')]
    field_simp
    ring
  have h2 : |‖B‖ - ‖A‖| ≤ ‖A - B‖ := by rw [abs_sub_comm]; exact abs_norm_sub_norm_le A B
  rw [h1]
  have h3 : |‖B‖ - ‖A‖| / ‖B‖ ≤ ‖A - B‖ / ‖B‖ := div_le_div_of_nonneg_right h2 hB'.le
  have h4 : ‖B‖⁻¹ * ‖A - B‖ = ‖A - B‖ / ‖B‖ := by ring
  rw [h4]
  linarith [show 2 * ‖A - B‖ / ‖B‖ = ‖A - B‖ / ‖B‖ + ‖A - B‖ / ‖B‖ by ring]

/-- **(c)** the Higgs-slot bound on `zeta ≠ 0` from the `FBound` clause. -/
theorem key_bound (c : ℝ) (hc : c ≠ 0) (ζ P : ℂ) (hζ : ζ ≠ 0) (hP : P = (c : ℂ) * ζ + ζ ^ 2) (hPne : P ≠ 0)
    (y R u η : ℝ) (hy : 0 < y) (hRz : ‖ζ‖ ≤ R)
    (hF : |u - Real.log ‖P / ζ‖ - Real.log (y * R)| ≤ η) (hη1 : η ≤ 1 / 2) :
    y * ‖(Real.exp (-u) : ℂ) * P - ((c / (|c| * (y * R)) : ℝ) : ℂ) * ζ‖ ≤ 2 * η + 2 * ‖ζ‖ / |c| := by
  set h := u - Real.log ‖P / ζ‖ - Real.log (y * R) with hh
  have hPn : 0 < ‖P‖ := norm_pos_iff.mpr hPne
  have hzn : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ
  have hR : 0 < R := lt_of_lt_of_le hzn hRz
  have hc' : 0 < |c| := abs_pos.mpr hc
  have hPz : 0 < ‖P / ζ‖ := by rw [norm_div]; positivity
  have hE : Real.exp (-u) = Real.exp (-h) * ‖ζ‖ / (‖P‖ * (y * R)) := by
    have e1 : -u = -h - Real.log ‖P / ζ‖ - Real.log (y * R) := by rw [hh]; ring
    rw [e1, Real.exp_sub, Real.exp_sub, Real.exp_log hPz, Real.exp_log (by positivity), norm_div]
    field_simp
  have hcz : ‖(c : ℂ) * ζ‖ = |c| * ‖ζ‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hB : (c : ℂ) * ζ ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hc) hζ
  have hy0 : y ≠ 0 := hy.ne'
  have hR0 : R ≠ 0 := hR.ne'
  have hP0 : ‖P‖ ≠ 0 := hPn.ne'
  have hz0 : ‖ζ‖ ≠ 0 := hzn.ne'
  have hc0 : |c| ≠ 0 := hc'.ne'
  have r1 : y * Real.exp (-u) = ‖ζ‖ / R * ((Real.exp (-h) - 1) * ‖P‖⁻¹ + ‖P‖⁻¹) := by
    rw [hE]; field_simp; ring
  have r2 : y * (c / (|c| * (y * R))) = ‖ζ‖ / R * (‖(c : ℂ) * ζ‖⁻¹ * c) := by
    rw [hcz]; field_simp; ring
  have hid : (y : ℂ) * ((Real.exp (-u) : ℂ) * P - ((c / (|c| * (y * R)) : ℝ) : ℂ) * ζ) =
      ((‖ζ‖ / R : ℝ) : ℂ) * ((((Real.exp (-h) - 1) * ‖P‖⁻¹ : ℝ) : ℂ) * P +
        (((‖P‖⁻¹ : ℝ) : ℂ) * P - ((‖(c : ℂ) * ζ‖⁻¹ : ℝ) : ℂ) * ((c : ℂ) * ζ))) := by
    calc (y : ℂ) * ((Real.exp (-u) : ℂ) * P - ((c / (|c| * (y * R)) : ℝ) : ℂ) * ζ)
        = ((y * Real.exp (-u) : ℝ) : ℂ) * P - ((y * (c / (|c| * (y * R))) : ℝ) : ℂ) * ζ := by
          push_cast; ring
      _ = ((‖ζ‖ / R * ((Real.exp (-h) - 1) * ‖P‖⁻¹ + ‖P‖⁻¹) : ℝ) : ℂ) * P -
          ((‖ζ‖ / R * (‖(c : ℂ) * ζ‖⁻¹ * c) : ℝ) : ℂ) * ζ := by rw [r1, r2]
      _ = _ := by push_cast; ring
  have hphase := phase_le P ((c : ℂ) * ζ) hPne hB
  have hPB : P - (c : ℂ) * ζ = ζ ^ 2 := by rw [hP]; ring
  rw [hPB, hcz, norm_pow] at hphase
  have hph : 2 * ‖ζ‖ ^ 2 / (|c| * ‖ζ‖) = 2 * ‖ζ‖ / |c| := by field_simp; ring
  rw [hph] at hphase
  have hfirst : ‖((((Real.exp (-h) - 1) * ‖P‖⁻¹ : ℝ) : ℂ) * P)‖ = |Real.exp (-h) - 1| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hPn)]
    field_simp
  have hexp := exp_neg_sub_one_le h (by linarith [abs_nonneg h, hF])
  have hsum : ‖(((Real.exp (-h) - 1) * ‖P‖⁻¹ : ℝ) : ℂ) * P +
      (((‖P‖⁻¹ : ℝ) : ℂ) * P - ((‖(c : ℂ) * ζ‖⁻¹ : ℝ) : ℂ) * ((c : ℂ) * ζ))‖ ≤ 2 * η + 2 * ‖ζ‖ / |c| := by
    refine le_trans (norm_add_le _ _) ?_
    rw [hfirst, hcz]
    linarith
  have hratio : 0 ≤ ‖ζ‖ / R ∧ ‖ζ‖ / R ≤ 1 := ⟨by positivity, (div_le_one hR).mpr hRz⟩
  have hlhs : y * ‖(Real.exp (-u) : ℂ) * P - ((c / (|c| * (y * R)) : ℝ) : ℂ) * ζ‖ =
      ‖ζ‖ / R * ‖(((Real.exp (-h) - 1) * ‖P‖⁻¹ : ℝ) : ℂ) * P +
        (((‖P‖⁻¹ : ℝ) : ℂ) * P - ((‖(c : ℂ) * ζ‖⁻¹ : ℝ) : ℂ) * ((c : ℂ) * ζ))‖ := by
    have e : y * ‖(Real.exp (-u) : ℂ) * P - ((c / (|c| * (y * R)) : ℝ) : ℂ) * ζ‖ =
        ‖(y : ℂ) * ((Real.exp (-u) : ℂ) * P - ((c / (|c| * (y * R)) : ℝ) : ℂ) * ζ)‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy]
    rw [e, hid, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hratio.1]
  rw [hlhs]
  have h0 : 0 ≤ 2 * η + 2 * ‖ζ‖ / |c| := le_trans (norm_nonneg _) hsum
  calc ‖ζ‖ / R * _ ≤ 1 * (2 * η + 2 * ‖ζ‖ / |c|) :=
        mul_le_mul hratio.2 hsum (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

/-! ## (d) T5Higgs and the exports -/

theorem zeta_qOf (p : ℝ) (z : KWA3StaticSlices.SpatialPoint) : zeta p (qOf z) = zet p z := rfl

theorem norm_zet_le (p : ℝ) (z : KWA3StaticSlices.SpatialPoint) : ‖zet p z‖ ≤ knotR p z := by
  unfold knotR
  apply Real.le_sqrt_of_sq_le
  rw [← Complex.normSq_eq_norm_sq, zet, Complex.normSq_mk]
  nlinarith [sq_nonneg (z 2)]

theorem abs_two_center (d : KWTargetApproximation.Data) (j : Fin 2) (ha : 0 < d.a) :
    |2 * KWTargetApproximation.center d j| = 2 * d.a := by
  unfold KWTargetApproximation.center
  split_ifs
  · exact abs_of_pos (by positivity)
  · rw [mul_neg, abs_neg]; exact abs_of_pos (by positivity)

/-- **(d)** `T5Higgs d` holds (Bridge416.lean:51-55), with the `zeta = 0` case separately. -/
theorem T5Higgs_holds (d : KWTargetApproximation.Data) : T5Higgs d := by
  intro ha _hSD j dp η hdp hdp4 hη hsum hFB z hzB hz i hi k
  have hc2 := abs_two_center d j ha
  have hRHS : 0 ≤ 2 * (η + 2 * dp / d.a) + dp / d.a := by positivity
  refine le_trans (mul_le_mul_of_nonneg_right (abs_slot_le d j z i hi k) hz.le) ?_
  by_cases hζ : zet (KWTargetApproximation.center d j) z = 0
  · have h0 : Dc d (KWTargetApproximation.center d j) z = 0 := by
      rw [Dc_eq]; simp [Pc, hζ]
    rw [h0, norm_zero, zero_mul]; exact hRHS
  · have hR : knotR (KWTargetApproximation.center d j) z < dp := hzB
    have hζR := norm_zet_le (KWTargetApproximation.center d j) z
    have hζpos : 0 < ‖zet (KWTargetApproximation.center d j) z‖ := norm_pos_iff.mpr hζ
    have hc0 : (2 * KWTargetApproximation.center d j) ≠ 0 := by
      intro h0; rw [h0, abs_zero] at hc2; linarith
    have hPne : Pc (KWTargetApproximation.center d j) z ≠ 0 := by
      intro h0
      have e : ((2 * KWTargetApproximation.center d j : ℝ) : ℂ) * zet (KWTargetApproximation.center d j) z =
          -(zet (KWTargetApproximation.center d j) z ^ 2) := by
        rw [Pc] at h0; linear_combination h0
      have hn := congrArg norm e
      rw [norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs, hc2] at hn
      nlinarith
    have hF := hFB (qOf z) hz (by rw [zeta_qOf]; exact hζ)
      (by rw [Rp_bridge]; exact lt_of_lt_of_le hzB (by linarith))
    rw [show zc (qOf z) = (⟨z 0, z 1⟩ : ℂ) from rfl, sq_sub_eq d j z, zeta_qOf, Rp_bridge] at hF
    have h2dp : 0 ≤ 2 * dp / d.a := by positivity
    have hk := key_bound (2 * KWTargetApproximation.center d j) hc0 (zet (KWTargetApproximation.center d j) z)
      (Pc (KWTargetApproximation.center d j) z) hζ rfl hPne (z 2) (knotR (KWTargetApproximation.center d j) z)
      (d.scalar (qOf z)) η hz hζR hF (by linarith)
    rw [Dc_eq, mul_comm _ (z 2)]
    have h1 : 2 * ‖zet (KWTargetApproximation.center d j) z‖ / |2 * KWTargetApproximation.center d j| ≤ dp / d.a := by
      rw [hc2, div_le_div_iff₀ (by positivity) ha]; nlinarith
    have h2 : 0 ≤ dp / d.a := by positivity
    linarith

/-- **(d) export**: `PT392 d` from `P7GradE d` alone. -/
theorem PT392_of_P7GradE_only (d : KWTargetApproximation.Data) (h7 : P7GradE d) : PT392 d :=
  PT392_of_P7GradE d h7 (T5Higgs_holds d)

/-- **(d) export**: `KnotSmall083 d` from `P7GradE d` and `KnotOutMeas` at both centers. -/
theorem knotSmall083_of_P7GradE_only (d : KWTargetApproximation.Data) (h7 : P7GradE d)
    (hM : ∀ j : Fin 2, KnotOutMeas (KWTargetApproximation.center d j)) : KnotSmall083 d :=
  knotSmall083_of_P7GradE d h7 (T5Higgs_holds d) hM

end KWEnergyStepC3T5Higgs438
