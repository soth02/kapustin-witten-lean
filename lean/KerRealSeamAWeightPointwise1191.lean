import KerRealSectorTwoSeamAdapter1183

/-!
# J10 seam (a) unit SA7b (1191): the pointwise weight bound `y · h · |P| ≤ e^M` on `H`

Port of accepted Written 1172 (C.1) (kerreal-j10fibre-1172-03076c PROOF.md). Target: the accepted
contract unit `KerRealSeamAPort1186.SA7b_stmt` (src/KerRealSeamAPortContract1186.lean:147-153); this
module does NOT import the contract (the check unit matches it).

Route (no division, so strand lines need no case split):
* `polySq_eq_rho_prod1191` : `Pr² + Pi² = ρ₊² ρ₋²` with `ρ₊² = (x - a)² + w²`, `ρ₋² = (x + a)² + w²`
  (`P = factor (a,0) · factor (-a,0)`, `x = z 0`, `w = z 1` via `insertTime 0 z = Fin.cons 0 z`);
* `sqrt_polySq_le_strand1191` : `√(Pr² + Pi²) ≤ R₊ R₋` (`R₊² R₋² - ρ₊² ρ₋² = y²(2a² + 2x² + 2w² + y²) ≥ 0`);
* the lower half of `WeightBound`, `e^(-M) y R₊ R₋ ≤ e^U`, gives `y R₊ R₋ ≤ e^M e^U`; multiply by `e^(-U)`.
-/

set_option autoImplicit false

namespace KerRealSeamAWeightPointwise1191

/-- `Pr² + Pi²` at `insertTime 0 z` is the product of the squared planar strand distances. -/
theorem polySq_eq_rho_prod1191 (d : KWTargetApproximation.Data) (z : KWA3StaticSlices.SpatialPoint) :
    (KWTargetApproximation.Pr d (KWA3StaticSlices.insertTime 0 z)) ^ 2 +
        (KWTargetApproximation.Pi d (KWA3StaticSlices.insertTime 0 z)) ^ 2 =
      ((z 0 - d.a) ^ 2 + z 1 ^ 2) * ((z 0 - -d.a) ^ 2 + z 1 ^ 2) := by
  have e1 : KWA3StaticSlices.insertTime 0 z 1 = z 0 := rfl
  have e2 : KWA3StaticSlices.insertTime 0 z 2 = z 1 := rfl
  simp only [KWTargetApproximation.Pr, KWTargetApproximation.Pi, KWScalarCoordinateBridge.polyRe,
    KWScalarCoordinateBridge.polyIm, KWComplexRootPotential.polynomial, KWComplexRootPotential.factor,
    KWTargetApproximation.roots, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, e1, e2]
  simp only [mul_one, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- `|P| = ρ₊ ρ₋ ≤ R₊ R₋` at every spatial point (no sign condition on `z 2` needed). -/
theorem sqrt_polySq_le_strand1191 (d : KWTargetApproximation.Data) (z : KWA3StaticSlices.SpatialPoint) :
    Real.sqrt ((KWTargetApproximation.Pr d (KWA3StaticSlices.insertTime 0 z)) ^ 2 +
        (KWTargetApproximation.Pi d (KWA3StaticSlices.insertTime 0 z)) ^ 2) ≤
      KWSequential713.strandRadius d.a z * KWSequential713.strandRadius (-d.a) z := by
  rw [polySq_eq_rho_prod1191]
  unfold KWSequential713.strandRadius
  have hA : 0 ≤ (z 0 - d.a) ^ 2 + z 1 ^ 2 := by positivity
  have hB : 0 ≤ (z 0 - -d.a) ^ 2 + z 1 ^ 2 := by positivity
  rw [← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  nlinarith [mul_nonneg hA (sq_nonneg (z 2)), mul_nonneg hB (sq_nonneg (z 2)),
    mul_nonneg (sq_nonneg (z 2)) (sq_nonneg (z 2))]

/-- SA7b (1172 (C.1)): from the S2 weight bound, `y · h · |P| ≤ e^M` at EVERY point of `H`,
strand lines included. Type: the contract's `KerRealSeamAPort1186.SA7b_stmt`, unfolded. -/
theorem seamA_SA7b_weightPointwise1191 :
    ∀ (d : KWTargetApproximation.Data) (M : ℝ),
      KWSequential713.WeightBound d.a M
          (fun z => Real.exp (KWTargetApproximation.U d (KWA3StaticSlices.insertTime 0 z))) →
      ∀ z ∈ KWA3SliceCore.spatialH,
        z 2 * (Real.exp (-KWTargetApproximation.U d (KWA3StaticSlices.insertTime 0 z)) *
          Real.sqrt ((KWTargetApproximation.Pr d (KWA3StaticSlices.insertTime 0 z)) ^ 2 +
            (KWTargetApproximation.Pi d (KWA3StaticSlices.insertTime 0 z)) ^ 2)) ≤ Real.exp M := by
  intro d M hW z hz
  have hy : 0 < z 2 := hz
  obtain ⟨_, _, hpt⟩ := hW
  have hlow : Real.exp (-M) * z 2 * KWSequential713.strandRadius d.a z *
      KWSequential713.strandRadius (-d.a) z ≤
        Real.exp (KWTargetApproximation.U d (KWA3StaticSlices.insertTime 0 z)) := (hpt z hz).1
  have hS := sqrt_polySq_le_strand1191 d z
  set u := KWTargetApproximation.U d (KWA3StaticSlices.insertTime 0 z) with hu
  set Rp := KWSequential713.strandRadius d.a z with hRp
  set Rm := KWSequential713.strandRadius (-d.a) z with hRm
  have hMM : Real.exp M * Real.exp (-M) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have huu : Real.exp (-u) * Real.exp u = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have key : z 2 * (Rp * Rm) ≤ Real.exp M * Real.exp u := by
    have h1 := mul_le_mul_of_nonneg_left hlow (Real.exp_pos M).le
    have e : Real.exp M * (Real.exp (-M) * z 2 * Rp * Rm) = z 2 * (Rp * Rm) := by
      calc Real.exp M * (Real.exp (-M) * z 2 * Rp * Rm)
          = (Real.exp M * Real.exp (-M)) * (z 2 * (Rp * Rm)) := by ring
        _ = z 2 * (Rp * Rm) := by rw [hMM, one_mul]
    linarith
  calc z 2 * (Real.exp (-u) * Real.sqrt _)
      = Real.exp (-u) * (z 2 * Real.sqrt _) := by ring
    _ ≤ Real.exp (-u) * (z 2 * (Rp * Rm)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS hy.le) (Real.exp_pos _).le
    _ ≤ Real.exp (-u) * (Real.exp M * Real.exp u) :=
        mul_le_mul_of_nonneg_left key (Real.exp_pos _).le
    _ = (Real.exp (-u) * Real.exp u) * Real.exp M := by ring
    _ = Real.exp M := by rw [huu, one_mul]

end KerRealSeamAWeightPointwise1191
