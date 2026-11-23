import Input1Case23Vertical
set_option autoImplicit false
noncomputable section
open KWKerRealSourceBindCore717 KWKerRealRadialBind718 Input1StepBSectors Input1StepAProjection
open Input1Case2Quotient Input1Case23Vertical
namespace Input1Case23Numerators

def multiplier (q : Space) : ℂ := ((-2*q 2 * modelQ q : ℝ) : ℂ)
def W2 (psi : Space → V) (q : Space) : ℂ := multiplier q * (sector2 (psi q)).2.2
def B2 (psi : Space → V) (q : Space) : ℂ := 2 * (sector2 (psi q)).2.1
def W3 (psi : Space → V) (q : Space) : ℂ := (sector3 (psi q)).2.2
def B3 (psi : Space → V) (q : Space) : ℂ :=
  (4 : ℂ) / ((2 * q 2 * modelQ q : ℝ) : ℂ) * (sector3 (psi q)).2.1

private def coord (j : Fin 3) : Space →L[ℝ] ℝ := EuclideanSpace.proj j
private def dQ (q : Space) : Space →L[ℝ] ℝ :=
  ((q 0) • coord 0 + (q 0) • coord 0) + ((q 1) • coord 1 + (q 1) • coord 1) +
    (4/3 : ℝ) • ((q 2) • coord 2 + (q 2) • coord 2)
private theorem Q_has (q : Space) : HasFDerivAt modelQ (dQ q) q := by
  have hc (j : Fin 3) : HasFDerivAt (fun x : Space => x j) (coord j) q := (coord j).hasFDerivAt
  change HasFDerivAt (fun x : Space => x 0 ^ 2 + x 1 ^ 2 + (4/3 : ℝ) * x 2 ^ 2) (dQ q) q
  simpa only [dQ,pow_two,smul_eq_mul] using
    (((hc 0).mul (hc 0)).add ((hc 1).mul (hc 1))).add (((hc 2).mul (hc 2)).const_mul (4/3))

private def dm (q : Space) : Space →L[ℝ] ℝ :=
  (-(2:ℝ)*q 2) • dQ q + modelQ q • ((-(2:ℝ)) • coord 2)
private theorem mult_has (q : Space) : HasFDerivAt multiplier (Complex.ofRealCLM.comp (dm q)) q := by
  have hc : HasFDerivAt (fun x : Space => x 2) (coord 2) q := (coord 2).hasFDerivAt
  exact Complex.ofRealCLM.hasFDerivAt.comp q ((hc.const_mul (-2)).mul (Q_has q))

theorem multiplier_transport (q : Space) (hq : 0 < q 2) :
    (Complex.ofRealCLM.comp (dm q)) (sigma 2) =
      -(2 * (modelHiggs q 2 2 : ℂ)) * multiplier q := by
  have hQ : modelQ q ≠ 0 := ne_of_gt (by unfold modelQ; positivity)
  have ha : modelHiggs q 2 =
      (-((q 0 ^ 2 + q 1 ^ 2 + 4 * q 2 ^ 2) / (2*q 2 * modelQ q))) • sigma 2 := rfl
  rw [ha]
  simp only [multiplier,dm,dQ,coord,ContinuousLinearMap.comp_apply,Complex.ofRealCLM_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  have c (i : Fin 3) : (EuclideanSpace.proj i : Space →L[ℝ] ℝ) (sigma 2) = (sigma 2) i := rfl
  simp [c,sigma,EuclideanSpace.single_apply, Fin.ext_iff]
  field_simp [hq.ne',hQ]
  unfold modelQ
  push_cast
  ring

theorem vertical_case2 (psi : Space → V) (q : Space) (hq : 0 < q 2)
    (hd : DifferentiableAt ℝ psi q) (hXi : Xi2 psi q = 0)
    (hs : ∀ x : Space, 0 < x 2 → P27 (psi x) = 0) :
    fderiv ℝ (W2 psi) q (sigma 2) = (horizontal q)^2 * B2 psi q := by
  have hA : HasFDerivAt (fun x => (sector2 (psi x)).2.2)
      (amplitude.comp (fderiv ℝ psi q)) q := by
    simp_rw [← amplitude_eq]; exact amplitude.hasFDerivAt.comp q hd.hasFDerivAt
  have h := (amplitudes_vertical psi q hq hd hXi hs).1
  rw [hA.fderiv] at h
  have hm : fderiv ℝ (W2 psi) q =
      multiplier q • (amplitude.comp (fderiv ℝ psi q)) +
      (sector2 (psi q)).2.2 • (Complex.ofRealCLM.comp (dm q)) := ((mult_has q).mul hA).fderiv
  rw [hm]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
    h,multiplier_transport q hq,B2]
  have hQ : modelQ q ≠ 0 := ne_of_gt (by unfold modelQ; positivity)
  unfold multiplier phi
  push_cast
  field_simp [hq.ne',hQ]
  ring

theorem vertical_case3 (psi : Space → V) (q : Space) (hq : 0 < q 2)
    (hd : DifferentiableAt ℝ psi q) (hXi : Xi2 psi q = 0)
    (hs : ∀ x : Space, 0 < x 2 → P27 (psi x) = 0) :
    fderiv ℝ (W3 psi) q (sigma 2) = (horizontal q)^2 * B3 psi q := by
  unfold W3
  rw [(amplitudes_vertical psi q hq hd hXi hs).2]
  unfold phi B3
  ring

end Input1Case23Numerators
