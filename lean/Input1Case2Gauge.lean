import Input1Case2Calculus
set_option autoImplicit false
noncomputable section
open Filter KWKerRealSourceBindCore717 KWKerRealRadialBind718 Input1Case2Quotient Input1Case2Calculus
open scoped ContDiff Topology
namespace Input1Case2Gauge

def M (x : Space) : ℂ := ((-2*x 2*modelQ x : ℝ) : ℂ)
def z2 (x : Space) : ℂ := (horizontal x)^2
def Aplus (x : Space) : ℂ := (modelConnection x 0 2 : ℂ) + Complex.I * (modelConnection x 1 2 : ℂ)

private abbrev P (i : Fin 3) := (EuclideanSpace.proj i : Space →L[ℝ] ℝ)
private abbrev C (i : Fin 3) := Complex.ofRealCLM.comp (P i)
private theorem sigma_coord (j i : Fin 3) : sigma j i = if i = j then 1 else 0 := by
  simp [sigma,EuclideanSpace.single_apply,eq_comm]
theorem M_smooth : ContDiff ℝ ∞ M :=
  Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul (P 2).contDiff).mul
    ((((P 0).contDiff.pow 2).add ((P 1).contDiff.pow 2)).add (contDiff_const.mul ((P 2).contDiff.pow 2))))
theorem z_smooth : ContDiff ℝ ∞ horizontal := (C 0).contDiff.add (contDiff_const.mul (C 1).contDiff)
theorem z2_smooth : ContDiff ℝ ∞ z2 := z_smooth.pow 2

theorem denominator (x : Space) (hx : 0 < x 2) : M x * phi x = z2 x := by
  have hQ : modelQ x ≠ 0 := ne_of_gt (by unfold modelQ; positivity)
  unfold M phi z2
  push_cast
  field_simp [hx.ne',hQ]

theorem numerator (psi : Space → V) (x : Space) (hz : horizontal x ≠ 0) :
    z2 x * quotient psi x = M x * (Input1StepBSectors.sector2 (psi x)).2.2 := by
  unfold z2 quotient M factor
  push_cast
  field_simp [hz]
  ring

private theorem dz (q : Space) (j : Fin 3) : D j z2 q =
    2 * horizontal q * (C 0 (sigma j) + Complex.I * C 1 (sigma j)) := by
  have h1 : HasFDerivAt horizontal (C 0 + Complex.I • C 1) q :=
    ((C 0).hasFDerivAt.add ((C 1).hasFDerivAt.const_mul Complex.I))
  unfold D z2
  simp only [pow_two]
  rw [(h1.mul h1).fderiv]
  simp; ring

theorem z2_flat (q : Space) : D 2 z2 q = 0 ∧ Dplus z2 q = 0 := by
  simp [Dplus, dz, C, P, sigma_coord]
  ring_nf
  simp [Complex.I_sq]

private theorem dM (q : Space) (j : Fin 3) :
    D j M q = ((-2 * (P 2 (sigma j)) * modelQ q + (-2 * q 2) *
      (2*q 0 * P 0 (sigma j) + 2*q 1 * P 1 (sigma j) + (4/3:ℝ)*2*q 2 * P 2 (sigma j)) : ℝ) : ℂ) := by
  have hp (i : Fin 3) : HasFDerivAt (P i) (P i) q := (P i).hasFDerivAt
  have hQ := (((hp 0).mul (hp 0)).add ((hp 1).mul (hp 1))).add
    (((hp 2).mul (hp 2)).const_mul (4/3 : ℝ))
  have h := Complex.ofRealCLM.hasFDerivAt.comp q ((((P 2).hasFDerivAt.const_mul (-2 : ℝ)).mul hQ))
  unfold D M modelQ
  simp only [pow_two]
  refine (congrArg (fun L : Space →L[ℝ] ℂ => L (sigma j)) h.fderiv).trans ?_
  simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  congr 1
  have proj (i : Fin 3) (v : Space) : P i v = v i := rfl
  simp only [proj]
  ring

/-- The two derivative cancellations of the inverse Higgs prefactor used in B3 and B4. -/
theorem cancellations (q : Space) (hq : 0 < q 2) :
    D 2 M q + M q * (2 * (modelHiggs q 2 2 : ℂ)) = 0 ∧
    Dplus M q + M q * (2 * Complex.I * Aplus q) = 0 := by
  have hQ : modelQ q ≠ 0 := ne_of_gt (by unfold modelQ; positivity)
  have hQr : modelQ q = q 0^2+q 1^2+(4/3 : ℝ)*q 2^2 := rfl
  have ss : sigma 2 2 = 1 := by simp [sigma]
  have alpha : modelHiggs q 2 2 = -((q 0^2+q 1^2+4*q 2^2)/(2*q 2*modelQ q)) := by
    change -((q 0^2+q 1^2+4*q 2^2)/(2*q 2*modelQ q)) * (sigma 2) 2 = _
    rw [ss,mul_one]
  have ax : modelConnection q 0 2 = -q 1 / modelQ q := by
    change (-q 1 / modelQ q) * (sigma 2) 2 = _
    rw [ss,mul_one]
  have ay : modelConnection q 1 2 = q 0 / modelQ q := by
    change (q 0 / modelQ q) * (sigma 2) 2 = _
    rw [ss,mul_one]
  constructor <;> simp [Dplus, dM, P, sigma_coord, M, Aplus,alpha,ax,ay]
  · field_simp [hq.ne',hQ]
    rw [hQr]
    push_cast
    ring
  · field_simp [hQ]
    ring_nf
    simp [Complex.I_sq]

end Input1Case2Gauge
#print axioms Input1Case2Gauge.cancellations
