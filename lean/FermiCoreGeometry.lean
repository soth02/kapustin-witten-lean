import BentSmoothness
import BoundaryConclusions

/-! Actual core localization of the bend chart. Cutoff separation is derived
from ValidData, and equality of derivatives uses equality on a neighborhood. -/
noncomputable section
namespace KWTargetFermiCoreGeometry
open KWTargetApproximation KWTargetPerturbation
open Set Filter
open scoped Topology ContDiff

def core (d : Data) (j : Fin 2) : Set BoundaryPoint :=
  {q | (q 1-KWTargetApproximation.center d j)^2+(q 2)^2<d.r1^2}

private theorem other_cutoff (d : Data) (hd : ValidData d) (j k : Fin 2)
    (hne : k≠j) (q : BoundaryPoint) (hq : q∈core d j) : d.planarCutoff k (q 1,q 2)=0 := by
  rcases hd with ⟨ha,hr1,hr12,hr2,hY,hprof,hcut,heta,hchi,hetaProps,hchiProps⟩
  apply (hcut k).2 (q 1,q 2) |>.2.2.2
  change (q 1-KWTargetApproximation.center d j)^2+(q 2)^2<d.r1^2 at hq
  have hx : -d.r1<q 1-KWTargetApproximation.center d j ∧
      q 1-KWTargetApproximation.center d j<d.r1 := by
    constructor <;> nlinarith [sq_nonneg (q 2)]
  fin_cases j <;> fin_cases k <;>
    simp [KWTargetApproximation.center] at * <;>
    nlinarith [sq_nonneg (q 2),sq_nonneg (q 1-d.a),sq_nonneg (q 1+d.a)]

theorem core_open (d : Data) (j : Fin 2) : IsOpen (core d j) := by
  exact isOpen_lt (by fun_prop) continuous_const

theorem psi_eq_fermi (d : Data) (hd : ValidData d) (s : Amplitude) (j : Fin 2)
    (q : BoundaryPoint) (hq : q∈core d j) : psi d s q=fermiMap d s j q := by
  have hone := (hd.2.2.2.2.2.2.1 j).2 (q 1,q 2) |>.2.2.1 hq.le
  have hzero := other_cutoff d hd j
  fin_cases j
  · have hz := hzero 1 (by decide) q hq
    change d.planarCutoff 0 (q 1,q 2)=1 at hone
    simp [psi,Fin.sum_univ_two,hone,hz]
  · have hz := hzero 0 (by decide) q hq
    change d.planarCutoff 1 (q 1,q 2)=1 at hone
    simp [psi,Fin.sum_univ_two,hone,hz]

theorem psi_eventually_eq_fermi (d : Data) (hd : ValidData d) (s : Amplitude)
    (j : Fin 2) (q : BoundaryPoint) (hq : q∈core d j) :
    psi d s =ᶠ[𝓝 q] fermiMap d s j :=
  (show ∀ᶠ p in 𝓝 q, p∈core d j from (core_open d j).mem_nhds hq).mono
    (fun p hp=>psi_eq_fermi d hd s j p hp)

theorem core_column (d : Data) (hd : ValidData d) (s : Amplitude)
    (j : Fin 2) (q : BoundaryPoint) (hq : q∈core d j) (i : Fin 3) :
    column d s q i=fderiv ℝ (fermiMap d s j) q (basis i) := by
  unfold column
  rw [(psi_eventually_eq_fermi d hd s j q hq).fderiv_eq]

def slope (d : Data) (s : Amplitude) (j : Fin 2) (t : ℝ) : ℝ := s j*deriv (d.profile j) t
def slopeDerivative (d : Data) (s : Amplitude) (j : Fin 2) (t : ℝ) : ℝ :=
  s j*deriv (deriv (d.profile j)) t
def curvature (d : Data) (s : Amplitude) (j : Fin 2) (t : ℝ) : ℝ :=
  slopeDerivative d s j t/(alpha d s j t)^3
def tangentFactor (d : Data) (s : Amplitude) (j : Fin 2) (q : BoundaryPoint) : ℝ :=
  alpha d s j (q 0)*(1-curvature d s j (q 0)*q 2)

private theorem alpha_sq (d : Data) (s : Amplitude) (j : Fin 2) (t : ℝ) :
    (alpha d s j t)^2=1+(slope d s j t)^2 := by
  exact Real.sq_sqrt (by positivity)
private theorem alpha_pos (d : Data) (s : Amplitude) (j : Fin 2) (t : ℝ) :
    0<alpha d s j t := by unfold alpha; positivity

private theorem slope_derivative (d : Data) (hd : ValidData d) (s : Amplitude)
    (j : Fin 2) (t : ℝ) : HasDerivAt (slope d s j) (slopeDerivative d s j t) t := by
  have hf := (hd.2.2.2.2.2.1 j).1
  have hdf := (contDiff_infty_iff_deriv.mp hf).2
  exact ((hdf.differentiable (WithTop.coe_le_coe.mpr le_top) t).hasDerivAt).const_mul (s j)

private theorem alpha_derivative (d : Data) (hd : ValidData d) (s : Amplitude)
    (j : Fin 2) (t : ℝ) :
    HasDerivAt (alpha d s j)
      (slope d s j t*slopeDerivative d s j t/alpha d s j t) t := by
  have hu := slope_derivative d hd s j t
  have hh := ((hu.pow 2).const_add 1).sqrt (by positivity : 1+(slope d s j t)^2≠0)
  convert hh using 1
  dsimp [alpha,slope]
  ring

theorem fermi_time_derivative (d : Data) (hd : ValidData d) (s : Amplitude)
    (j : Fin 2) (t x w : ℝ) :
    HasDerivAt (fun r:ℝ=>fermiMap d s j ![r,x,w])
      ((1-curvature d s j t*w) • ![1,0,slope d s j t]) t := by
  have hu := slope_derivative d hd s j t
  have ha := alpha_derivative d hd s j t
  have han := ne_of_gt (alpha_pos d s j t)
  have hasq := alpha_sq d s j t
  have hf := (((hd.2.2.2.2.2.1 j).1.differentiable
    (WithTop.coe_le_coe.mpr le_top) t).hasDerivAt).const_mul (s j)
  have h0 := (hasDerivAt_id t).sub ((hu.div ha han).const_mul w)
  have h2 := hf.add ((ha.inv han).const_mul w)
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · convert h0 using 1
    · funext r
      simp [fermiMap,gamma,normal,slope,alpha,basis,Pi.single_apply,Pi.smul_apply,div_eq_mul_inv,Matrix.vecHead,Matrix.vecTail]
      ring
    · dsimp [curvature]
      field_simp
      linear_combination w * slopeDerivative d s j t * (alpha d s j t)^3 * hasq
  · convert hasDerivAt_const t x using 1 <;>
      simp [fermiMap,gamma,normal,basis,Pi.single_apply,Pi.smul_apply,Matrix.vecHead,Matrix.vecTail]
  · convert h2 using 1
    · funext r
      simp [fermiMap,gamma,normal,slope,alpha,basis,Pi.single_apply,Pi.smul_apply,Matrix.vecHead,Matrix.vecTail]
    · dsimp [curvature,slopeDerivative,slope] at *
      field_simp
      ring

theorem fermi_x_derivative (d : Data) (s : Amplitude) (j : Fin 2) (t x w : ℝ) :
    HasDerivAt (fun r:ℝ=>fermiMap d s j ![t,r,w]) (basis 1) x := by
  have hh := ((hasDerivAt_const x (gamma d s j t)).add
    (((hasDerivAt_id x).sub_const (KWTargetApproximation.center d j)).smul_const (basis 1))).add_const
      (w • normal d s j t)
  simpa [fermiMap] using hh

theorem fermi_w_derivative (d : Data) (s : Amplitude) (j : Fin 2) (t x w : ℝ) :
    HasDerivAt (fun r:ℝ=>fermiMap d s j ![t,x,r]) (normal d s j t) w := by
  have hh := (hasDerivAt_const w (gamma d s j t+(x-KWTargetApproximation.center d j) • basis 1)).add
    ((hasDerivAt_id w).smul_const (normal d s j t))
  simpa [fermiMap] using hh

/-- The time-coordinate factor has the exact arclength-curvature normalization.
Its positivity, needed to identify the ordered normalized frame, is separate. -/
theorem tangent_factor_identity (d : Data) (s : Amplitude) (j : Fin 2) (q : BoundaryPoint) :
    tangentFactor d s j q = alpha d s j (q 0)-
      q 2*slopeDerivative d s j (q 0)/(alpha d s j (q 0))^2 := by
  have ha := ne_of_gt (alpha_pos d s j (q 0))
  dsimp [tangentFactor,curvature]
  field_simp
  ring

end KWTargetFermiCoreGeometry
