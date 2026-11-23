import FermiCurvatureDerivatives
import FermiResidualAlgebra

/-! Complete coordinate-frame structure and volume-divergence realization.
These identities concern the actual derivative evaluators and the coordinate
frame e0=H⁻¹∂t, ei=∂i. The longitudinal divergence uses continuity derived
from ValidData, so H H⁻¹=1 is differentiated on a neighborhood, not merely
at one point. Physical frame/source covariance remains a separate result. -/
noncomputable section
namespace KWTargetFermiStructure
open KWTargetApproximation KWTargetPerturbation KWTargetFermiCoreGeometry
open KWTargetFermiCurvature
open KWTargetFermiResidual (fermiStructure fermiDivergences)
open KWStaticKWDerivatives (HasCoordDeriv coordDeriv slice)
open Filter
open scoped Topology ContDiff

private theorem derivative_const (v : ℝ) (p : Point) (i : Fin 4) :
    coordDeriv (fun _ => v) p i=0 := (hasDerivAt_const (p i) v).deriv

private theorem inverse_factor_x (d : Data) (s : Amplitude) (j : Fin 2) (p : Point) :
    coordDeriv (fun q => (factor d s j q)⁻¹) p 1=0 := by
  change deriv (fun _ : ℝ => (factor d s j p)⁻¹) (p 1)=0
  exact deriv_const _ _

private theorem inverse_factor_y (d : Data) (s : Amplitude) (j : Fin 2) (p : Point) :
    coordDeriv (fun q => (factor d s j q)⁻¹) p 3=0 := by
  change deriv (fun _ : ℝ => (factor d s j p)⁻¹) (p 3)=0
  exact deriv_const _ _

/-- All sixteen ordered brackets, with the same structure array consumed
by the finite seven-row residual theorem. -/
theorem coordinate_structure (d : Data) (s : Amplitude) (j : Fin 2)
    (p : Point) (hn : 1-curvature d s j (p 0)*p 2≠0) (a b : Fin 4) :
    coordinateBracket (coordinateFrame d s j a) (coordinateFrame d s j b) p =
      ∑ k : Fin 4, (fermiStructure (coefficient d s j p) a b k) •
        coordinateFrame d s j k p := by
  have hx := inverse_factor_x d s j p
  have hy := inverse_factor_y d s j p
  have hw := inverse_factor_w_derivative d s j p hn
  fin_cases a <;> fin_cases b <;> ext i <;> fin_cases i <;>
    simp [coordinateBracket,coordinateFrame,fermiStructure,Fin.sum_univ_four,
      Pi.single_apply,Pi.smul_apply,Matrix.vecHead,Matrix.vecTail,
      derivative_const,hx,hy,hw]

/-- Profile regularity from ValidData makes H continuous, including in time.
This does not assert H is nonzero everywhere. -/
theorem factor_continuous (d : Data) (hd : ValidData d) (s : Amplitude) (j : Fin 2) :
    Continuous (factor d s j) := by
  have hf := (hd.2.2.2.2.2.1 j).1
  have hdf := (contDiff_infty_iff_deriv.mp hf).2
  have hddf := (contDiff_infty_iff_deriv.mp hdf).2
  have ha : Continuous (alpha d s j) := by
    unfold alpha
    exact (continuous_const.add ((continuous_const.mul hdf.continuous).pow 2)).sqrt
  have hk : Continuous (curvature d s j) := by
    unfold curvature slopeDerivative
    exact (continuous_const.mul hddf.continuous).div (ha.pow 3)
      (fun t => pow_ne_zero _ (ne_of_gt (KWTargetBentSmoothness.alpha_pos d s j t)))
  exact (ha.comp (continuous_apply 0)).mul
    (continuous_const.sub ((hk.comp (continuous_apply 0)).mul (continuous_apply 2)))

private theorem factor_x (d : Data) (s : Amplitude) (j : Fin 2) (p : Point) :
    coordDeriv (factor d s j) p 1=0 := by
  change deriv (fun _ : ℝ => factor d s j p) (p 1)=0
  exact deriv_const _ _

private theorem factor_y (d : Data) (s : Amplitude) (j : Fin 2) (p : Point) :
    coordDeriv (factor d s j) p 3=0 := by
  change deriv (fun _ : ℝ => factor d s j p) (p 3)=0
  exact deriv_const _ _

private theorem factor_inverse_time (d : Data) (hd : ValidData d) (s : Amplitude)
    (j : Fin 2) (p : Point) (hn : 1-curvature d s j (p 0)*p 2≠0) :
    coordDeriv (fun q => factor d s j q*(factor d s j q)⁻¹) p 0=0 := by
  have hu : Continuous (fun t : ℝ => Function.update p (0:Fin 4) t) :=
    continuous_const.update 0 continuous_id
  have hc := (factor_continuous d hd s j).comp hu
  have hnp : factor d s j (Function.update p 0 (p 0))≠0 := by
    simpa using factor_ne_zero d s j p hn
  have he : (fun t : ℝ => factor d s j (Function.update p 0 t)*
      (factor d s j (Function.update p 0 t))⁻¹) =ᶠ[𝓝 (p 0)] (fun _ => (1:ℝ)) :=
    (hc.continuousAt.eventually_ne hnp).mono (fun t ht => mul_inv_cancel₀ ht)
  change deriv (fun t : ℝ => factor d s j (Function.update p 0 t)*
    (factor d s j (Function.update p 0 t))⁻¹) (p 0)=0
  rw [he.deriv_eq]
  exact deriv_const _ _

/-- All four coordinate volume divergences. ValidData supplies exactly the
time continuity used for e0; no time derivative is assigned a value. The
formula for density H is a positive-volume formula where H>0. -/
theorem coordinate_divergences (d : Data) (hd : ValidData d) (s : Amplitude)
    (j : Fin 2) (p : Point) (hn : 1-curvature d s j (p 0)*p 2≠0) (a : Fin 4) :
    volumeDivergence d s j (coordinateFrame d s j a) p =
      fermiDivergences (coefficient d s j p) a := by
  have ht := factor_inverse_time d hd s j p hn
  have hx := factor_x d s j p
  have hy := factor_y d s j p
  fin_cases a
  · simp [volumeDivergence,coordinateFrame,fermiDivergences,Fin.sum_univ_four,
      Pi.single_apply,Matrix.vecHead,Matrix.vecTail,derivative_const,ht]
  · simp [volumeDivergence,coordinateFrame,fermiDivergences,Fin.sum_univ_four,
      Pi.single_apply,Matrix.vecHead,Matrix.vecTail,derivative_const,hx]
  · exact frame2_volume_divergence d s j p hn
  · simp [volumeDivergence,coordinateFrame,fermiDivergences,Fin.sum_univ_four,
      Pi.single_apply,Matrix.vecHead,Matrix.vecTail,derivative_const,hy]

/-- Decode the actual coordinate bracket in the actual coordinate frame.
Since e0=H⁻¹∂t, its frame coefficient is H times the time-coordinate
coefficient. This definition does not stipulate any structure constants. -/
def structureCoefficients (d : Data) (s : Amplitude) (j : Fin 2) (p : Point) :
    Fin 4 → Fin 4 → Fin 4 → ℝ :=
  fun a b k =>
    let B := coordinateBracket (coordinateFrame d s j a) (coordinateFrame d s j b) p
    if k=0 then factor d s j p*B 0 else B k

def divergences (d : Data) (s : Amplitude) (j : Fin 2) (p : Point) : Fin 4 → ℝ :=
  fun a => volumeDivergence d s j (coordinateFrame d s j a) p

/-- The actual bracket coefficients equal the finite Fermi structure input. -/
theorem structure_eq (d : Data) (s : Amplitude) (j : Fin 2) (p : Point)
    (hn : 1-curvature d s j (p 0)*p 2≠0) :
    structureCoefficients d s j p=fermiStructure (coefficient d s j p) := by
  have hH := factor_ne_zero d s j p hn
  ext a b k
  unfold structureCoefficients
  rw [coordinate_structure d s j p hn]
  fin_cases a <;> fin_cases b <;> fin_cases k <;>
    simp [fermiStructure,coordinateFrame,Fin.sum_univ_four,Pi.single_apply,
      Pi.smul_apply,Matrix.vecHead,Matrix.vecTail,mul_assoc,mul_comm,mul_left_comm,hH]

/-- The actual coordinate-volume divergence array, without a supplied array. -/
theorem divergences_eq (d : Data) (hd : ValidData d) (s : Amplitude) (j : Fin 2)
    (p : Point) (hn : 1-curvature d s j (p 0)*p 2≠0) :
    divergences d s j p=fermiDivergences (coefficient d s j p) := by
  funext a
  exact coordinate_divergences d hd s j p hn a

end KWTargetFermiStructure
