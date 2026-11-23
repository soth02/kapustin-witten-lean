import A3ScalarSchauder
import A3ScalarFirstJetLipschitz

/-! Literal q*exp(-2f) forcing estimates from values and first differences.
No gradient estimate for a solution is assumed or concluded in this helper. -/
noncomputable section
namespace KWScalarSchauderGradient
open KWA3ScalarSchauder KWA3ScalarForcingHolder
open KWA3ScalarRescaleDefs (spatialDeriv hessian laplacian)
open KWA3ScalarNonlinearity Set

def canonicalGradient (f : Spatial → ℝ) (z : Spatial) : Fin 3 → ℝ :=
  fun i => spatialDeriv f z i

def forcingBound (A Q0 Q1 L : ℝ) : ℝ :=
  Real.exp (2*A) * (Q0+Q1+2*Q0*L)

theorem exponential_forcing_holder (A Q0 Q1 L : ℝ)
    (hQ0 : 0≤Q0) (hQ1 : 0≤Q1) (hL : 0≤L)
    (f q : Spatial → ℝ)
    (hf : ∀z∈scalarBall, |f z|≤A)
    (hq : ∀z∈scalarBall, |q z|≤Q0)
    (hfl : ∀z∈scalarBall, ∀w∈scalarBall, |f z-f w|≤L*dist z w)
    (hql : ∀z∈scalarBall, ∀w∈scalarBall, |q z-q w|≤Q1*dist z w) :
    (∀z∈scalarBall, |q z*Real.exp (-2*f z)|≤forcingBound A Q0 Q1 L) ∧
    (∀z∈scalarBall, ∀w∈scalarBall,
      |q z*Real.exp (-2*f z)-q w*Real.exp (-2*f w)| ≤
        forcingBound A Q0 Q1 L*(dist z w)^(1/3 : ℝ)) := by
  have he (z : Spatial) (hz : z∈scalarBall) :
      |Real.exp (-2*f z)|≤Real.exp (2*A) := by
    rw [abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    linarith [(abs_le.mp (hf z hz)).1]
  have hed (z : Spatial) (hz : z∈scalarBall) (w : Spatial) (hw : w∈scalarBall) :
      |Real.exp (-2*f z)-Real.exp (-2*f w)| ≤
        2*Real.exp (2*A)*(L*dist z w) := by
    have h := nonlinearity_lipschitz A (f z) (f w) (hf z hz) (hf w hw)
    have hid : Real.exp (-2*f z)-Real.exp (-2*f w) =
        -(nonlinearity (f z)-nonlinearity (f w)) := by unfold nonlinearity; ring
    rw [hid,abs_neg]
    exact h.trans (mul_le_mul_of_nonneg_left (hfl z hz w hw) (by positivity))
  constructor
  · intro z hz
    rw [abs_mul]
    calc
      _ ≤ Q0*Real.exp (2*A) := mul_le_mul (hq z hz) (he z hz) (abs_nonneg _) hQ0
      _ ≤ forcingBound A Q0 Q1 L := by
        dsimp [forcingBound]
        nlinarith [Real.exp_pos (2*A),mul_nonneg hQ0 hL]
  · intro z hz w hw
    have hdist : dist z w≤1 := by
      have hz' : ‖z‖<(1/4:ℝ) := by simpa [scalarBall,Metric.mem_ball] using hz
      have hw' : ‖w‖<(1/4:ℝ) := by simpa [scalarBall,Metric.mem_ball] using hw
      have ht : dist z w≤‖z‖+‖w‖ := by simpa using dist_triangle z 0 w
      linarith
    have hp : dist z w≤(dist z w)^(1/3:ℝ) :=
      KWA3HeightHolderNormalization.ratio_le_holder (1/3) _
        (by norm_num) (by norm_num) dist_nonneg hdist
    have hid : q z*Real.exp (-2*f z)-q w*Real.exp (-2*f w) =
      q z*(Real.exp (-2*f z)-Real.exp (-2*f w)) +
        (q z-q w)*Real.exp (-2*f w) := by ring
    rw [hid]
    calc
      _ ≤ |q z| * |Real.exp (-2*f z)-Real.exp (-2*f w)| +
          |q z-q w| * |Real.exp (-2*f w)| := by
        simpa only [abs_mul] using abs_add_le
          (q z*(Real.exp (-2*f z)-Real.exp (-2*f w)))
          ((q z-q w)*Real.exp (-2*f w))
      _ ≤ Q0*(2*Real.exp (2*A)*(L*dist z w))+
          (Q1*dist z w)*Real.exp (2*A) := add_le_add
        (mul_le_mul (hq z hz) (hed z hz w hw) (abs_nonneg _) hQ0)
        (mul_le_mul (hql z hz w hw) (he w hw) (abs_nonneg _) (mul_nonneg hQ1 dist_nonneg))
      _ ≤ forcingBound A Q0 Q1 L*dist z w := by
        dsimp [forcingBound]
        nlinarith [mul_nonneg hQ0 (mul_nonneg (Real.exp_pos (2*A)).le (dist_nonneg (x:=z) (y:=w)))]
      _ ≤ _ := mul_le_mul_of_nonneg_left hp (by dsimp [forcingBound]; positivity)

end KWScalarSchauderGradient
