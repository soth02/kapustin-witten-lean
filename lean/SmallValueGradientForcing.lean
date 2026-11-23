import ScalarSchauderGradientForcing

/-! Raw value and Lipschitz bounds for the literal vanishing nonlinearity.
The small value scale remains in every term except the unknown first
difference, which the later finite maximum argument absorbs. -/
noncomputable section
namespace KWSmallValueGradient
open KWA3ScalarForcingHolder KWA3ScalarNonlinearity Set

def smallForcingBound (M A S Q0 Q1 L : ℝ) : ℝ :=
  (2*Real.exp (2*M)) * (A*S*(Q0+Q1)+Q0*L)

theorem small_forcing_holder (M A S Q0 Q1 L : ℝ)
    (hM : 0≤M) (hA : 0≤A) (hS : 0≤S)
    (hQ0 : 0≤Q0) (hQ1 : 0≤Q1) (hL : 0≤L)
    (f q : Spatial → ℝ)
    (hf : ∀z∈scalarBall, |f z|≤M)
    (hfv : ∀z∈scalarBall, |f z|≤A*S)
    (hq : ∀z∈scalarBall, |q z|≤Q0)
    (hfl : ∀z∈scalarBall, ∀w∈scalarBall, |f z-f w|≤L*dist z w)
    (hql : ∀z∈scalarBall, ∀w∈scalarBall, |q z-q w|≤Q1*dist z w) :
    (∀z∈scalarBall, |q z*(1-Real.exp (-2*f z))|≤smallForcingBound M A S Q0 Q1 L) ∧
    (∀z∈scalarBall, ∀w∈scalarBall,
      |q z*(1-Real.exp (-2*f z))-q w*(1-Real.exp (-2*f w))| ≤
        smallForcingBound M A S Q0 Q1 L*(dist z w)^(1/3 : ℝ)) := by
  let E := 2*Real.exp (2*M)
  have hE : 0≤E := by dsimp [E]; positivity
  have hn (z : Spatial) (hz : z∈scalarBall) : |nonlinearity (f z)|≤E*(A*S) :=
    (nonlinearity_value M (f z) hM (hf z hz)).trans
      (mul_le_mul_of_nonneg_left (hfv z hz) hE)
  have hd (z : Spatial) (hz : z∈scalarBall) (w : Spatial) (hw : w∈scalarBall) :
      |nonlinearity (f z)-nonlinearity (f w)|≤E*(L*dist z w) :=
    (nonlinearity_lipschitz M (f z) (f w) (hf z hz) (hf w hw)).trans
      (mul_le_mul_of_nonneg_left (hfl z hz w hw) hE)
  change (∀z∈scalarBall, |q z*nonlinearity (f z)|≤_) ∧
    (∀z∈scalarBall,∀w∈scalarBall,|q z*nonlinearity (f z)-q w*nonlinearity (f w)|≤_)
  constructor
  · intro z hz
    rw [abs_mul]
    calc
      _ ≤ Q0*(E*(A*S)) := mul_le_mul (hq z hz) (hn z hz) (abs_nonneg _) hQ0
      _ ≤ smallForcingBound M A S Q0 Q1 L := by
        change Q0*(E*(A*S))≤E*(A*S*(Q0+Q1)+Q0*L)
        have h1 := mul_nonneg (mul_nonneg hA hS) hQ1
        have h2 := mul_nonneg hQ0 hL
        nlinarith
  · intro z hz w hw
    have hdist : dist z w≤1 := by
      have hz' : ‖z‖<(1/4:ℝ) := by simpa [scalarBall,Metric.mem_ball] using hz
      have hw' : ‖w‖<(1/4:ℝ) := by simpa [scalarBall,Metric.mem_ball] using hw
      have ht : dist z w≤‖z‖+‖w‖ := by simpa using dist_triangle z 0 w
      linarith
    have hp : dist z w≤(dist z w)^(1/3:ℝ) :=
      KWA3HeightHolderNormalization.ratio_le_holder (1/3) _
        (by norm_num) (by norm_num) dist_nonneg hdist
    have hid : q z*nonlinearity (f z)-q w*nonlinearity (f w) =
      q z*(nonlinearity (f z)-nonlinearity (f w))+
        (q z-q w)*nonlinearity (f w) := by ring
    rw [hid]
    calc
      _ ≤ |q z| * |nonlinearity (f z)-nonlinearity (f w)| +
          |q z-q w| * |nonlinearity (f w)| := by
        simpa only [abs_mul] using abs_add_le
          (q z*(nonlinearity (f z)-nonlinearity (f w)))
          ((q z-q w)*nonlinearity (f w))
      _ ≤ Q0*(E*(L*dist z w))+(Q1*dist z w)*(E*(A*S)) := add_le_add
        (mul_le_mul (hq z hz) (hd z hz w hw) (abs_nonneg _) hQ0)
        (mul_le_mul (hql z hz w hw) (hn w hw) (abs_nonneg _) (mul_nonneg hQ1 dist_nonneg))
      _ ≤ smallForcingBound M A S Q0 Q1 L*dist z w := by
        change Q0*(E*(L*dist z w))+(Q1*dist z w)*(E*(A*S))≤
          (E*(A*S*(Q0+Q1)+Q0*L))*dist z w
        nlinarith [mul_nonneg (mul_nonneg hE (mul_nonneg hA hS))
          (mul_nonneg hQ0 (dist_nonneg (x:=z) (y:=w)))]
      _ ≤ _ := mul_le_mul_of_nonneg_left hp (by dsimp [smallForcingBound]; positivity)

end KWSmallValueGradient
