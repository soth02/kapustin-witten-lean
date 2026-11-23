import ScalarGlobalForcing

noncomputable section
namespace KWScalarNormalizedGeometry
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget
open KWA3ScalarRescaleDefs
open KWA3ScalarForcingHolder (scalarBall)

theorem translated_square_bounds (x w h dx dw dh : ℝ)
    (hd : dx^2+dw^2+dh^2 ≤ (3/16:ℝ)*h^2) :
    (1/4:ℝ)*(x^2+w^2+h^2) ≤ (x+dx)^2+(w+dw)^2+(h+dh)^2 ∧
    (x+dx)^2+(w+dw)^2+(h+dh)^2 ≤ 4*(x^2+w^2+h^2) := by
  constructor
  · nlinarith [sq_nonneg (x+2*dx), sq_nonneg (w+2*dw),
      sq_nonneg (h+2*dh), sq_nonneg x, sq_nonneg w]
  · nlinarith [sq_nonneg (x-2*dx), sq_nonneg (w-2*dw),
      sq_nonneg (h-2*dh), sq_nonneg x, sq_nonneg w, sq_nonneg h]

theorem displacement_square_bound (h : ℝ) (z : Spatial) (hz : z ∈ scalarBall) :
    (h*z 0)^2+(h*z 1)^2+(h*z 2)^2 ≤ (3/16:ℝ)*h^2 := by
  have hn : ‖z‖ < (1/4:ℝ) := by simpa [scalarBall] using hz
  have hc (i : Fin 3) : (z i)^2 ≤ (1/16:ℝ) := by
    have hi := (norm_le_pi_norm z i).trans_lt hn
    have ha : |z i| ≤ (1/4:ℝ) := hi.le
    have hab := abs_le.mp ha
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1/4-z i)
      (by linarith : 0 ≤ 1/4+z i)]
  have hb := mul_le_mul_of_nonneg_left
    (show (z 0)^2+(z 1)^2+(z 2)^2 ≤ (3/16:ℝ) by
      linarith [hc 0,hc 1,hc 2]) (sq_nonneg h)
  nlinarith

/-- Global radius comparison includes the knot axes and all large-height
centers. No ordinary-boundary restriction or scalar hypothesis is used. -/
theorem distance_comparison (d : Data) (p : Point) (z : Spatial)
    (hz : z ∈ scalarBall) (j : Fin 2) :
    distance d j p / 2 ≤ distance d j (transversePoint p (p 3) z) ∧
    distance d j (transversePoint p (p 3) z) ≤ 2*distance d j p := by
  have hb := translated_square_bounds (p 1-center d j) (p 2) (p 3)
    (p 3*z 0) (p 3*z 1) (p 3*z 2) (displacement_square_bound (p 3) z hz)
  have hr : 0 ≤ distance d j p := Real.sqrt_nonneg _
  have hq : 0 ≤ distance d j (transversePoint p (p 3) z) := Real.sqrt_nonneg _
  have hr2 : (distance d j p)^2 = (p 1-center d j)^2+(p 2)^2+(p 3)^2 :=
    Real.sq_sqrt (by positivity)
  have hq2 : (distance d j (transversePoint p (p 3) z))^2 =
      ((p 1-center d j)+p 3*z 0)^2+(p 2+p 3*z 1)^2+(p 3+p 3*z 2)^2 := by
    change (Real.sqrt ((p 1+p 3*z 0-center d j)^2+
      (p 2+p 3*z 1)^2+(p 3+p 3*z 2)^2))^2 = _
    rw [Real.sq_sqrt (by positivity)]
    ring
  constructor <;> nlinarith [hb.1,hb.2]

theorem product_comparison (d : Data) (p : Point) (z : Spatial)
    (hz : z ∈ scalarBall) :
    distanceProduct d p / 4 ≤ distanceProduct d (transversePoint p (p 3) z) ∧
    distanceProduct d (transversePoint p (p 3) z) ≤ 4*distanceProduct d p := by
  obtain ⟨ha,hb⟩ := distance_comparison d p z hz 0
  obtain ⟨hc,he⟩ := distance_comparison d p z hz 1
  have hl := mul_le_mul ha hc (div_nonneg (Real.sqrt_nonneg _) (by norm_num))
    (Real.sqrt_nonneg _)
  have hu := mul_le_mul hb he (Real.sqrt_nonneg _)
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  dsimp [distanceProduct]
  constructor <;> nlinarith

end KWScalarNormalizedGeometry
