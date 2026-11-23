import A3ScalarNonlinearity

/-! The three-dimensional rescaled scalar forcing on a fixed sup-norm
cube. All constants are chosen before the small scale and scalar function. -/
noncomputable section
namespace KWA3ScalarForcingHolder
open KWA3ScalarNonlinearity KWA3HeightHolderNormalization Set

abbrev Spatial := Fin 3 → ℝ
def scalarBall : Set Spatial := Metric.ball 0 (1/4)
def coefficient (z : Spatial) : ℝ := ((1+z 2)^2)⁻¹
def forcing (V : Spatial → ℝ) (z : Spatial) : ℝ := coefficient z*nonlinearity (V z)

theorem forcing_eq_div (V : Spatial → ℝ) (z : Spatial) :
    forcing V z=(1-Real.exp (-2*V z))/(1+z 2)^2 := by
  simp only [forcing,coefficient,nonlinearity,div_eq_mul_inv,mul_comm]

private theorem coefficient_derivative (t : ℝ) (ht : 1+t≠0) :
    HasDerivAt (fun x : ℝ => ((1+x)^2)⁻¹) (-(2*(1+t))/((1+t)^2)^2) t := by
  simpa only [Nat.cast_ofNat,Nat.add_one_sub_one,pow_one,mul_one] using
    ((((hasDerivAt_id t).const_add 1).pow 2).inv (pow_ne_zero 2 ht))

theorem coefficient_uniform : ∃ K : ℝ, 0≤K ∧
    (∀z∈scalarBall, |coefficient z|≤K) ∧
    (∀z∈scalarBall, ∀w∈scalarBall, |coefficient z-coefficient w|≤K*dist z w) := by
  let I : Set ℝ := Icc (-1/4) (1/4)
  have hn (t : ℝ) (ht : t∈I) : 1+t≠0 := by have := ht.1; linarith
  have hc : ContinuousOn (fun t : ℝ => ((1+t)^2)⁻¹) I :=
    ((continuousOn_const.add continuousOn_id).pow 2).inv₀ (fun t ht => pow_ne_zero 2 (hn t ht))
  have hd : ContinuousOn (fun t : ℝ => -(2*(1+t))/((1+t)^2)^2) I :=
    (continuousOn_const.mul (continuousOn_const.add continuousOn_id)).neg.div
      (((continuousOn_const.add continuousOn_id).pow 2).pow 2)
      (fun t ht => pow_ne_zero 2 (pow_ne_zero 2 (hn t ht)))
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image hc.norm
  obtain ⟨D,hD⟩ := isCompact_Icc.bddAbove_image hd.norm
  let K : ℝ := max 0 (max C D)
  have hK : 0≤K := le_max_left _ _
  have hKC : C≤K := (le_max_left _ _).trans (le_max_right _ _)
  have hKD : D≤K := (le_max_right _ _).trans (le_max_right _ _)
  have hcoord (z : Spatial) (hz : z∈scalarBall) : z 2∈I := by
    have hnorm : ‖z‖<(1/4 : ℝ) := by simpa only [scalarBall,Metric.mem_ball,dist_zero_right] using hz
    have hx : |z 2|≤‖z‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm z (2 : Fin 3)
    simpa only [I,mem_Icc,neg_div] using abs_le.mp (hx.trans hnorm.le)
  refine ⟨K,hK,?_,?_⟩
  · intro z hz
    exact (hC (mem_image_of_mem _ (hcoord z hz))).trans hKC
  · intro z hz w hw
    have hb (t : ℝ) (ht : t∈I) : ‖deriv (fun x : ℝ => ((1+x)^2)⁻¹) t‖≤K := by
      rw [(coefficient_derivative t (hn t ht)).deriv]
      exact (hD (mem_image_of_mem _ ht)).trans hKD
    have hh := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun t ht => (coefficient_derivative t (hn t ht)).differentiableAt)
      hb (convex_Icc (-1/4 : ℝ) (1/4)) (hcoord w hw) (hcoord z hz)
    have hdist : |z 2-w 2|≤dist z w := by
      simpa only [Pi.sub_apply,Real.norm_eq_abs,dist_eq_norm] using norm_le_pi_norm (z-w) (2 : Fin 3)
    exact (show |coefficient z-coefficient w|≤K*|z 2-w 2| from hh).trans
      (mul_le_mul_of_nonneg_left hdist hK)

/-- A finite Schauder RHS supplier: only raw values and first-order
Lipschitz estimates enter. The coefficient and exponential are literal. -/
theorem forcing_holder (M A L : ℝ) (hM : 0≤M) (hA : 0≤A) (hL : 0≤L) :
    ∃ C : ℝ, 0≤C ∧ ∀ S : ℝ, 0≤S → ∀ V : Spatial → ℝ,
      (∀z∈scalarBall, |V z|≤M) →
      (∀z∈scalarBall, |V z|≤A*S) →
      (∀z∈scalarBall, ∀w∈scalarBall, |V z-V w|≤L*S*dist z w) →
      (∀z∈scalarBall, |forcing V z|≤C*S) ∧
      (∀z∈scalarBall, ∀w∈scalarBall,
        |forcing V z-forcing V w|≤C*S*(dist z w)^(1/3 : ℝ)) := by
  obtain ⟨K,hK,hb,hbd⟩ := coefficient_uniform
  let E : ℝ := 2*Real.exp (2*M)
  have hE : 0≤E := by dsimp [E]; positivity
  refine ⟨K*E*(A+L),by positivity,?_⟩
  intro S hS V hVM hVA hVL
  have hv (z : Spatial) (hz : z∈scalarBall) : |nonlinearity (V z)|≤E*(A*S) :=
    (nonlinearity_value M (V z) hM (hVM z hz)).trans
      (mul_le_mul_of_nonneg_left (hVA z hz) hE)
  have hd (z : Spatial) (hz : z∈scalarBall) (w : Spatial) (hw : w∈scalarBall) :
      |nonlinearity (V z)-nonlinearity (V w)|≤E*(L*S*dist z w) :=
    (nonlinearity_lipschitz M (V z) (V w) (hVM z hz) (hVM w hw)).trans
      (mul_le_mul_of_nonneg_left (hVL z hz w hw) hE)
  constructor
  · intro z hz
    rw [forcing,abs_mul]
    calc
      _ ≤ K*(E*(A*S)) := mul_le_mul (hb z hz) (hv z hz) (abs_nonneg _) hK
      _ ≤ K*(E*((A+L)*S)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith : A≤A+L) hS) hE) hK
      _ = _ := by ring
  · intro z hz w hw
    have hnz : ‖z‖<(1/4 : ℝ) := by simpa only [scalarBall,Metric.mem_ball,dist_zero_right] using hz
    have hnw : ‖w‖<(1/4 : ℝ) := by simpa only [scalarBall,Metric.mem_ball,dist_zero_right] using hw
    have hdist1 : dist z w≤1 := by
      have htri : dist z w≤‖z‖+‖w‖ := by simpa using dist_triangle z 0 w
      linarith
    have hpow : dist z w≤(dist z w)^(1/3 : ℝ) :=
      ratio_le_holder (1/3) _ (by norm_num) (by norm_num) dist_nonneg hdist1
    have he : forcing V z-forcing V w =
        coefficient z*(nonlinearity (V z)-nonlinearity (V w))+
          (coefficient z-coefficient w)*nonlinearity (V w) := by unfold forcing; ring
    rw [he]
    calc
      _ ≤ |coefficient z| * |nonlinearity (V z)-nonlinearity (V w)| +
          |coefficient z-coefficient w| * |nonlinearity (V w)| := by
        simpa only [abs_mul] using abs_add_le
          (coefficient z*(nonlinearity (V z)-nonlinearity (V w)))
          ((coefficient z-coefficient w)*nonlinearity (V w))
      _ ≤ K*(E*(L*S*dist z w))+(K*dist z w)*(E*(A*S)) := add_le_add
        (mul_le_mul (hb z hz) (hd z hz w hw) (abs_nonneg _) hK)
        (mul_le_mul (hbd z hz w hw) (hv w hw) (abs_nonneg _) (mul_nonneg hK dist_nonneg))
      _ = (K*E*(A+L))*S*dist z w := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)

end KWA3ScalarForcingHolder
