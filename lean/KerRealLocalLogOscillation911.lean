import AnalyticShapes713
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
set_option autoImplicit false
noncomputable section
namespace KerRealLocalLogOscillation911
open KWA3StaticSlices KWA3SliceCore KWSequential713

/-- The literal squared-coordinate ball of the accepted 908 specification. -/
noncomputable def coordinateBall (c : SpatialPoint) (R : ℝ) : Set SpatialPoint :=
  {z | 0 < R ∧ (∑ j : Fin 3, (z j - c j)^2) < R^2}

/-- An explicit change of normed carrier, never the Pi norm on SpatialPoint. -/
noncomputable def euclid (z : SpatialPoint) : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 _).symm z

theorem norm_euclid (z : SpatialPoint) :
    ‖euclid z‖ = Real.sqrt (∑ j : Fin 3, (z j)^2) := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  change ‖z j‖^2 = (z j)^2
  simp only [Real.norm_eq_abs, sq_abs]

theorem strand_norm (a : ℝ) (z : SpatialPoint) :
    strandRadius a z = ‖euclid ![z 0-a, z 1, z 2]‖ := by
  rw [norm_euclid]
  simp [strandRadius, Fin.sum_univ_three]

theorem strand_lipschitz (a : ℝ) (p c : SpatialPoint) :
    |strandRadius a p - strandRadius a c| ≤
      Real.sqrt (∑ j : Fin 3, (p j-c j)^2) := by
  have heq : euclid ![p 0-a, p 1, p 2] - euclid ![c 0-a, c 1, c 2] =
      euclid (fun j => p j-c j) := by
    ext j
    fin_cases j <;> simp [euclid]
  rw [strand_norm, strand_norm]
  simpa only [heq, norm_euclid] using
    abs_norm_sub_norm_le (euclid ![p 0-a, p 1, p 2]) (euclid ![c 0-a, c 1, c 2])

theorem displacement_lt (c p : SpatialPoint) (R : ℝ)
    (hp : p ∈ coordinateBall c R) :
    Real.sqrt (∑ j : Fin 3, (p j-c j)^2) < R := by
  exact (Real.sqrt_lt (Finset.sum_nonneg (fun j _ => sq_nonneg _)) hp.1.le).2 hp.2

theorem height_bounds (c p : SpatialPoint) (hc : c ∈ spatialH)
    (hp : p ∈ coordinateBall c (c 2/2)) :
    c 2/2 < p 2 ∧ p 2 < 3*(c 2)/2 := by
  have hs : (p 2-c 2)^2 ≤ ∑ j : Fin 3, (p j-c j)^2 :=
    Finset.single_le_sum (fun (j : Fin 3) _ => sq_nonneg (p j-c j))
      (Finset.mem_univ (2 : Fin 3))
  have ha := (Real.abs_le_sqrt hs).trans_lt (displacement_lt c p (c 2/2) hp)
  have hab := abs_lt.mp ha
  constructor <;> linarith

theorem ball_positive_height (c p : SpatialPoint) (hc : c ∈ spatialH)
    (hp : p ∈ coordinateBall c (c 2/2)) : p ∈ spatialH := by
  have hh := (height_bounds c p hc hp).1
  change 0 < c 2 at hc
  change 0 < p 2
  linarith

theorem height_le_strand (a : ℝ) (z : SpatialPoint) : z 2 ≤ strandRadius a z := by
  apply Real.le_sqrt_of_sq_le
  nlinarith [sq_nonneg (z 0-a), sq_nonneg (z 1)]

theorem strand_bounds (a : ℝ) (c p : SpatialPoint) (hc : c ∈ spatialH)
    (hp : p ∈ coordinateBall c (c 2/2)) :
    strandRadius a c/2 < strandRadius a p ∧
      strandRadius a p < 3*strandRadius a c/2 := by
  have ha := (strand_lipschitz a p c).trans_lt (displacement_lt c p (c 2/2) hp)
  have hab := abs_lt.mp ha
  have hcenter := height_le_strand a c
  constructor <;> linarith

theorem strand_pos (a : ℝ) (z : SpatialPoint) (hz : z ∈ spatialH) :
    0 < strandRadius a z := by
  change 0 < z 2 at hz
  exact hz.trans_le (height_le_strand a z)

/-- A scalar log comparison. The inequalities, unlike its conclusion, carry no logs. -/
theorem log_comparison (x y : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hxy : x ≤ 3*y) (hyx : y ≤ 3*x) :
    |Real.log x - Real.log y| ≤ Real.log 3 := by
  have h1 := Real.log_le_log hx hxy
  have h2 := Real.log_le_log hy hyx
  rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (ne_of_gt hy)] at h1
  rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (ne_of_gt hx)] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem height_log_comparison (c p q : SpatialPoint) (hc : c ∈ spatialH)
    (hp : p ∈ coordinateBall c (c 2/2)) (hq : q ∈ coordinateBall c (c 2/2)) :
    |Real.log (p 2)-Real.log (q 2)| ≤ Real.log 3 := by
  have hpH := ball_positive_height c p hc hp
  have hqH := ball_positive_height c q hc hq
  have hpB := height_bounds c p hc hp
  have hqB := height_bounds c q hc hq
  apply log_comparison _ _ hpH hqH <;> linarith

theorem strand_log_comparison (a : ℝ) (c p q : SpatialPoint) (hc : c ∈ spatialH)
    (hp : p ∈ coordinateBall c (c 2/2)) (hq : q ∈ coordinateBall c (c 2/2)) :
    |Real.log (strandRadius a p)-Real.log (strandRadius a q)| ≤ Real.log 3 := by
  have hpP := strand_pos a p (ball_positive_height c p hc hp)
  have hqP := strand_pos a q (ball_positive_height c q hc hq)
  have hpB := strand_bounds a c p hc hp
  have hqB := strand_bounds a c q hc hq
  apply log_comparison _ _ hpP hqP <;> linarith

theorem log_product (a : ℝ) (z : SpatialPoint) (hz : z ∈ spatialH) :
    Real.log (z 2 * strandRadius a z * strandRadius (-a) z) =
      Real.log (z 2) + Real.log (strandRadius a z) + Real.log (strandRadius (-a) z) := by
  have h1 := strand_pos a z hz
  have h2 := strand_pos (-a) z hz
  change 0 < z 2 at hz
  rw [Real.log_mul (ne_of_gt (mul_pos hz h1)) (ne_of_gt h2),
    Real.log_mul (ne_of_gt hz) (ne_of_gt h1)]

theorem log_product_oscillation (a : ℝ) (c p q : SpatialPoint) (hc : c ∈ spatialH)
    (hp : p ∈ coordinateBall c (c 2/2)) (hq : q ∈ coordinateBall c (c 2/2)) :
    |Real.log (p 2 * strandRadius a p * strandRadius (-a) p) -
      Real.log (q 2 * strandRadius a q * strandRadius (-a) q)| ≤ 3*Real.log 3 := by
  rw [log_product a p (ball_positive_height c p hc hp),
    log_product a q (ball_positive_height c q hc hq)]
  have h0 := abs_le.mp (height_log_comparison c p q hc hp hq)
  have h1 := abs_le.mp (strand_log_comparison a c p q hc hp hq)
  have h2 := abs_le.mp (strand_log_comparison (-a) c p q hc hp hq)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem local_log_oscillation (a M : ℝ) (b : SpatialPoint → ℝ)
    (hM : 0 ≤ M)
    (hb : ∀ z ∈ spatialH,
      |b z - Real.log (z 2 * strandRadius a z * strandRadius (-a) z)| ≤ M)
    (c : SpatialPoint) (hc : c ∈ spatialH) :
    ∀ p ∈ coordinateBall c (c 2 / 2), ∀ q ∈ coordinateBall c (c 2 / 2),
      |b p - b q| ≤ 2*M + 3*Real.log 3 := by
  intro p hp q hq
  have hpE := abs_le.mp (hb p (ball_positive_height c p hc hp))
  have hqE := abs_le.mp (hb q (ball_positive_height c q hc hq))
  have hL := abs_le.mp (log_product_oscillation a c p q hc hp hq)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end KerRealLocalLogOscillation911
