import UpperFactors169
set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped BigOperators
namespace GmWeightedExpLaurentSixJet175

noncomputable def coeff (d : ℕ) : ℕ → ℝ
  | 0 => 1
  | m+1 => -(coeff d m * (d+m))

theorem inverse_step (n : ℕ) (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ => (y⁻¹)^n) (-(n:ℝ)*(x⁻¹)^(n+1)) x := by
  convert (hasDerivAt_inv hx).pow n using 1
  cases n with
  | zero => simp
  | succ n => simp only [Nat.add_sub_cancel, inv_pow]; ring

theorem inverse_jet (d m : ℕ) (x : ℝ) (hx : x ≠ 0) :
    iteratedDeriv m (fun y : ℝ => (y⁻¹)^d) x = coeff d m * (x⁻¹)^(d+m) := by
  induction m generalizing x with
  | zero => simp [coeff]
  | succ m ih =>
    rw [iteratedDeriv_succ]
    have he : iteratedDeriv m (fun y : ℝ => (y⁻¹)^d) =ᶠ[nhds x]
        (fun y : ℝ => coeff d m * (y⁻¹)^(d+m)) := by
      filter_upwards [eventually_ne_nhds hx] with y hy
      exact ih y hy
    rw [he.deriv_eq]
    convert ((inverse_step (d+m) x hx).const_mul (coeff d m)).deriv using 1
    simp only [coeff, Nat.cast_add, Nat.add_assoc]
    ring

theorem inverse_weight (d m : ℕ) (x : ℝ) (hx : 0 < x) :
    x^(d+m) * |iteratedDeriv m (fun y : ℝ => (y⁻¹)^d) x| = |coeff d m| := by
  rw [inverse_jet d m x (ne_of_gt hx), abs_mul,
    abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hx.le) _)]
  calc
    _ = |coeff d m| * (x * x⁻¹)^(d+m) := by rw [mul_pow]; ring
    _ = _ := by rw [mul_inv_cancel₀ (ne_of_gt hx), one_pow, mul_one]

theorem moment (k : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    x^k * Real.exp (-x) ≤ (2:ℝ)^k * (k.factorial:ℝ) * Real.exp (-x/2) := by
  have hf : 0 < (k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hb := (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp (x/2) (by positivity) k)
  rw [mul_comm (Real.exp (x/2))] at hb
  have he : Real.exp (x/2) * Real.exp (-x) = Real.exp (-x/2) := by
    rw [← Real.exp_add]; congr 1; ring
  calc
    x^k * Real.exp (-x) = (2:ℝ)^k * ((x/2)^k * Real.exp (-x)) := by
      rw [← mul_assoc, ← mul_pow]; congr 2; ring
    _ ≤ (2:ℝ)^k * (((k.factorial:ℝ) * Real.exp (x/2)) * Real.exp (-x)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le) (by positivity)
    _ = _ := by rw [mul_assoc (k.factorial:ℝ), he]; ring

theorem inv_smooth (d n : ℕ) (x : ℝ) (hx : x ≠ 0) :
    ContDiffAt ℝ n (fun y : ℝ => (y⁻¹)^d) x := (contDiffAt_id.inv hx).pow d

theorem exp_smooth (h : ℝ) (n : ℕ) (x : ℝ) :
    ContDiffAt ℝ n (fun y : ℝ => Real.exp (-(h*y))) x :=
  (contDiffAt_const.mul contDiffAt_id).neg.exp

theorem exp_jet (h : ℝ) (hh : 0 ≤ h) (k : ℕ) (x : ℝ) :
    |iteratedDeriv k (fun y : ℝ => Real.exp (-(h*y))) x| = h^k * Real.exp (-(h*x)) := by
  have he : (fun y : ℝ => Real.exp (-(h*y))) = (fun y : ℝ => Real.exp ((-h)*y)) := by
    funext y; congr 1; ring
  rw [he, congrFun (iteratedDeriv_exp_const_mul k (-h)) x, abs_mul, abs_pow,
    abs_neg, abs_of_nonneg hh, abs_of_pos (Real.exp_pos _)]
  congr 2; ring

noncomputable def bound (d m : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (m+1), (m.choose i:ℝ) * |coeff d i| *
    ((2:ℝ)^(m-i) * ((m-i).factorial:ℝ))

theorem bound_nonneg (d m : ℕ) : 0 ≤ bound d m := by
  unfold bound; exact Finset.sum_nonneg (fun i hi => by positivity)

theorem weighted_bound (d m : ℕ) (h x : ℝ) (hh : 0 ≤ h) (hx : 0 < x) :
    x^(d+m) * |iteratedDeriv m (fun y : ℝ => Real.exp (-(h*y)) * (y⁻¹)^d) x| ≤
      bound d m * Real.exp (-(h*x)/2) := by
  let f : ℝ → ℝ := fun y => (y⁻¹)^d
  let g : ℝ → ℝ := fun y => Real.exp (-(h*y))
  have hs : UniqueDiffOn ℝ (Set.Ioi (0:ℝ)) := isOpen_Ioi.uniqueDiffOn
  have hf (n : ℕ) : ContDiffOn ℝ n f (Set.Ioi (0:ℝ)) :=
    fun y hy => (inv_smooth d n y (ne_of_gt hy)).contDiffWithinAt
  have hg (n : ℕ) : ContDiffOn ℝ n g (Set.Ioi (0:ℝ)) :=
    fun y _ => (exp_smooth h n y).contDiffWithinAt
  have hb := norm_iteratedFDerivWithin_mul_le (hf m) (hg m) hs hx (n := m) le_rfl
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hs
    ((inv_smooth d m x (ne_of_gt hx)).mul (exp_smooth h m x)) hx,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at hb
  have heF (k : ℕ) : ‖iteratedFDerivWithin ℝ k f (Set.Ioi (0:ℝ)) x‖ =
      |iteratedDeriv k f x| := by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hs (inv_smooth d k x (ne_of_gt hx)) hx,
      norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  have heG (k : ℕ) : ‖iteratedFDerivWithin ℝ k g (Set.Ioi (0:ℝ)) x‖ =
      |iteratedDeriv k g x| := by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hs (exp_smooth h k x) hx,
      norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  simp only [heF, heG] at hb
  have heq : (fun y => Real.exp (-(h*y)) * (y⁻¹)^d) = (fun y => f y * g y) := by
    funext y; dsimp [f,g]; ring
  rw [heq]
  apply (mul_le_mul_of_nonneg_left hb (pow_nonneg hx.le _)).trans
  rw [bound, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hi' : i ≤ m := by have := Finset.mem_range.mp hi; omega
  have hp : d+m = (d+i)+(m-i) := by omega
  have hw := inverse_weight d i x hx
  have hmom := moment (m-i) (h*x) (mul_nonneg hh hx.le)
  change x^(d+m) * ((m.choose i:ℝ) * |iteratedDeriv i (fun y : ℝ => (y⁻¹)^d) x| *
    |iteratedDeriv (m-i) (fun y : ℝ => Real.exp (-(h*y))) x|) ≤ _
  rw [exp_jet h hh, hp, pow_add]
  calc
    _ = (m.choose i:ℝ) * (x^(d+i) * |iteratedDeriv i (fun y : ℝ => (y⁻¹)^d) x|) *
      ((h*x)^(m-i) * Real.exp (-(h*x))) := by rw [mul_pow]; ring
    _ = (m.choose i:ℝ) * |coeff d i| * ((h*x)^(m-i) * Real.exp (-(h*x))) := by rw [hw]
    _ ≤ (m.choose i:ℝ) * |coeff d i| *
      ((2:ℝ)^(m-i) * ((m-i).factorial:ℝ) * Real.exp (-(h*x)/2)) :=
      mul_le_mul_of_nonneg_left hmom (by positivity)
    _ = _ := by ring

noncomputable def common : ℝ := 1 + ∑ d ∈ Finset.range 5, ∑ m ∈ Finset.range 7, bound d m

theorem common_pos : 0 < common := by
  have hs : 0 ≤ ∑ d ∈ Finset.range 5, ∑ m ∈ Finset.range 7, bound d m :=
    Finset.sum_nonneg (fun d _ => Finset.sum_nonneg (fun m _ => bound_nonneg d m))
  unfold common; linarith

theorem bound_le_common (d m : ℕ) (hd : d ≤ 4) (hm : m ≤ 6) : bound d m ≤ common := by
  have h1 := Finset.single_le_sum (fun k (_ : k ∈ Finset.range 7) => bound_nonneg d k)
    (show m ∈ Finset.range 7 by simp; omega)
  have h2 : (∑ k ∈ Finset.range 7, bound d k) ≤
      ∑ j ∈ Finset.range 5, ∑ k ∈ Finset.range 7, bound j k := Finset.single_le_sum
    (fun j (_ : j ∈ Finset.range 5) => Finset.sum_nonneg (fun k _ => bound_nonneg j k))
    (show d ∈ Finset.range 5 by simp; omega)
  unfold common; linarith

theorem weighted_exp_laurent_sixjet175 :
    ∃ C : ℝ, 0 < C ∧
      ∀ d : ℕ, d ≤ 4 → ∀ h : ℝ, 0 ≤ h →
        (∀ l : ℝ, 1 ≤ l →
          ContDiffAt ℝ 6 (fun t : ℝ => Real.exp (-(h * t)) * (t⁻¹)^d) l) ∧
        ∀ m : ℕ, m ≤ 6 → ∀ l : ℝ, 1 ≤ l →
          l^(d + m) *
            |iteratedDeriv m (fun t : ℝ => Real.exp (-(h * t)) * (t⁻¹)^d) l| ≤
              C * Real.exp (-(h * l) / 2) := by
  refine ⟨common, common_pos, ?_⟩
  intro d hd h hh
  constructor
  · intro l hl
    exact (exp_smooth h 6 l).mul (inv_smooth d 6 l (by linarith))
  · intro m hm l hl
    exact (weighted_bound d m h l hh (by linarith)).trans
      (mul_le_mul_of_nonneg_right (bound_le_common d m hd hm) (Real.exp_pos _).le)
end GmWeightedExpLaurentSixJet175
