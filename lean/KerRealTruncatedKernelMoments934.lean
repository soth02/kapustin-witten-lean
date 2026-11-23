import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.Unique

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace KerRealTruncatedKernelMoments934
abbrev Z := Fin 3 → ℝ
noncomputable def radiusSq (t : Z) : ℝ := ∑ j : Fin 3, (t j)^2
noncomputable def radius (t : Z) : ℝ := Real.sqrt (radiusSq t)
noncomputable def c0 : ℝ := (4 * Real.pi)⁻¹
noncomputable def kernel (t : Z) : ℝ :=
  if 0 < radius t ∧ radius t < 2 then c0 / (radius t)^2 else 0
noncomputable def momentBound (p : ℝ) : ℝ :=
  c0 ^ p * (64 + 8 * (2 : ℝ) ^ (2*p) / (1 - (2 : ℝ) ^ (-(3-2*p))))
noncomputable def fixedD : ℝ := momentBound (4/3 : ℝ) ^ (3/4 : ℝ)

theorem radiusSq_nonneg (t : Z) : 0 ≤ radiusSq t :=
  Finset.sum_nonneg fun j _ => sq_nonneg (t j)

theorem radius_nonneg (t : Z) : 0 ≤ radius t := Real.sqrt_nonneg _

theorem radius_sq (t : Z) : radius t ^ 2 = radiusSq t :=
  Real.sq_sqrt (radiusSq_nonneg t)

theorem continuous_radiusSq : Continuous radiusSq := by
  unfold radiusSq
  exact continuous_finset_sum _ fun j _ => (continuous_apply j).pow 2

theorem continuous_radius : Continuous radius := continuous_radiusSq.sqrt

theorem c0_pos : 0 < c0 := by
  unfold c0
  positivity

theorem kernel_measurable_nonneg :
    Measurable kernel ∧ ∀ t : Z, 0 ≤ kernel t := by
  constructor
  · unfold kernel
    apply Measurable.ite
      ((measurableSet_lt measurable_const continuous_radius.measurable).inter
        (measurableSet_lt continuous_radius.measurable measurable_const))
      (measurable_const.div (continuous_radius.measurable.pow_const 2)) measurable_const
  · intro t
    unfold kernel
    split_ifs
    · exact div_nonneg c0_pos.le (sq_nonneg _)
    · exact le_rfl

theorem coord_abs_le_radius (t : Z) (j : Fin 3) : |t j| ≤ radius t := by
  have h : (t j)^2 ≤ radiusSq t :=
    Finset.single_le_sum (fun i _ => sq_nonneg (t i)) (Finset.mem_univ j)
  nlinarith [sq_abs (t j), radius_sq t, radius_nonneg t, abs_nonneg (t j)]

noncomputable def box (R : ℝ) : Set Z := Set.pi Set.univ fun _ => Set.Ioo (-R) R

theorem volume_box (R : ℝ) (hR : 0 ≤ R) :
    volume (box R) = ENNReal.ofReal ((2*R)^3) := by
  rw [box, Real.volume_pi_Ioo]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
  rw [show R - -R = 2*R by ring]
  rw [ENNReal.ofReal_pow (by positivity : 0 ≤ 2*R)]
  ring

theorem volume_radius_lt_le (R : ℝ) :
    volume {t : Z | radius t < R} ≤ ENNReal.ofReal ((2*R)^3) := by
  by_cases hR : 0 ≤ R
  swap
  · have he : {t : Z | radius t < R} = ∅ := by
      apply Set.eq_empty_iff_forall_not_mem.mpr
      intro t ht
      exact hR ((radius_nonneg t).trans ht.le)
    rw [he, measure_empty]
    exact zero_le _
  rw [← volume_box R hR]
  apply measure_mono
  intro t ht
  simp only [box, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioo]
  intro j
  exact abs_lt.mp ((coord_abs_le_radius t j).trans_lt ht)

theorem momentBound_one : momentBound 1 = 128*c0 := by
  norm_num [momentBound, Real.rpow_neg, Real.rpow_one]
  ring

theorem translated_integrable {p : ℝ}
    (h : Integrable (fun t : Z => kernel t ^ p) (volume : Measure Z)) (z : Z) :
    Integrable (fun q : Z => kernel (z-q)^p) (volume : Measure Z) := by
  exact h.comp_sub_left z

theorem translated_integral (p : ℝ) (z : Z) :
    (∫ q : Z, kernel (z-q)^p) = (∫ t : Z, kernel t^p) := by
  exact integral_sub_left_eq_self (fun t : Z => kernel t ^ p) volume z

end KerRealTruncatedKernelMoments934

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace KerRealTruncatedKernelMoments934

noncomputable def shell (n : ℕ) : Set Z :=
  {t | (1/2 : ℝ)^(n+1) ≤ radius t ∧ radius t < (1/2 : ℝ)^n}

noncomputable def outer : Set Z := {t | 1 ≤ radius t ∧ radius t < 2}

theorem measurableSet_shell (n : ℕ) : MeasurableSet (shell n) :=
  (measurableSet_le measurable_const continuous_radius.measurable).inter
    (measurableSet_lt continuous_radius.measurable measurable_const)

theorem measurableSet_outer : MeasurableSet outer :=
  (measurableSet_le measurable_const continuous_radius.measurable).inter
    (measurableSet_lt continuous_radius.measurable measurable_const)

theorem shell_cover {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ∃ n : ℕ, (1/2 : ℝ)^(n+1) ≤ r ∧ r < (1/2 : ℝ)^n := by
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near_of_lt_one hr hr1.le
    (by norm_num : (0:ℝ)<1/2) (by norm_num : (1/2:ℝ)<1)
  by_cases heq : r = (1/2 : ℝ)^n
  · cases n with
    | zero => simp at heq; linarith
    | succ n =>
      refine ⟨n, heq.ge, ?_⟩
      rw [heq, pow_succ]
      nlinarith [pow_pos (by norm_num : (0:ℝ)<1/2) n]
  · exact ⟨n, hn.le, lt_of_le_of_ne hn' heq⟩

theorem volume_shell_le (n : ℕ) :
    volume (shell n) ≤ ENNReal.ofReal ((2*(1/2 : ℝ)^n)^3) :=
  (measure_mono (fun _ ht => ht.2)).trans (volume_radius_lt_le _)

theorem kernel_shell_bound (p : ℝ) (hp : 0 ≤ p) (n : ℕ)
    (t : Z) (ht : t ∈ shell n) :
    kernel t ^ p ≤ (c0 / ((1/2 : ℝ)^(n+1))^2)^p := by
  have hb : (0:ℝ) < (1/2 : ℝ)^(n+1) := pow_pos (by norm_num) _
  have hr : 0 < radius t := hb.trans_le ht.1
  have hu : radius t < 2 := lt_of_lt_of_le ht.2
    ((pow_le_one₀ (by norm_num) (by norm_num)).trans (by norm_num : (1:ℝ)≤2))
  rw [kernel, if_pos ⟨hr, hu⟩]
  apply Real.rpow_le_rpow (div_nonneg c0_pos.le (sq_nonneg _)) _ hp
  apply div_le_div_of_nonneg_left c0_pos.le (sq_pos_of_pos hb)
  have hl := ht.1
  nlinarith [radius_nonneg t]

theorem shell_lintegral_bound (p : ℝ) (hp : 0 ≤ p) (n : ℕ) :
    (∫⁻ t in shell n, ENNReal.ofReal (kernel t ^ p)) ≤
      ENNReal.ofReal ((c0 / ((1/2 : ℝ)^(n+1))^2)^p *
        (2*(1/2 : ℝ)^n)^3) := by
  calc
    _ ≤ ∫⁻ _t in shell n, ENNReal.ofReal ((c0 / ((1/2 : ℝ)^(n+1))^2)^p) :=
      setLIntegral_mono measurable_const fun t ht =>
        ENNReal.ofReal_le_ofReal (kernel_shell_bound p hp n t ht)
    _ = ENNReal.ofReal ((c0 / ((1/2 : ℝ)^(n+1))^2)^p) * volume (shell n) := by
      simp
    _ ≤ ENNReal.ofReal ((c0 / ((1/2 : ℝ)^(n+1))^2)^p) *
        ENNReal.ofReal ((2*(1/2 : ℝ)^n)^3) :=
      mul_le_mul_left' (volume_shell_le n) _
    _ = _ := (ENNReal.ofReal_mul (Real.rpow_nonneg
      (div_nonneg c0_pos.le (sq_nonneg _)) _)).symm

theorem shell_coefficient (p : ℝ) (n : ℕ) :
    (c0 / ((1/2 : ℝ)^(n+1))^2)^p * (2*(1/2 : ℝ)^n)^3 =
      (8*c0^p*(2:ℝ)^(2*p))*((2:ℝ)^(-(3-2*p)))^n := by
  have htwo : (0:ℝ) < 2 := by norm_num
  have hscale (m : ℕ) : (1/2 : ℝ)^m = (2:ℝ)^(-(m:ℝ)) := by
    rw [show (1/2:ℝ) = (2:ℝ)⁻¹ by norm_num, ← Real.rpow_natCast,
      Real.inv_rpow htwo.le, ← Real.rpow_neg htwo.le]
  have hden : (((1/2 : ℝ)^(n+1))^2)^p = (2:ℝ)^(-(2*p*((n:ℝ)+1))) := by
    rw [hscale, ← Real.rpow_natCast_mul (by positivity : (0:ℝ) ≤ 2^(-(↑(n+1):ℝ))) 2 p,
      ← Real.rpow_mul htwo.le]
    congr 1
    push_cast
    ring
  rw [Real.div_rpow c0_pos.le (sq_nonneg _), hden,
    Real.rpow_neg htwo.le, div_inv_eq_mul]
  have hb : (2*(1/2 : ℝ)^n)^3 = (8:ℝ)*(2:ℝ)^(-(3*(n:ℝ))) := by
    rw [mul_pow, hscale, ← Real.rpow_mul_natCast htwo.le]
    norm_num only [Nat.cast_ofNat]
    congr 2 <;> ring
  rw [hb, ← Real.rpow_mul_natCast htwo.le]
  have hexp : 2*p*((n:ℝ)+1) + -(3*(n:ℝ)) =
      2*p + (-(3-2*p))*(n:ℝ) := by push_cast; ring
  calc
    _ = 8*c0^p * ((2:ℝ)^(2*p*((n:ℝ)+1)) * (2:ℝ)^(-(3*(n:ℝ)))) := by ring
    _ = 8*c0^p * (2:ℝ)^(2*p + (-(3-2*p))*(n:ℝ)) := by
      rw [← Real.rpow_add htwo, hexp]
    _ = _ := by rw [Real.rpow_add htwo]; ring

theorem outer_lintegral_bound (p : ℝ) (hp : 0 ≤ p) :
    (∫⁻ t in outer, ENNReal.ofReal (kernel t ^ p)) ≤ ENNReal.ofReal (64*c0^p) := by
  calc
    _ ≤ ∫⁻ _t in outer, ENNReal.ofReal (c0^p) := by
      apply setLIntegral_mono measurable_const
      intro t ht
      apply ENNReal.ofReal_le_ofReal
      apply Real.rpow_le_rpow (kernel_measurable_nonneg.2 t) _ hp
      have hr : 0 < radius t := lt_of_lt_of_le zero_lt_one ht.1
      rw [kernel, if_pos ⟨hr, ht.2⟩]
      apply (div_le_iff₀ (sq_pos_of_pos hr)).mpr
      have hc := c0_pos.le
      have hl := ht.1
      nlinarith [sq_nonneg (radius t - 1)]
    _ = ENNReal.ofReal (c0^p) * volume outer := by simp
    _ ≤ ENNReal.ofReal (c0^p) * ENNReal.ofReal (64:ℝ) := by
      apply mul_le_mul_left'
      apply (measure_mono fun _ ht => ht.2).trans
      have h := volume_radius_lt_le (2:ℝ)
      norm_num at h
      simpa only [ENNReal.ofReal_ofNat] using h
    _ = _ := by rw [← ENNReal.ofReal_mul (Real.rpow_nonneg c0_pos.le _)]; congr 1; ring

theorem kernel_pow_measurable (p : ℝ) : Measurable (fun t : Z => kernel t ^ p) :=
  kernel_measurable_nonneg.1.pow_const p

theorem momentBound_pos (p : ℝ) (hp : p = 1 ∨ p = (4/3:ℝ)) : 0 < momentBound p := by
  have hgap : 0 < 3-2*p := by rcases hp with rfl | rfl <;> norm_num
  have hr : (2:ℝ)^(-(3-2*p)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  unfold momentBound
  have hd : 0 < 1 - (2:ℝ)^(-(3-2*p)) := by linarith
  have ht : 0 < 8 * (2:ℝ)^(2*p) / (1 - (2:ℝ)^(-(3-2*p))) :=
    div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)) hd
  exact mul_pos (Real.rpow_pos_of_pos c0_pos _) (by linarith)

theorem moment_lintegral_bound (p : ℝ) (hp : p = 1 ∨ p = (4/3:ℝ)) :
    (∫⁻ t : Z, ENNReal.ofReal (kernel t ^ p)) ≤ ENNReal.ofReal (momentBound p) := by
  classical
  have hp0 : 0 < p := by rcases hp with rfl | rfl <;> norm_num
  have hgap : 0 < 3-2*p := by rcases hp with rfl | rfl <;> norm_num
  let r : ℝ := (2:ℝ)^(-(3-2*p))
  let C : ℝ := 8*c0^p*(2:ℝ)^(2*p)
  have hr0 : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hc := c0_pos
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hsummable : Summable (fun n : ℕ => C*r^n) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left C
  have hsum : (∑' n : ℕ, ENNReal.ofReal (C*r^n)) = ENNReal.ofReal (C/(1-r)) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg hC (pow_nonneg hr0 n)) hsummable]
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]
  have hsupp : Function.support (fun t : Z => ENNReal.ofReal (kernel t^p)) ⊆
      outer ∪ ⋃ n : ℕ, shell n := by
    intro t ht
    have hactive : 0 < radius t ∧ radius t < 2 := by
      by_contra h
      have hz : kernel t = 0 := by simp [kernel, h]
      exact ht (by simp [hz, Real.zero_rpow hp0.ne'])
    by_cases hr : 1 ≤ radius t
    · exact Or.inl ⟨hr, hactive.2⟩
    · obtain ⟨n, hn⟩ := shell_cover hactive.1 (lt_of_not_ge hr)
      exact Or.inr (mem_iUnion.mpr ⟨n, hn⟩)
  calc
    _ = ∫⁻ t in outer ∪ ⋃ n : ℕ, shell n, ENNReal.ofReal (kernel t^p) :=
      (setLIntegral_eq_of_support_subset hsupp).symm
    _ ≤ (∫⁻ t in outer, ENNReal.ofReal (kernel t^p)) +
        ∫⁻ t in ⋃ n : ℕ, shell n, ENNReal.ofReal (kernel t^p) :=
      lintegral_union_le _ _ _
    _ ≤ ENNReal.ofReal (64*c0^p) + ∑' n : ℕ, ENNReal.ofReal (C*r^n) := by
      apply add_le_add (outer_lintegral_bound p hp0.le)
      apply (lintegral_iUnion_le _ _).trans
      apply ENNReal.tsum_le_tsum
      intro n
      exact (shell_lintegral_bound p hp0.le n).trans_eq (by rw [shell_coefficient])
    _ = ENNReal.ofReal (momentBound p) := by
      rw [hsum, ← ENNReal.ofReal_add (by positivity : 0 ≤ 64*c0^p)
        (div_nonneg hC (sub_nonneg.mpr hr1.le))]
      congr 1
      dsimp [C, r, momentBound]
      ring

theorem translated_moments (p : ℝ) (hp : p = 1 ∨ p = (4/3 : ℝ)) :
    Integrable (fun t : Z => kernel t ^ p) (volume : Measure Z) ∧
    0 ≤ (∫ t : Z, kernel t ^ p) ∧
    (∫ t : Z, kernel t ^ p) ≤ momentBound p ∧
    ∀ z : Z,
      Integrable (fun q : Z => kernel (z-q) ^ p) (volume : Measure Z) ∧
      (∫ q : Z, kernel (z-q) ^ p) = (∫ t : Z, kernel t ^ p) := by
  have hnonneg : ∀ t : Z, 0 ≤ kernel t^p := fun t =>
    Real.rpow_nonneg (kernel_measurable_nonneg.2 t) p
  have hm : AEStronglyMeasurable (fun t : Z => kernel t^p) (volume : Measure Z) :=
    (kernel_pow_measurable p).aestronglyMeasurable
  have hb := moment_lintegral_bound p hp
  have hi : Integrable (fun t : Z => kernel t^p) (volume : Measure Z) := by
    refine ⟨hm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hnonneg)]
    exact hb.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hi, integral_nonneg hnonneg, ?_, fun z => ⟨translated_integrable hi z, translated_integral p z⟩⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hnonneg) hm]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq
    (ENNReal.toReal_ofReal (momentBound_pos p hp).le)

theorem fixedD_pos_and_bound :
    0 < fixedD ∧ ∀ z : Z,
      (∫ q : Z, kernel (z-q) ^ (4/3 : ℝ)) ^ (3/4 : ℝ) ≤ fixedD := by
  constructor
  · exact Real.rpow_pos_of_pos (momentBound_pos _ (Or.inr rfl)) _
  · intro z
    have h := translated_moments (4/3:ℝ) (Or.inr rfl)
    rw [(h.2.2.2 z).2]
    exact Real.rpow_le_rpow h.2.1 h.2.2.1 (by norm_num)

end KerRealTruncatedKernelMoments934
