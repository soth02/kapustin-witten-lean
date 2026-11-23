import A3HolderSpace
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
namespace KWA3HolderWeight
open KWTargetPerturbation KWTargetApproximation KWA3HolderSpace Set

theorem rpow_ratio_lipschitz (e : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc (1/2 : ℝ) (3/2),
      |t^e-1| ≤ L*|t-1| := by
  have hc : ContinuousOn (fun t : ℝ => e*t^(e-1)) (Icc (1/2 : ℝ) (3/2)) :=
    continuousOn_const.mul (continuousOn_id.rpow_const (fun t ht => Or.inl (by
      change t ≠ 0
      linarith [ht.1])))
  obtain ⟨L,hL⟩ := isCompact_Icc.bddAbove_image hc.norm
  refine ⟨max L 0,le_max_right _ _,?_⟩
  intro t ht
  have hd (x : ℝ) (hx : x ∈ Icc (1/2 : ℝ) (3/2)) :=
    Real.hasDerivAt_rpow_const (p := e) (x := x) (Or.inl (by linarith [hx.1]))
  have hb (x : ℝ) (hx : x ∈ Icc (1/2 : ℝ) (3/2)) :
      ‖deriv (fun x : ℝ => x^e) x‖ ≤ max L 0 := by
    rw [(hd x hx).deriv]
    exact (hL (mem_image_of_mem _ hx)).trans (le_max_left _ _)
  have hm := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x hx => (hd x hx).differentiableAt) hb (convex_Icc (1/2 : ℝ) (3/2))
    (show (1 : ℝ) ∈ Icc (1/2 : ℝ) (3/2) by norm_num) ht
  simpa only [Real.one_rpow,Real.norm_eq_abs] using hm

theorem height_power_local_bound (e : ℝ) (he : 0 ≤ e) (L : ℝ) (hL : 0 ≤ L)
    (hLip : ∀ t ∈ Icc (1/2 : ℝ) (3/2), |t^e-1| ≤ L*|t-1|)
    (p q : Point) (hp : 0 < p 3) (hp1 : p 3 ≤ 1) (hq : 0 < q 3)
    (hpq : dist p q ≤ p 3/2) :
    |(p 3)^e-(q 3)^e| ≤ L*(dist p q/p 3) := by
  have hcoord : |p 3-q 3| ≤ dist p q := by
    simpa only [Pi.sub_apply,Real.norm_eq_abs,dist_eq_norm] using norm_le_pi_norm (p-q) (3 : Fin 4)
  have hr : q 3/p 3 ∈ Icc (1/2 : ℝ) (3/2) := by
    have hab := abs_le.mp (hcoord.trans hpq)
    constructor
    · apply (le_div_iff₀ hp).2
      linarith
    · apply (div_le_iff₀ hp).2
      linarith
  have hpow : (q 3)^e = (p 3)^e * (q 3/p 3)^e := by
    rw [←Real.mul_rpow hp.le (div_nonneg hq.le hp.le),mul_div_cancel₀ _ hp.ne']
  have hratio : |q 3/p 3-1| = |p 3-q 3|/p 3 := by
    rw [div_sub_one hp.ne',abs_div,abs_of_pos hp,abs_sub_comm]
  have hv : (p 3)^e ≤ 1 := Real.rpow_le_one hp.le hp1 he
  calc
    |(p 3)^e-(q 3)^e| = (p 3)^e * |(q 3/p 3)^e-1| := by
      rw [hpow]
      have hh : (p 3)^e-(p 3)^e*(q 3/p 3)^e = (p 3)^e*(1-(q 3/p 3)^e) := by ring
      rw [hh,abs_mul,abs_of_nonneg (Real.rpow_nonneg hp.le e),abs_sub_comm]
    _ ≤ (p 3)^e*(L*|q 3/p 3-1|) :=
      mul_le_mul_of_nonneg_left (hLip _ hr) (Real.rpow_nonneg hp.le _)
    _ ≤ L*|q 3/p 3-1| := mul_le_of_le_one_left (mul_nonneg hL (abs_nonneg _)) hv
    _ ≤ L*(dist p q/p 3) := by
      rw [hratio]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hcoord hp.le) hL

theorem scaledHolder_height_power {Ω : Set Point} (hΩ : HeightPatch Ω)
    (e gamma : ℝ) (he : 0 ≤ e) (hgamma : 0 < gamma) (hgamma1 : gamma ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ScaledHolderBound Ω gamma C (fun p => (p 3)^e) := by
  obtain ⟨L,hL,hLip⟩ := rpow_ratio_lipschitz e
  refine ⟨max 1 L,le_trans (by norm_num) (le_max_left _ _),?_,?_⟩
  · intro p hp
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (hΩ p hp).1.le _)]
    exact (Real.rpow_le_one (hΩ p hp).1.le (hΩ p hp).2 he).trans (le_max_left _ _)
  · intro p hp q hq hpq
    have hy := (hΩ p hp).1
    have hx0 : 0 ≤ dist p q/p 3 := div_nonneg dist_nonneg hy.le
    have hx1 : dist p q/p 3 ≤ 1 := (div_le_iff₀ hy).2 (by linarith)
    have hxpow : dist p q/p 3 ≤ (dist p q/p 3)^gamma := by
      by_cases hz : dist p q/p 3 = 0
      · simp [hz,Real.zero_rpow hgamma.ne']
      · have hxpos : 0 < dist p q/p 3 := lt_of_le_of_ne hx0 (Ne.symm hz)
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hxpos hx1 hgamma1
    rw [Real.norm_eq_abs]
    exact (height_power_local_bound e he L hL hLip p q hy (hΩ p hp).2 (hΩ q hq).1 hpq).trans
      ((mul_le_mul_of_nonneg_left hxpow hL).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hx0 _)))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem normalized_weight_change (a b : ℝ) (f : Point → E) (p : Point) (hp : 0 < p 3) :
    normalizedField b f p = (p 3)^(a-b) • normalizedField a f p := by
  rw [normalizedField,normalizedField,smul_smul,←Real.rpow_add hp]
  congr 2
  ring

/-- Lowering the weight requires no extra mapping hypothesis. The height
multiplier's local Hölder estimate is derived from its actual derivative. -/
theorem weightedHolder_lower_weight {Ω : Set Point} {a b gamma : ℝ} {f : Point → E}
    (hΩ : HeightPatch Ω) (hba : b ≤ a) (hgamma : 0 < gamma) (hgamma1 : gamma ≤ 1)
    (hf : WeightedHolderOn Ω a gamma f) : WeightedHolderOn Ω b gamma f := by
  obtain ⟨C,hC,hpow⟩ := scaledHolder_height_power hΩ (a-b) gamma (sub_nonneg.mpr hba) hgamma hgamma1
  obtain ⟨D,hD,hf⟩ := hf
  have h := scaledHolder_bilinear (ContinuousLinearMap.lsmul ℝ ℝ) hC hD hpow hf
  refine ⟨2*‖ContinuousLinearMap.lsmul ℝ ℝ (E := E)‖*C*D,by positivity,?_,?_⟩
  · intro p hp
    rw [normalized_weight_change a b f p (hΩ p hp).1]
    exact h.1 p hp
  · intro p hp q hq hpq
    rw [normalized_weight_change a b f p (hΩ p hp).1,normalized_weight_change a b f q (hΩ q hq).1]
    exact h.2 p hp q hq hpq

end KWA3HolderWeight
