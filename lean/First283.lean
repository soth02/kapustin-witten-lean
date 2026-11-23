import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Topology.Order.OrderClosed
/-! Job 283 first test and seam lemmas (pure Mathlib).
`closure_le_pairs`: an inequality between two functions of a pair, continuous on the closed pair set,
that holds for pairs in an open set `U` inside an open pair condition `W`, extends to closure pairs in `W`.
`two_leg`: a seam point `m` with both legs no longer than `d` gives the constant `2C`.
`first1d`: a continuous `2a`-periodic function with cell-local Hoelder bound `C` (pairs in `(-a, a)`,
distance `< δ ≤ 2a`) has the global bound `2C`. -/
noncomputable section
open Set Filter Topology

namespace KWHoelder283

theorem closure_le_pairs {X : Type*} [TopologicalSpace X] {U : Set X} {W : Set (X × X)} (hW : IsOpen W)
    {Φ Ψ : X × X → ℝ} (hΦ : ContinuousOn Φ (closure U ×ˢ closure U))
    (hΨ : ContinuousOn Ψ (closure U ×ˢ closure U))
    (h : ∀ z ∈ (U ×ˢ U) ∩ W, Φ z ≤ Ψ z) :
    ∀ z ∈ (closure U ×ˢ closure U) ∩ W, Φ z ≤ Ψ z := by
  intro z hz
  have hsub : (U ×ˢ U) ∩ W ⊆ closure U ×ˢ closure U :=
    fun w hw => ⟨subset_closure hw.1.1, subset_closure hw.1.2⟩
  have hcl : z ∈ closure ((U ×ˢ U) ∩ W) := by
    have h1 : z ∈ W ∩ closure (U ×ˢ U) := ⟨hz.2, by rw [closure_prod_eq]; exact hz.1⟩
    have h2 := hW.inter_closure h1
    rwa [inter_comm] at h2
  exact ContinuousWithinAt.closure_le hcl ((hΦ z hz.1).mono hsub) ((hΨ z hz.1).mono hsub) h

theorem two_leg {E : Type*} [SeminormedAddCommGroup E] {g : ℝ → E} {x y m : ℝ} {C γ d : ℝ}
    (hγ : 0 ≤ γ) (hC : 0 ≤ C) (hd1 : |x - m| ≤ d) (hd2 : |m - y| ≤ d)
    (h1 : ‖g x - g m‖ ≤ C * |x - m| ^ γ) (h2 : ‖g m - g y‖ ≤ C * |m - y| ^ γ) :
    ‖g x - g y‖ ≤ 2 * C * d ^ γ := by
  have e1 : |x - m| ^ γ ≤ d ^ γ := Real.rpow_le_rpow (abs_nonneg _) hd1 hγ
  have e2 : |m - y| ^ γ ≤ d ^ γ := Real.rpow_le_rpow (abs_nonneg _) hd2 hγ
  have t : ‖g x - g y‖ ≤ ‖g x - g m‖ + ‖g m - g y‖ := by
    have := norm_add_le (g x - g m) (g m - g y); simpa using this
  nlinarith [mul_le_mul_of_nonneg_left e1 hC, mul_le_mul_of_nonneg_left e2 hC]

/-- Cell-local bound on the closed cell `[-a, a]` (closure extension). -/
theorem cell_closed {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} {a C γ δ : ℝ} (hγ : 0 < γ)
    (hf : Continuous f)
    (hloc : ∀ x ∈ Ioo (-a) a, ∀ y ∈ Ioo (-a) a, |x - y| < δ → ‖f x - f y‖ ≤ C * |x - y| ^ γ)
    (ha : -a < a) :
    ∀ x ∈ Icc (-a) a, ∀ y ∈ Icc (-a) a, |x - y| < δ → ‖f x - f y‖ ≤ C * |x - y| ^ γ := by
  intro x hx y hy hxy
  have hW : IsOpen {z : ℝ × ℝ | |z.1 - z.2| < δ} :=
    isOpen_lt (continuous_abs.comp (continuous_fst.sub continuous_snd)) continuous_const
  have hΦ : Continuous fun z : ℝ × ℝ => ‖f z.1 - f z.2‖ :=
    ((hf.comp continuous_fst).sub (hf.comp continuous_snd)).norm
  have hΨ : Continuous fun z : ℝ × ℝ => C * |z.1 - z.2| ^ γ :=
    continuous_const.mul ((continuous_abs.comp (continuous_fst.sub continuous_snd)).rpow_const
      (fun _ => Or.inr hγ.le))
  have key := closure_le_pairs (U := Ioo (-a) a) hW hΦ.continuousOn hΨ.continuousOn
    (fun z hz => hloc z.1 hz.1.1 z.2 hz.1.2 hz.2)
  rw [closure_Ioo ha.ne] at key
  exact key (x, y) ⟨⟨hx, hy⟩, hxy⟩

/-- FIRST TEST (one-dimensional case). -/
theorem first1d {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} {a C γ δ : ℝ} (ha : 0 < a)
    (hγ : 0 < γ) (hC : 0 ≤ C) (hδ : δ ≤ 2 * a) (hf : Continuous f) (hper : Function.Periodic f (2 * a))
    (hloc : ∀ x ∈ Ioo (-a) a, ∀ y ∈ Ioo (-a) a, |x - y| < δ → ‖f x - f y‖ ≤ C * |x - y| ^ γ) :
    ∀ x y : ℝ, |x - y| < δ → ‖f x - f y‖ ≤ 2 * C * |x - y| ^ γ := by
  have hp : (0:ℝ) < 2 * a := by linarith
  have hcell := cell_closed hγ hf hloc (by linarith)
  -- reduce `x` to `[-a, a)`
  suffices H : ∀ x y : ℝ, x ∈ Ico (-a) a → |x - y| < δ → ‖f x - f y‖ ≤ 2 * C * |x - y| ^ γ by
    intro x y hxy
    set n := toIcoDiv hp (-a) x
    have hx' : x - n • (2 * a) ∈ Ico (-a) (-a + 2 * a) := by
      rw [← toIcoMod]; exact toIcoMod_mem_Ico hp (-a) x
    have e1 : f (x - n • (2 * a)) = f x := hper.sub_zsmul_eq n
    have e2 : f (y - n • (2 * a)) = f y := hper.sub_zsmul_eq n
    have e3 : (x - n • (2 * a)) - (y - n • (2 * a)) = x - y := by ring
    have := H (x - n • (2 * a)) (y - n • (2 * a)) ⟨hx'.1, by linarith [hx'.2]⟩ (by rw [e3]; exact hxy)
    rwa [e1, e2, e3] at this
  intro x y hx hxy
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hxy1, hxy2⟩ := abs_lt.mp hxy
  have hd1 := le_abs_self (x - y)
  have hd2 := neg_abs_le (x - y)
  have hd0 := abs_nonneg (x - y)
  have hC2 : C * |x - y| ^ γ ≤ 2 * C * |x - y| ^ γ := by
    have := Real.rpow_nonneg (abs_nonneg (x - y)) γ; nlinarith
  rcases lt_or_le a y with hya | hya
  · -- seam at `a`: legs `x → a` in the cell, `a → y` shifted by `2a`
    have l1 := hcell x ⟨hx1, hx2.le⟩ a ⟨by linarith, le_rfl⟩ (by rw [abs_lt]; constructor <;> linarith)
    have l2 := hcell (-a) ⟨le_rfl, by linarith⟩ (y - 2 * a) ⟨by linarith, by linarith⟩
      (by rw [abs_lt]; constructor <;> linarith)
    have s1 : f (-a) = f a := by rw [← hper (-a)]; ring_nf
    have s2 : f (y - 2 * a) = f y := hper.sub_eq y
    have s3 : -a - (y - 2 * a) = a - y := by ring
    rw [s1, s2, s3] at l2
    exact two_leg hγ.le hC (by rw [abs_le]; constructor <;> linarith)
      (by rw [abs_le]; constructor <;> linarith) l1 l2
  · rcases lt_or_le y (-a) with hyb | hyb
    · have l1 := hcell x ⟨hx1, hx2.le⟩ (-a) ⟨le_rfl, by linarith⟩
        (by rw [abs_lt]; constructor <;> linarith)
      have l2 := hcell a ⟨by linarith, le_rfl⟩ (y + 2 * a) ⟨by linarith, by linarith⟩
        (by rw [abs_lt]; constructor <;> linarith)
      have s1 : f a = f (-a) := by rw [← hper (-a)]; ring_nf
      have s2 : f (y + 2 * a) = f y := hper y
      have s3 : a - (y + 2 * a) = -a - y := by ring
      rw [s1, s2, s3] at l2
      exact two_leg hγ.le hC (by rw [abs_le]; constructor <;> linarith)
        (by rw [abs_le]; constructor <;> linarith) l1 l2
    · exact (hcell x ⟨hx1, hx2.le⟩ y ⟨hyb, hya⟩ hxy).trans hC2

open scoped Classical in
/-- Continuity-drop mutant datum for `first1d`: the indicator of the seam class
`{x | ∃ n : ℤ, x = 1 + 2 n}` (period `2`, `a = 1`). It vanishes on the open cell `(-1, 1)`, so the
cell-local bound holds with `C = 0`, but it is `1` at the seam point `1`. -/
noncomputable def seamInd (x : ℝ) : ℝ := if ∃ n : ℤ, x = 1 + 2 * n then 1 else 0

theorem seamInd_periodic : Function.Periodic seamInd (2 * 1) := by
  intro x
  unfold seamInd
  congr 1
  apply propext
  constructor
  · rintro ⟨n, hn⟩; exact ⟨n - 1, by push_cast; linarith⟩
  · rintro ⟨n, hn⟩; exact ⟨n + 1, by push_cast; linarith⟩

theorem seamInd_cell : ∀ x ∈ Ioo (-1:ℝ) 1, seamInd x = 0 := by
  intro x hx
  unfold seamInd
  rw [if_neg]
  rintro ⟨n, hn⟩
  have h1 : (-1 : ℝ) < 1 + 2 * n := hn ▸ hx.1
  have h2 : (1 : ℝ) + 2 * n < 1 := hn ▸ hx.2
  have a1 : (-1 : ℤ) < n := by
    have : (-1 : ℝ) < n := by linarith
    exact_mod_cast this
  have a2 : n < 0 := by
    have : (n : ℝ) < 0 := by linarith
    exact_mod_cast this
  omega

theorem mut_first1d_drop_cont :
    ¬ (∀ x y : ℝ, |x - y| < 1 → ‖seamInd x - seamInd y‖ ≤ 2 * 0 * |x - y| ^ (1/3 : ℝ)) := by
  intro h
  have h1 : seamInd 1 = 1 := by unfold seamInd; rw [if_pos ⟨0, by simp⟩]
  have h0 : seamInd (1/2) = 0 := seamInd_cell _ ⟨by norm_num, by norm_num⟩
  have := h 1 (1/2) (by norm_num [abs_of_pos])
  rw [h1, h0] at this
  norm_num at this

/-- The dropped-continuity datum satisfies every other hypothesis of `first1d` with `C = 0`. -/
theorem mut_first1d_other_hyps :
    Function.Periodic seamInd (2 * 1) ∧
    ∀ x ∈ Ioo (-1:ℝ) 1, ∀ y ∈ Ioo (-1:ℝ) 1, |x - y| < 1 → ‖seamInd x - seamInd y‖ ≤ 0 * |x - y| ^ (1/3 : ℝ) :=
  ⟨seamInd_periodic, fun x hx y hy _ => by rw [seamInd_cell x hx, seamInd_cell y hy]; simp⟩

end KWHoelder283
