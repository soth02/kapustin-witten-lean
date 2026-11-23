import QuadraticPerturbation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section
open Set Filter
open scoped Topology
namespace KWTwoRegionEscape
open KWCoordinateLaplacian KWQuadraticPerturbation

def radius (p : Point) : ℝ := Real.sqrt (normSq p)

def CollarControl (Ω : Set Point) (d : Point → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ σ : ℝ, 0 < σ ∧ ∃ R : ℝ, 0 ≤ R ∧
    ∀ p ∈ Ω, R < radius p → p.2.2 ≤ σ * radius p → |d p| ≤ δ

theorem radius_nonnegative (p : Point) : 0 ≤ radius p := Real.sqrt_nonneg _

theorem norm_le_radius (p : Point) : ‖p‖ ≤ radius p := by
  have hs : 0 ≤ normSq p := by unfold normSq; positivity
  have he : (radius p)^2 = normSq p := Real.sq_sqrt hs
  have hx : |p.1| ≤ radius p := by
    have ha := sq_abs p.1
    have hn := radius_nonnegative p
    dsimp [normSq] at he
    nlinarith [sq_nonneg p.2.1, sq_nonneg p.2.2]
  have hw : |p.2.1| ≤ radius p := by
    have ha := sq_abs p.2.1
    have hn := radius_nonnegative p
    dsimp [normSq] at he
    nlinarith [sq_nonneg p.1, sq_nonneg p.2.2]
  have hy : |p.2.2| ≤ radius p := by
    have ha := sq_abs p.2.2
    have hn := radius_nonnegative p
    dsimp [normSq] at he
    nlinarith [sq_nonneg p.1, sq_nonneg p.2.1]
  simpa only [Prod.norm_def, Real.norm_eq_abs, max_le_iff] using And.intro hx (And.intro hw hy)

theorem power_eventually_dominates (K ε γ : ℝ) (hε : 0 < ε) (hγ : 0 < γ) :
    ∃ Y : ℝ, 0 ≤ Y ∧ ∀ y : ℝ, Y ≤ y → K ≤ ε * y^γ := by
  obtain ⟨Y,hY⟩ := (tendsto_atTop_atTop.mp (tendsto_rpow_atTop hγ)) (K/ε)
  refine ⟨max 0 Y, le_max_left _ _, ?_⟩
  intro y hy
  have hk := hY y (le_trans (le_max_right _ _) hy)
  have hm := (div_le_iff₀ hε).mp hk
  simpa only [mul_comm] using hm

theorem two_region_eventually_nonpositive (Ω : Set Point) (d W : Point → ℝ)
    (K δ ε γ : ℝ) (hδ : 0 < δ) (hε : 0 < ε) (hγ : 0 < γ)
    (hheight : ∀ p ∈ Ω, 0 ≤ p.2.2)
    (hK : ∀ p ∈ Ω, |d p| ≤ K) (hW : ∀ p ∈ Ω, 0 ≤ W p)
    (hcollar : CollarControl Ω d) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ p ∈ Ω, R < ‖p‖ →
      |d p| - W p - δ - ε * p.2.2^γ ≤ 0 := by
  obtain ⟨σ,hσ,R0,hR0,hc⟩ := hcollar δ hδ
  obtain ⟨Y,hY,hdom⟩ := power_eventually_dominates K ε γ hε hγ
  let R := max R0 (max 0 (Y/σ))
  refine ⟨R, le_trans hR0 (le_max_left _ _), ?_⟩
  intro p hp hRp
  have hrr : R < radius p := lt_of_lt_of_le hRp (norm_le_radius p)
  have hlarge : R0 < radius p := lt_of_le_of_lt (le_max_left _ _) hrr
  by_cases hang : p.2.2 ≤ σ * radius p
  · have hd := hc p hp hlarge hang
    have hz := mul_nonneg hε.le (Real.rpow_nonneg (hheight p hp) γ)
    linarith [hW p hp]
  · have hYrad : Y/σ ≤ radius p := le_trans
      (le_trans (le_max_right 0 _) (le_max_right R0 _)) hrr.le
    have hYmul := (div_le_iff₀ hσ).mp hYrad
    have hhigh : Y ≤ p.2.2 := by nlinarith [lt_of_not_ge hang]
    have hz := hdom p.2.2 hhigh
    linarith [hK p hp, hW p hp]

end KWTwoRegionEscape
