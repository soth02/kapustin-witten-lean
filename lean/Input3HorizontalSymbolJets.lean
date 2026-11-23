import Input3HorizontalScale
import GmLatticeSegmentTransport244

open scoped BigOperators
open Set Input3SeparatedKernel Input3ComparableLattice Input3ComparableSymbol Input3HorizontalScale
open GmActualSegment224 GmOffDiagOverlap159
set_option autoImplicit false
noncomputable section
namespace Input3HorizontalJets

theorem transport (b : Lattice → ℂ) (n : Lattice) (j : Fin 3) (f : ℝ → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hs : ∀ k : ℕ, k ≤ 6 → b (n+k • ej j) = f (k:ℝ))
    (hc : ∀ t ∈ Icc (0:ℝ) 6, ContDiffAt ℝ 6 f t)
    (hb : ∀ t ∈ Icc (0:ℝ) 6, ‖iteratedDeriv 6 f t‖ ≤ B) :
    ‖(diff j)^[6] b n‖ ≤ B := by
  rw [GmLatticeSegmentTransport244.iterate_diff_segment244 j b f n 1 (by simpa using hs)]
  have h := GmDifferenceTower223.difference_bound223 (fun r => iteratedDeriv r f) 6 0 1 B
    (by norm_num) hB (fun r hr t ht => tower_deriv f t (hc t (by simpa using ht)) r hr)
    (fun t ht => hb t (by simpa using ht))
  simpa using h

theorem high_six : ∃ C : ℝ, 0<C ∧ ∀ {L : ℝ}, 32 ≤ L → ∀ (i : Fin 5)
    (y s : ℝ), 0<y → y≤4 → 0<s → s≤4 → max y s ≤ 2*min y s →
    2 ≤ max y s*L → ∀ (n : Lattice) (j : Fin 3), (∃ k : Fin 3, L-6 < |(n k:ℝ)|) →
    ∀ t ∈ Icc (0:ℝ) 6, ∀ p q : Fin 24,
    ContDiffAt ℝ 6 (fun u => curve i y s n j u p q) t ∧
    ∀ m : ℕ, m≤6 → ‖iteratedDeriv m (fun u => curve i y s n j u p q) t‖ ≤
      C*factor i (max y s) (scale L n)*(scale L n)⁻¹^m := by
  obtain ⟨B,hB,H⟩ := jets
  refine ⟨8^7*B,by positivity,?_⟩
  intro L hL i y s hy hy4 hs hs4 hcomp hscale n j hl t ht p q
  let r := radius (freq n j t)
  let D := scale L n
  let M := max y s
  have hM : 0<M := hy.trans_le (le_max_left ..)
  have ⟨hr,hDr,hrD⟩ := high_geometry hL n j ht hl
  change L/2 ≤ r at hr; change D ≤ 8*r at hDr; change r ≤ 8*D at hrD
  have hr0 : 0 < r := by linarith
  have hD : 0 < D := by dsimp [D,scale]; linarith [Nat.cast_nonneg (α:=ℝ) (Input3LatticeShells.shell n)]
  have hscaled : 1 ≤ M*r := by change 2 ≤ M*L at hscale; nlinarith only [mul_le_mul_of_nonneg_left hr hM.le,hscale]
  obtain ⟨hC,hA⟩ := H i y s hy hy4 hs hs4 hcomp n j t (by change 1 ≤ r; linarith) hscaled p q
  refine ⟨hC,?_⟩
  intro m hm
  have hf : factor i M r ≤ 8*factor i M D := by
    unfold factor
    split
    · norm_num
    · nlinarith only [mul_le_mul_of_nonneg_left hrD hM.le]
  have hf0 : 0 ≤ factor i M D := by unfold factor; split <;> positivity
  have hi : r⁻¹ ≤ 8*D⁻¹ := by
    rw [← one_div,←div_eq_mul_inv]
    exact (div_le_div_iff₀ hr0 hD).mpr (by linarith)
  have hp := pow_le_pow_left₀ (inv_nonneg.mpr hr0.le) hi m
  rw [mul_pow] at hp
  have hpow := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤8) hm
  have hpp := hp.trans (mul_le_mul_of_nonneg_right hpow (pow_nonneg (inv_nonneg.mpr hD.le) m))
  have he : Real.exp (-(|y-s| *r)/2) ≤ 1 := Real.exp_le_one_iff.mpr (by have := mul_nonneg (abs_nonneg (y-s)) hr0.le; linarith)
  have hfr : 0 ≤ factor i M r := by unfold factor; split <;> positivity
  change _ ≤ 8^7*B*factor i M D*D⁻¹^m
  apply (hA m hm).trans
  calc
    _ ≤ B*factor i M r*r⁻¹^m := mul_le_of_le_one_right (by positivity) he
    _ ≤ B*(8*factor i M D)*(8^6*D⁻¹^m) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hf hB.le) hpp (pow_nonneg (inv_nonneg.mpr hr0.le) m) (by positivity)
    _ = _ := by ring

end Input3HorizontalJets
