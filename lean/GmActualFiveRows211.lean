import GmFiveRowTransfer211
import GmActualOrderedBlock207
import GmAffineEntrySumNorm1301
import GmOffDiagSym159
open scoped BigOperators
open GmOffDiagSym159
set_option autoImplicit false
namespace GmActualFiveRows211
theorem actual_five_rows_sixjet211 :
    ∀ c : ℝ, 0 < c → c < 2 → ∃ C : ℝ, 0 < C ∧
      ∀ a : ℕ, (a = 1 ∨ a = 2) →
      ∀ y s : ℝ, c ≤ y → y ≤ 4 - c → c ≤ s → s ≤ 4 - c →
      ∀ β : Bool, (if β then s ≤ y else y ≤ s) →
      ∀ ξ : Fin 3 → ℝ, ∀ j : Fin 3,
        let r : ℝ := Real.sqrt (∑ k : Fin 3, (ξ k)^2);
        1 ≤ r →
        let η : ℝ → Fin 3 → ℝ := fun t k => ξ k + (if k = j then t else 0);
        let ρ : ℝ → ℝ := fun t => Real.sqrt (∑ k : Fin 3, (η t k)^2);
        let H : ℝ → M24 := fun t =>
          (-Complex.I) • ∑ k : Fin 3, ((η t k : ℝ) : ℂ) • Jc k;
        let T : ℝ → M24 := fun t => (((ρ t)⁻¹ : ℝ) : ℂ) • H t;
        let fpp : ℝ → ℝ := fun v => if β then
          Vp a (v*y) * Rm a (v*s) - Rp a (v*y) * Rm a (v*s) * qa a v
          else Rp a (v*y) * Vm a (v*s) - Rp a (v*y) * Rm a (v*s) * qa a v;
        let fpm : ℝ → ℝ := fun v => if β then
          -(Vp a (v*y) * Rp a (v*s)) + Rp a (v*y) * Rp a (v*s) * qa a v
          else -(Rp a (v*y) * Vp a (v*s)) + Rp a (v*y) * Rp a (v*s) * qa a v;
        let fmp : ℝ → ℝ := fun v => if β then
          Vm a (v*y) * Rm a (v*s) - Rm a (v*y) * Rm a (v*s) * qa a v
          else Rm a (v*y) * Vm a (v*s) - Rm a (v*y) * Rm a (v*s) * qa a v;
        let fmm : ℝ → ℝ := fun v => if β then
          -(Vm a (v*y) * Rp a (v*s)) + Rm a (v*y) * Rp a (v*s) * qa a v
          else -(Rm a (v*y) * Vp a (v*s)) + Rm a (v*y) * Rp a (v*s) * qa a v;
        let K : ℝ → M24 := fun t =>
          (fpp (ρ t) : ℂ) • Ec (a : ℤ) +
          (fpm (ρ t) : ℂ) • (Ec (a : ℤ) * T t) +
          (fmp (ρ t) : ℂ) • (T t * Ec (a : ℤ)) +
          (fmm (ρ t) : ℂ) • Ec (-(a : ℤ));
        let Q : Fin 5 → ℝ → M24 := fun i t =>
          if i = 0 then K t
          else if i = 1 then (Complex.I * ((y * η t 0 : ℝ) : ℂ)) • K t
          else if i = 2 then (Complex.I * ((y * η t 1 : ℝ) : ℂ)) • K t
          else if i = 3 then (Complex.I * ((y * η t 2 : ℝ) : ℂ)) • K t
          else (Ac + (y : ℂ) • H t) * K t;
        ∀ i : Fin 5,
          (∀ p q : Fin 24, ContDiffAt ℝ 6 (fun t : ℝ => Q i t p q) 0) ∧
          ∀ m : ℕ, m ≤ 6 →
            GmAffineEntrySumNorm1301.N (GmAffineEntrySumNorm1301.J m (Q i)) ≤
              C * (r * (r⁻¹)^m) * Real.exp (-(|y-s| * r) / 2) := by
  intro c hc hc2
  obtain ⟨Cb, hCb, h⟩ := GmActualOrderedBlock207.actual_ordered_block_sixjet207 c hc hc2
  let S : ℝ := ∑ k : Fin 3, GmAffineEntrySumNorm1301.N (Jc k)
  let D : ℝ := 29 + GmAffineEntrySumNorm1301.N Ac + 28*S
  have hS : 0 ≤ S := Finset.sum_nonneg (fun k _ => GmAffineEntrySumNorm1301.N_nonneg _)
  have hM := GmAffineEntrySumNorm1301.N_nonneg Ac
  have hD : 0 < D := by dsimp only [D]; linarith
  refine ⟨D*Cb, mul_pos hD hCb, ?_⟩
  intro a ha y s hy hy' hs hs' β hβ ξ j
  dsimp only
  intro hr
  let r := GmActualOrderedBlock207.radius ξ
  let E := Real.exp (-(|y-s| * r)/2)
  let K := GmActualOrderedBlock207.blockCurve a y s β ξ j
  have hh := h a ha y s hy hy' hs hs' β hβ ξ j hr
  have hK : ∀ p q : Fin 24, ContDiffAt ℝ 6 (fun t : ℝ => K t p q) 0 := hh.1
  have hjets : ∀ m : ℕ, m ≤ 6 → GmAffineEntrySumNorm1301.N
      (GmAffineEntrySumNorm1301.J m K) ≤ Cb*(r⁻¹)^m*E := hh.2
  have hr' : 1 ≤ r := hr
  have hr0 : 0 ≤ r := by linarith
  have hy0 : 0 ≤ y := by linarith
  have hy4 : y ≤ 4 := by linarith
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have enlarge (d : ℝ) (hd : d ≤ D) (m : ℕ) :
      (d*Cb)*(r*(r⁻¹)^m)*E ≤ (D*Cb)*(r*(r⁻¹)^m)*E := by
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd hCb.le)
        (mul_nonneg hr0 (pow_nonneg (inv_nonneg.mpr hr0) m))) hE
  intro i
  fin_cases i
  · change (∀ p q : Fin 24, ContDiffAt ℝ 6 (fun t : ℝ => K t p q) 0) ∧ _
    refine ⟨hK, ?_⟩
    intro m hm
    exact (base_row_bound r Cb E hr' hCb.le hE K hjets m hm).trans
      (by simpa only [one_mul] using enlarge 1 (by dsimp only [D]; linarith) m)
  · change (∀ p q : Fin 24, ContDiffAt ℝ 6 (fun t : ℝ =>
        ((Complex.I * ((y*(ξ 0 + if (0:Fin 3)=j then t else 0) : ℝ):ℂ)) • K t) p q) 0) ∧ _
    have ht := horizontal_transfer ξ j 0 y Cb E hy0 hy4 hCb.le hE hr' K hK hjets
    refine ⟨ht.1, ?_⟩
    intro m hm
    exact (ht.2 m hm).trans (enlarge 28 (by dsimp only [D]; linarith) m)
  · change (∀ p q : Fin 24, ContDiffAt ℝ 6 (fun t : ℝ =>
        ((Complex.I * ((y*(ξ 1 + if (1:Fin 3)=j then t else 0) : ℝ):ℂ)) • K t) p q) 0) ∧ _
    have ht := horizontal_transfer ξ j 1 y Cb E hy0 hy4 hCb.le hE hr' K hK hjets
    refine ⟨ht.1, ?_⟩
    intro m hm
    exact (ht.2 m hm).trans (enlarge 28 (by dsimp only [D]; linarith) m)
  · change (∀ p q : Fin 24, ContDiffAt ℝ 6 (fun t : ℝ =>
        ((Complex.I * ((y*(ξ 2 + if (2:Fin 3)=j then t else 0) : ℝ):ℂ)) • K t) p q) 0) ∧ _
    have ht := horizontal_transfer ξ j 2 y Cb E hy0 hy4 hCb.le hE hr' K hK hjets
    refine ⟨ht.1, ?_⟩
    intro m hm
    exact (ht.2 m hm).trans (enlarge 28 (by dsimp only [D]; linarith) m)
  · change (∀ p q : Fin 24, ContDiffAt ℝ 6 (fun t : ℝ =>
        ((Ac+(y:ℂ)•hCurve ξ j t)*K t) p q) 0) ∧ _
    have ht := last_row_transfer ξ j y Cb E hy0 hy4 hCb.le hE hr' K hK hjets
    refine ⟨ht.1, ?_⟩
    intro m hm
    exact (ht.2 m hm).trans (enlarge _ (by dsimp only [D,S]; linarith) m)
end GmActualFiveRows211
