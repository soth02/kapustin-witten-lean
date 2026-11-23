import GmOffDiagSym159
import GmOffDiagGrowingColumnSixJet172
import GmOffDiagUpperCoefficientSixJet169
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace GmOffDiagUpperCorrectionSixJet172
open GmOffDiagUpperCoefficientSixJet169 GmOffDiagReciprocalSixJet1242
open GmOffDiagGrowingColumnSixJet172 GmOffDiagDenominatorSixJet166 GmOffDiagRadialDenominator160

theorem qa_eq_q (a : ℕ) : GmOffDiagSym159.qa a = GmOffDiagRadialDenominator160.q a := rfl

theorem profile_smooth (c : ℝ) (hc : 0 < c) (a : ℕ) (ha : a=1 ∨ a=2)
    (F : ℝ → ℝ) (hF : F=GmOffDiagSym159.Rp a ∨ F=GmOffDiagSym159.Rm a)
    (y : ℝ) (hy : c ≤ y) (hy' : y ≤ 4-c) (k : ℕ) (x : ℝ) (hx : 0 < x) :
    ContDiffAt ℝ k (fun t => F (t*y)) x := by
  obtain ⟨A,hA,hs,hb⟩ := envelope_sinh c hc
  obtain ⟨B,hB,ht,hb'⟩ := envelope_middle c hc
  obtain ⟨D,hD,hu,hb''⟩ := envelope_last c hc
  rcases ha with rfl|rfl <;> rcases hF with rfl|rfl
  · simpa [GmOffDiagSym159.Rp] using hs y hy hy' k x hx
  · simpa [GmOffDiagSym159.Rm] using ht y hy hy' k x hx
  · simpa [GmOffDiagSym159.Rp] using ht y hy hy' k x hx
  · simpa [GmOffDiagSym159.Rm] using hu y hy hy' k x hx

theorem qa_regular (a : ℕ) (ha : a=1 ∨ a=2) (k : ℕ) :
    ContDiffOn ℝ k (GmOffDiagSym159.qa a) (regularSet a) := by
  rw [qa_eq_q]
  have hu : ContDiffOn ℝ k u (regularSet a) := fun x hx => (u_smooth k x).contDiffWithinAt
  have hh : ContDiffOn ℝ k (fun x => 1+t x) (regularSet a) :=
    fun x hx => (h_smooth k x hx.1).contDiffWithinAt
  rcases ha with rfl|rfl
  · rw [show GmOffDiagRadialDenominator160.q 1 = fun x => u x * (d 1 x)⁻¹ from funext q_one_global]
    exact hu.mul (r_regular 1 k)
  · rw [show GmOffDiagRadialDenominator160.q 2 = fun x => (u x * (1+t x)) * (d 2 x)⁻¹ from funext q_two_global]
    exact (hu.mul hh).mul (r_regular 2 k)

theorem upper_correction_sixjet172 :
    ∀ c : ℝ, 0 < c → c < 2 → ∃ C : ℝ, 0 < C ∧
      ∀ a : ℕ, (a = 1 ∨ a = 2) →
      ∀ F G : ℝ → ℝ,
        (F = GmOffDiagSym159.Rp a ∨ F = GmOffDiagSym159.Rm a) →
        (G = GmOffDiagSym159.Rp a ∨ G = GmOffDiagSym159.Rm a) →
      ∀ y s : ℝ, c ≤ y → y ≤ 4 - c → c ≤ s → s ≤ 4 - c →
        (∀ l : ℝ, 1 ≤ l →
          ContDiffAt ℝ 6
            (fun t : ℝ => F (t * y) * G (t * s) * GmOffDiagSym159.qa a t) l) ∧
        ∀ m : ℕ, m ≤ 6 → ∀ l : ℝ, 1 ≤ l →
          |iteratedDeriv m
            (fun t : ℝ => F (t * y) * G (t * s) * GmOffDiagSym159.qa a t) l| ≤
              C * Real.exp (-((8 - y - s) * l)) := by
  intro c hc hc2
  obtain ⟨A,hA,hAb⟩ := growing_column_sixjet172 c hc hc2
  obtain ⟨B,hB,hBb⟩ := upper_coefficient_sixjet169
  refine ⟨S*S*(A*A*B), by have := S_one; positivity, ?_⟩
  intro a ha F G hF hG y s hy hy' hs hs'
  have hf := hAb a ha F hF y hy hy'
  have hg := hAb a ha G hG s hs hs'
  have hq := hBb a ha
  refine ⟨?_, ?_⟩
  · intro l hl
    exact ((hf.1 l hl).mul (hg.1 l hl)).mul (by simpa only [qa_eq_q] using hq.1 l hl)
  · intro m hm l hl
    let U : Set ℝ := Set.Ioi 0 ∩ regularSet a
    have hU : IsOpen U := isOpen_Ioi.inter (regularSet_open a)
    have hlU : l ∈ U := ⟨(by change 0 < l; linarith), regularSet_member a ha l hl⟩
    have hfU (k : ℕ) : ContDiffOn ℝ k (fun t => F (t*y)) U :=
      fun x hx => (profile_smooth c hc a ha F hF y hy hy' k x hx.1).contDiffWithinAt
    have hgU (k : ℕ) : ContDiffOn ℝ k (fun t => G (t*s)) U :=
      fun x hx => (profile_smooth c hc a ha G hG s hs hs' k x hx.1).contDiffWithinAt
    have hqU (k : ℕ) : ContDiffOn ℝ k (GmOffDiagSym159.qa a) U :=
      fun x hx => (qa_regular a ha k x hx.2).mono (fun z hz => hz.2)
    have hfg (k : ℕ) (hk : k ≤ m) :
        |iteratedDeriv k (fun t => F (t*y)*G (t*s)) l| ≤
          S*((A*Real.exp (l*y))*(A*Real.exp (l*s))) := by
      apply (product_bound hU hfU hgU k l hlU _ _
        (fun j hj => hf.2 j (hj.trans (hk.trans hm)) l hl)
        (fun j hj => hg.2 j (hj.trans (hk.trans hm)) l hl)).trans
      exact mul_le_mul_of_nonneg_right (K_le_S k (hk.trans hm)) (by positivity)
    have hp := product_bound hU (fun k => (hfU k).mul (hgU k)) hqU m l hlU
      (S*((A*Real.exp (l*y))*(A*Real.exp (l*s)))) (B*Real.exp (-8*l)) hfg
      (fun j hj => by simpa only [qa_eq_q] using hq.2 j (hj.trans hm) l hl)
    calc
      _ ≤ K m * ((S*((A*Real.exp (l*y))*(A*Real.exp (l*s))))*(B*Real.exp (-8*l))) := hp
      _ ≤ S * ((S*((A*Real.exp (l*y))*(A*Real.exp (l*s))))*(B*Real.exp (-8*l))) :=
        mul_le_mul_of_nonneg_right (K_le_S m hm) (by have := S_one; positivity)
      _ = (S*S*(A*A*B)) * Real.exp (-((8-y-s)*l)) := by
        rw [show -((8-y-s)*l) = (l*y+l*s)+(-8*l) by ring, Real.exp_add, Real.exp_add]
        ring

end GmOffDiagUpperCorrectionSixJet172
