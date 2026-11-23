import Input2ChargeOnePotentialClifford269
import Mathlib.Analysis.Calculus.ContDiff.WithLp
set_option autoImplicit false
open KWSzaHtail258 Input2PolarTensorCore946
open scoped ContDiff
namespace Input2AngularRegularizedPotential288

theorem reconstructedPotential_row0_contDiff
    (a b g2 h p qtan : Euc3 → ℝ)
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hg2 : ContDiff ℝ ∞ g2)
    (hh : ContDiff ℝ ∞ h) (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ qtan)
    (w : Euc3 → Fin 8 → KWStaticKWAlgebra.Vec)
    (hw : ∀ (i : Fin 8) (k : Fin 3), ContDiff ℝ ∞ (fun x : Euc3 => w x i k))
    (k : Fin 3) :
    ContDiff ℝ ∞ (fun x : Euc3 =>
      KWA3TransverseSymmetry.reconstructedPotential
        ![a x, b x, g2 x] (h x) (p x) (qtan x) (w x) 0 k) := by
  simp only [Input2ChargeOnePotentialClifford269.pot_closed_row0]
  fin_cases k <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_succ, Matrix.cons_val_zero', Matrix.cons_val_succ',
      Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one] <;>
    repeat (first
      | apply ContDiff.add
      | apply ContDiff.sub
      | apply ContDiff.neg
      | apply ContDiff.mul
      | exact ha
      | exact hb
      | exact hg2
      | exact hh
      | exact hp
      | exact hq
      | exact hw _ _)

theorem reconstructedPotential_row1_contDiff
    (a b g2 h p qtan : Euc3 → ℝ)
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hg2 : ContDiff ℝ ∞ g2)
    (hh : ContDiff ℝ ∞ h) (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ qtan)
    (w : Euc3 → Fin 8 → KWStaticKWAlgebra.Vec)
    (hw : ∀ (i : Fin 8) (k : Fin 3), ContDiff ℝ ∞ (fun x : Euc3 => w x i k))
    (k : Fin 3) :
    ContDiff ℝ ∞ (fun x : Euc3 =>
      KWA3TransverseSymmetry.reconstructedPotential
        ![a x, b x, g2 x] (h x) (p x) (qtan x) (w x) 1 k) := by
  simp only [Input2ChargeOnePotentialClifford269.pot_closed_row1]
  fin_cases k <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_succ, Matrix.cons_val_zero', Matrix.cons_val_succ',
      Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one] <;>
    repeat (first
      | apply ContDiff.add
      | apply ContDiff.sub
      | apply ContDiff.neg
      | apply ContDiff.mul
      | exact ha
      | exact hb
      | exact hg2
      | exact hh
      | exact hp
      | exact hq
      | exact hw _ _)

theorem reconstructedPotential_row2_contDiff
    (a b g2 h p qtan : Euc3 → ℝ)
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hg2 : ContDiff ℝ ∞ g2)
    (hh : ContDiff ℝ ∞ h) (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ qtan)
    (w : Euc3 → Fin 8 → KWStaticKWAlgebra.Vec)
    (hw : ∀ (i : Fin 8) (k : Fin 3), ContDiff ℝ ∞ (fun x : Euc3 => w x i k))
    (k : Fin 3) :
    ContDiff ℝ ∞ (fun x : Euc3 =>
      KWA3TransverseSymmetry.reconstructedPotential
        ![a x, b x, g2 x] (h x) (p x) (qtan x) (w x) 2 k) := by
  simp only [Input2ChargeOnePotentialClifford269.pot_closed_row2]
  fin_cases k <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_succ, Matrix.cons_val_zero', Matrix.cons_val_succ',
      Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one] <;>
    repeat (first
      | apply ContDiff.add
      | apply ContDiff.sub
      | apply ContDiff.neg
      | apply ContDiff.mul
      | exact ha
      | exact hb
      | exact hg2
      | exact hh
      | exact hp
      | exact hq
      | exact hw _ _)

theorem reconstructedPotential_row3_contDiff
    (a b g2 h p qtan : Euc3 → ℝ)
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hg2 : ContDiff ℝ ∞ g2)
    (hh : ContDiff ℝ ∞ h) (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ qtan)
    (w : Euc3 → Fin 8 → KWStaticKWAlgebra.Vec)
    (hw : ∀ (i : Fin 8) (k : Fin 3), ContDiff ℝ ∞ (fun x : Euc3 => w x i k))
    (k : Fin 3) :
    ContDiff ℝ ∞ (fun x : Euc3 =>
      KWA3TransverseSymmetry.reconstructedPotential
        ![a x, b x, g2 x] (h x) (p x) (qtan x) (w x) 3 k) := by
  simp only [Input2ChargeOnePotentialClifford269.pot_closed_row3]
  fin_cases k <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_succ, Matrix.cons_val_zero', Matrix.cons_val_succ',
      Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one] <;>
    repeat (first
      | apply ContDiff.add
      | apply ContDiff.sub
      | apply ContDiff.neg
      | apply ContDiff.mul
      | exact ha
      | exact hb
      | exact hg2
      | exact hh
      | exact hp
      | exact hq
      | exact hw _ _)

theorem reconstructedPotential_row4_contDiff
    (a b g2 h p qtan : Euc3 → ℝ)
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hg2 : ContDiff ℝ ∞ g2)
    (hh : ContDiff ℝ ∞ h) (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ qtan)
    (w : Euc3 → Fin 8 → KWStaticKWAlgebra.Vec)
    (hw : ∀ (i : Fin 8) (k : Fin 3), ContDiff ℝ ∞ (fun x : Euc3 => w x i k))
    (k : Fin 3) :
    ContDiff ℝ ∞ (fun x : Euc3 =>
      KWA3TransverseSymmetry.reconstructedPotential
        ![a x, b x, g2 x] (h x) (p x) (qtan x) (w x) 4 k) := by
  simp only [Input2ChargeOnePotentialClifford269.pot_closed_row4]
  fin_cases k <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_succ, Matrix.cons_val_zero', Matrix.cons_val_succ',
      Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one] <;>
    repeat (first
      | apply ContDiff.add
      | apply ContDiff.sub
      | apply ContDiff.neg
      | apply ContDiff.mul
      | exact ha
      | exact hb
      | exact hg2
      | exact hh
      | exact hp
      | exact hq
      | exact hw _ _)

theorem reconstructedPotential_row5_contDiff
    (a b g2 h p qtan : Euc3 → ℝ)
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hg2 : ContDiff ℝ ∞ g2)
    (hh : ContDiff ℝ ∞ h) (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ qtan)
    (w : Euc3 → Fin 8 → KWStaticKWAlgebra.Vec)
    (hw : ∀ (i : Fin 8) (k : Fin 3), ContDiff ℝ ∞ (fun x : Euc3 => w x i k))
    (k : Fin 3) :
    ContDiff ℝ ∞ (fun x : Euc3 =>
      KWA3TransverseSymmetry.reconstructedPotential
        ![a x, b x, g2 x] (h x) (p x) (qtan x) (w x) 5 k) := by
  simp only [Input2ChargeOnePotentialClifford269.pot_closed_row5]
  fin_cases k <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_succ, Matrix.cons_val_zero', Matrix.cons_val_succ',
      Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one] <;>
    repeat (first
      | apply ContDiff.add
      | apply ContDiff.sub
      | apply ContDiff.neg
      | apply ContDiff.mul
      | exact ha
      | exact hb
      | exact hg2
      | exact hh
      | exact hp
      | exact hq
      | exact hw _ _)

theorem reconstructedPotential_row6_contDiff
    (a b g2 h p qtan : Euc3 → ℝ)
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hg2 : ContDiff ℝ ∞ g2)
    (hh : ContDiff ℝ ∞ h) (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ qtan)
    (w : Euc3 → Fin 8 → KWStaticKWAlgebra.Vec)
    (hw : ∀ (i : Fin 8) (k : Fin 3), ContDiff ℝ ∞ (fun x : Euc3 => w x i k))
    (k : Fin 3) :
    ContDiff ℝ ∞ (fun x : Euc3 =>
      KWA3TransverseSymmetry.reconstructedPotential
        ![a x, b x, g2 x] (h x) (p x) (qtan x) (w x) 6 k) := by
  simp only [Input2ChargeOnePotentialClifford269.pot_closed_row6]
  fin_cases k <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_succ, Matrix.cons_val_zero', Matrix.cons_val_succ',
      Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one] <;>
    repeat (first
      | apply ContDiff.add
      | apply ContDiff.sub
      | apply ContDiff.neg
      | apply ContDiff.mul
      | exact ha
      | exact hb
      | exact hg2
      | exact hh
      | exact hp
      | exact hq
      | exact hw _ _)

theorem reconstructedPotential_row7_contDiff
    (a b g2 h p qtan : Euc3 → ℝ)
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hg2 : ContDiff ℝ ∞ g2)
    (hh : ContDiff ℝ ∞ h) (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ qtan)
    (w : Euc3 → Fin 8 → KWStaticKWAlgebra.Vec)
    (hw : ∀ (i : Fin 8) (k : Fin 3), ContDiff ℝ ∞ (fun x : Euc3 => w x i k))
    (k : Fin 3) :
    ContDiff ℝ ∞ (fun x : Euc3 =>
      KWA3TransverseSymmetry.reconstructedPotential
        ![a x, b x, g2 x] (h x) (p x) (qtan x) (w x) 7 k) := by
  simp only [Input2ChargeOnePotentialClifford269.pot_closed_row7]
  fin_cases k <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_succ, Matrix.cons_val_zero', Matrix.cons_val_succ',
      Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one] <;>
    repeat (first
      | apply ContDiff.add
      | apply ContDiff.sub
      | apply ContDiff.neg
      | apply ContDiff.mul
      | exact ha
      | exact hb
      | exact hg2
      | exact hh
      | exact hp
      | exact hq
      | exact hw _ _)

theorem reconstructedPotential_slot_contDiff
    (a b g2 h p qtan : Euc3 → ℝ)
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hg2 : ContDiff ℝ ∞ g2)
    (hh : ContDiff ℝ ∞ h) (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ qtan)
    (w : Euc3 → Fin 8 → KWStaticKWAlgebra.Vec)
    (hw : ∀ (i : Fin 8) (k : Fin 3), ContDiff ℝ ∞ (fun x : Euc3 => w x i k))
    (i : Fin 8) (k : Fin 3) :
    ContDiff ℝ ∞ (fun x : Euc3 =>
      KWA3TransverseSymmetry.reconstructedPotential
        ![a x, b x, g2 x] (h x) (p x) (qtan x) (w x) i k) := by
  fin_cases i
  exacts [
    reconstructedPotential_row0_contDiff a b g2 h p qtan ha hb hg2 hh hp hq w hw k,
    reconstructedPotential_row1_contDiff a b g2 h p qtan ha hb hg2 hh hp hq w hw k,
    reconstructedPotential_row2_contDiff a b g2 h p qtan ha hb hg2 hh hp hq w hw k,
    reconstructedPotential_row3_contDiff a b g2 h p qtan ha hb hg2 hh hp hq w hw k,
    reconstructedPotential_row4_contDiff a b g2 h p qtan ha hb hg2 hh hp hq w hw k,
    reconstructedPotential_row5_contDiff a b g2 h p qtan ha hb hg2 hh hp hq w hw k,
    reconstructedPotential_row6_contDiff a b g2 h p qtan ha hb hg2 hh hp hq w hw k,
    reconstructedPotential_row7_contDiff a b g2 h p qtan ha hb hg2 hh hp hq w hw k]

theorem reSlots_slot_contDiff
    (f : Euc3 → CValue) (hf : ContDiff ℝ ∞ f) (i : Fin 8) (k : Fin 3) :
    ContDiff ℝ ∞ (fun q : Euc3 => KWPairPrincipal314.reSlots (f q) i k) :=
  Complex.reCLM.contDiff.comp ((contDiff_piLp 2).mp hf (i, k))

theorem imSlots_slot_contDiff
    (f : Euc3 → CValue) (hf : ContDiff ℝ ∞ f) (i : Fin 8) (k : Fin 3) :
    ContDiff ℝ ∞ (fun q : Euc3 => KWPairPrincipal314.imSlots (f q) i k) :=
  Complex.imCLM.contDiff.comp ((contDiff_piLp 2).mp hf (i, k))

theorem complexify_contDiff
    (u v : Euc3 → Fin 8 → KWStaticKWAlgebra.Vec)
    (hu : ∀ (i : Fin 8) (k : Fin 3), ContDiff ℝ ∞ (fun q : Euc3 => u q i k))
    (hv : ∀ (i : Fin 8) (k : Fin 3), ContDiff ℝ ∞ (fun q : Euc3 => v q i k)) :
    ContDiff ℝ ∞ (fun q : Euc3 => KWPairPrincipal314.complexify (u q) (v q)) := by
  rw [contDiff_piLp 2]
  intro rk
  change ContDiff ℝ ∞ (fun q : Euc3 =>
    ((u q rk.1 rk.2 : ℝ) : ℂ) + Complex.I * ((v q rk.1 rk.2 : ℝ) : ℂ))
  have huC : ContDiff ℝ ∞ (fun q : Euc3 => ((u q rk.1 rk.2 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hu rk.1 rk.2)
  have hvC : ContDiff ℝ ∞ (fun q : Euc3 => ((v q rk.1 rk.2 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hv rk.1 rk.2)
  exact huC.add (contDiff_const.mul hvC)

theorem regularized_potential_contDiff
    (r : ℝ → ℝ) (hr : ContDiff ℝ ∞ r)
    (f : Euc3 → CValue) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun q : Euc3 =>
      Input2ChargeOnePotentialClifford269.complexPot (fun j => q j)
        (r (q 2) + q 2) (r (q 2)) (q 0) (q 1) (f q)) := by
  have hq0 : ContDiff ℝ ∞ (fun q : Euc3 => q 0) :=
    (contDiff_piLp 2).mp contDiff_id 0
  have hq1 : ContDiff ℝ ∞ (fun q : Euc3 => q 1) :=
    (contDiff_piLp 2).mp contDiff_id 1
  have hq2 : ContDiff ℝ ∞ (fun q : Euc3 => q 2) :=
    (contDiff_piLp 2).mp contDiff_id 2
  have hrq2 : ContDiff ℝ ∞ (fun q : Euc3 => r (q 2)) :=
    hr.comp hq2
  have hg2 : ContDiff ℝ ∞ (fun q : Euc3 => r (q 2) + q 2) :=
    hrq2.add hq2
  unfold Input2ChargeOnePotentialClifford269.complexPot
  exact complexify_contDiff _ _
    (reconstructedPotential_slot_contDiff _ _ _ _ _ _ hq0 hq1 hg2 hrq2 hq0 hq1
      (fun q => KWPairPrincipal314.reSlots (f q)) (reSlots_slot_contDiff f hf))
    (reconstructedPotential_slot_contDiff _ _ _ _ _ _ hq0 hq1 hg2 hrq2 hq0 hq1
      (fun q => KWPairPrincipal314.imSlots (f q)) (imSlots_slot_contDiff f hf))

end Input2AngularRegularizedPotential288
