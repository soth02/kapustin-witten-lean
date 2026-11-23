import Input3ComparableJets
open GmHalflineProductSixJet175 GmWeightedExpLaurentSixJet175
open GmOffDiagRadialDenominator160 GmOffDiagDenominatorSixJet166 GmOffDiagReciprocalSixJet1242
open Input3ComparableJets
set_option autoImplicit false
noncomputable section
namespace Input3ComparableColumns

noncomputable def rn (a : ℕ) (b : Bool) (y l : ℝ) : ℝ :=
  (if b then GmOffDiagSym159.Rm a (l*y) else GmOffDiagSym159.Rp a (l*y))*Real.exp (-(l*y))

noncomputable def RC := (1/2:ℝ)*(B (1/2)+H*(B (1/2)*common))

theorem RC_pos : 0<RC := by
  have := B_pos (1/2) (by norm_num); have := H_pos; have := common_pos
  unfold RC; positivity

theorem regular (a : ℕ) (b : Bool) {y : ℝ} (hy : 1/2≤y) : E 0 (rn a b y) RC := by
  let j := idx a b
  have hB := B_pos (1/2) (by norm_num)
  have ep := e_P (1/2) y (by norm_num) hy j (-1) (by norm_num)
  have em := e_scale (e_P (1/2) y (by norm_num) hy j 1 (by norm_num)) (sign j)
  rw [sign_abs,one_mul] at em
  have ex := e_gap (e_exp (2*y) (by linarith)) common_pos.le (show 0≤2*y by linarith)
  have prod := e_mul em ex hB.le common_pos.le
  simp only [zero_add] at prod
  have e := e_scale (e_add ep prod) (1/2)
  rw [abs_of_pos (by norm_num : (0:ℝ)<1/2)] at e
  convert e using 1
  funext l
  rw [rn,r_expand]
  have h1 : Real.exp (l*y)*Real.exp (-(l*y))=1 := by rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
  have h2 : Real.exp (-(2*y*l)) = Real.exp (-(l*y))*Real.exp (-(l*y)) := by
    rw [←Real.exp_add]; congr 1; ring
  rw [h2]
  dsimp only [j]
  linear_combination P (idx a b) (-1) y l / 2 * h1

noncomputable def qnum (a : ℕ) (l : ℝ) := if a=1 then (1:ℝ) else 1+t l
noncomputable def qnorm (a : ℕ) (l : ℝ) := qnum a l*(d a l)⁻¹

theorem q_identity (a : ℕ) (ha : a=1 ∨ a=2) (l : ℝ) :
    GmOffDiagRadialDenominator160.q a l=Real.exp (-(8*l))*qnorm a l := by
  rcases ha with rfl|rfl
  · rw [GmOffDiagUpperCoefficientSixJet169.q_one_global]
    simp [qnorm,qnum,u]
  · rw [GmOffDiagUpperCoefficientSixJet169.q_two_global]
    simp [qnorm,qnum,u,mul_assoc]

theorem numerator (a : ℕ) : E 0 (qnum a) (1+common) := by
  by_cases ha : a=1
  · rw [show qnum a=(fun _ : ℝ => 1) by funext l; simp [qnum,ha]]
    exact e_mono e_one (show (1:ℝ)≤1+common by linarith [common_pos])
  · have hs := e_add e_one (e_scale e_inv (1/4))
    have hb : 1 + |(1/4:ℝ)| *common≤1+common := by rw [abs_of_pos (by norm_num)]; linarith [common_pos]
    convert e_mono hs hb using 1
    funext l
    simp [qnum,ha,t,div_eq_mul_inv,mul_comm]

theorem quotient : ∃ Q : ℝ, 0<Q ∧ ∀ a : ℕ, (a=1 ∨ a=2) → ∀ M : ℝ, Jet a M 0 (qnorm a) Q := by
  obtain ⟨B0,hB,hb⟩ := reciprocal_sixjet1242
  refine ⟨H*((1+common)*B0),by have := H_pos; have := common_pos; positivity,?_⟩
  intro a ha M
  have hr : Jet a M 0 (fun l => (d a l)⁻¹) B0 := by
    refine ⟨fun k l hl => ((d_smooth k a l hl.2.1).inv hl.2.2).contDiffWithinAt,?_⟩
    intro k hk l hl _ _
    have h := (le_div_iff₀ (pow_pos (lt_of_lt_of_le zero_lt_one hl) k)).mp ((hb a ha).2 k hk l hl)
    simpa [mul_comm] using h
  simpa only [zero_add,qnorm] using product (from_E (M:=M) a (numerator a)) hr (by linarith [common_pos]) hB.le

end Input3ComparableColumns
