import Input3ComparableColumns
import Input3EulerColumns
open scoped BigOperators
open GmHalflineProductSixJet175 GmWeightedExpLaurentSixJet175 Input3ComparableJets Input3ComparableColumns
open Input3EulerColumns GmOffDiagSym159
set_option autoImplicit false
noncomputable section
namespace Input3ComparableHigh

private theorem rn_scaled (a : ℕ) (p : Bool) (z x l : ℝ) (hx : 0<x) :
    rn a (!p) (z/x) (x*l)=Input3CollarBlocks.R p a (l*z)*Real.exp (-(l*z)) := by
  have hh : x*l*(z/x)=l*z := by field_simp; ring
  cases p <;> simp [rn,Input3CollarBlocks.R,hh]

private theorem half (a : ℕ) (p q : Bool) {x z : ℝ} (hx : 0<x) (hlo : x≤2*z) (hhi : z≤x) :
    Jet a x (x-z) (fun l => Input3CollarBlocks.V p a (l*x)*Input3CollarBlocks.R q a (l*z)) (D (1/2)) := by
  have hθ : 1/2≤z/x := (le_div_iff₀ hx).2 (by linarith)
  have hθ1 : z/x≤1 := (div_le_iff₀ hx).2 (by linarith)
  have hh := rescale a hx (product_envelope (1/2) (z/x) 1 (by norm_num) hθ (by norm_num) hθ1 a (!q) (!p))
  have he : (1-z/x)*x=x-z := by field_simp
  rw [he] at hh
  convert hh using 1
  funext l
  have harg : x*l*(z/x)=l*z := by field_simp; ring
  rw [harg,mul_one,mul_comm x l]
  cases p <;> cases q <;> exact mul_comm _ _

theorem corrected : ∃ C : ℝ, 0<C ∧ ∀ (p q : Bool) (a : ℕ), (a=1 ∨ a=2) →
    ∀ x z : ℝ, 0<x → x≤4 → x≤2*z → z≤x → Jet a x (x-z) (F p q a x z) C := by
  obtain ⟨Q,hQ,hquot⟩ := quotient
  let A := H*(RC*RC)
  let B0 := H*(A*Q)
  let C0 := H*(B0*common)
  have hA : 0<A := by dsimp only [A]; have := H_pos; have := RC_pos; positivity
  have hB : 0<B0 := by dsimp only [B0]; have := H_pos; positivity
  have hC : 0<C0 := by dsimp only [C0]; have := H_pos; have := common_pos; positivity
  have hD := D_pos (1/2) (by norm_num)
  refine ⟨D (1/2)+C0,by positivity,?_⟩
  intro p q a ha x z hx hx4 hlo hhi
  have hθ : 1/2≤z/x := (le_div_iff₀ hx).2 (by linarith)
  have hu (b : Bool) (w : ℝ) (hw : 1/2≤w/x) : Jet a x 0
      (fun l => Input3CollarBlocks.R b a (l*w)*Real.exp (-(l*w))) RC := by
    have hh := rescale a hx (regular a (!b) hw)
    simp only [zero_mul] at hh
    simpa only [rn_scaled a b w x _ hx] using hh
  have hux := hu p x (by rw [div_self hx.ne']; norm_num)
  have huz := hu q z hθ
  have hp := product hux huz RC_pos.le RC_pos.le
  simp only [zero_add] at hp
  have hq := product hp (hquot a ha x) hA.le hQ.le
  simp only [zero_add] at hq
  have he := product hq (from_E (M:=x) a (e_exp (8-x-z) (by linarith))) hB.le common_pos.le
  simp only [zero_add] at he
  have hc := relax he hC.le (show x-z≤8-x-z by linarith)
  have hv := Input3ComparableJets.sub (half a p q hx hlo hhi) hc
  convert hv using 1
  funext l
  have hqeq : qa a l=Real.exp (-(8*l))*qnorm a l := q_identity a ha l
  have hre : Real.exp (-(l*x))*Real.exp (-(l*z))*Real.exp (-((8-x-z)*l))=Real.exp (-(8*l)) := by
    rw [←Real.exp_add,←Real.exp_add]; congr 1; ring
  rw [F,hqeq,←hre]; ring

theorem high : ∃ C : ℝ, 0<C ∧ ∀ (p q : Bool) (a : ℕ), (a=1 ∨ a=2) →
    ∀ x z : ℝ, 0<x → x≤4 → x≤2*z → z≤x → ∀ l : ℝ, 1≤l → 1≤x*l →
      ContDiffAt ℝ 6 (F p q a x z) l ∧ ∀ k : ℕ, k≤6 →
        |iteratedDeriv k (F p q a x z) l| ≤ C*(l⁻¹)^k*Real.exp (-((x-z)*l)/2) := by
  obtain ⟨C,hC,h⟩ := corrected
  refine ⟨C,hC,?_⟩
  intro p q a ha x z hx hx4 hlo hhi l hl hU
  have hf := h p q a ha x z hx hx4 hlo hhi
  have hs := domain_high ha hl
  refine ⟨(hf.1 6).contDiffAt ((domain_open a).mem_nhds hs),?_⟩
  intro k hk
  have hl0 : 0<l := by linarith
  have hb := mul_le_mul_of_nonneg_left (hf.2 k hk l hl hU hs) (pow_nonneg (inv_pos.mpr hl0).le k)
  have he : (l⁻¹)^k*l^k=1 := by rw [←mul_pow,inv_mul_cancel₀ hl0.ne',one_pow]
  calc
    _ = (l⁻¹)^k*(l^k*|iteratedDeriv k (F p q a x z) l|) := by rw [←mul_assoc,he,one_mul]
    _ ≤ _ := hb
    _ = _ := by ring

end Input3ComparableHigh
