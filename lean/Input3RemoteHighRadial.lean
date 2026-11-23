import Input3ComparableColumns
import Input3RemoteRadialJets
import Input3EulerColumns
open scoped BigOperators
open GmHalflineProductSixJet175 GmWeightedExpLaurentSixJet175 Input3ComparableJets Input3ComparableColumns
open Input3EulerColumns GmOffDiagSym159
set_option autoImplicit false
noncomputable section
namespace Input3RemoteHigh

private theorem rn_scaled (a : ℕ) (p : Bool) (z x l : ℝ) (hx : 0<x) :
    rn a (!p) (z/x) (x*l)=Input3CollarBlocks.R p a (l*z)*Real.exp (-(l*z)) := by
  have hh : x*l*(z/x)=l*z := by field_simp; ring
  cases p <;> simp [rn,Input3CollarBlocks.R,hh]

private theorem half (a : ℕ) (p q : Bool) {x z : ℝ} (hz : 0<z) (hhi : z≤x) :
    Jet a z (x-z) (fun l => Input3CollarBlocks.V p a (l*x)*Input3CollarBlocks.R q a (l*z)) (D 1) := by
  have hθ : 1≤x/z := (one_le_div hz).2 hhi
  have hh := rescale a hz (product_envelope 1 1 (x/z) zero_lt_one le_rfl hθ hθ a (!q) (!p))
  have he : (x/z-1)*z=x-z := by field_simp
  rw [he] at hh
  convert hh using 1
  funext l
  have harg : z*l*(x/z)=l*x := by field_simp;ring
  rw [harg,mul_one,mul_comm z l]
  cases p <;> cases q <;> exact mul_comm _ _

theorem corrected : ∃ C : ℝ, 0<C ∧ ∀ (p q : Bool) (a : ℕ), (a=1 ∨ a=2) →
    ∀ x z : ℝ, 0<z → x≤4 → z≤x → Jet a z (x-z) (F p q a x z) C := by
  obtain ⟨Q,hQ,hquot⟩ := quotient
  let A := H*(RC*RC)
  let B0 := H*(A*Q)
  let C0 := H*(B0*common)
  have hA : 0<A := by dsimp only [A]; have := H_pos; have := RC_pos; positivity
  have hB : 0<B0 := by dsimp only [B0]; have := H_pos; positivity
  have hC : 0<C0 := by dsimp only [C0]; have := H_pos; have := common_pos; positivity
  have hD := D_pos 1 zero_lt_one
  refine ⟨D 1+C0,by positivity,?_⟩
  intro p q a ha x z hz hx4 hhi
  have hθ : 1/2≤x/z := (le_div_iff₀ hz).2 (by linarith)
  have hu (b : Bool) (w : ℝ) (hw : 1/2≤w/z) : Jet a z 0
      (fun l => Input3CollarBlocks.R b a (l*w)*Real.exp (-(l*w))) RC := by
    have hh := rescale a hz (regular a (!b) hw)
    simp only [zero_mul] at hh
    simpa only [rn_scaled a b w z _ hz] using hh
  have hux := hu p x hθ
  have huz := hu q z (by rw [div_self hz.ne']; norm_num)
  have hp := product hux huz RC_pos.le RC_pos.le
  simp only [zero_add] at hp
  have hq := product hp (hquot a ha z) hA.le hQ.le
  simp only [zero_add] at hq
  have he := product hq (from_E (M:=z) a (e_exp (8-x-z) (by linarith))) hB.le common_pos.le
  simp only [zero_add] at he
  have hc := relax he hC.le (show x-z≤8-x-z by linarith)
  have hv := Input3ComparableJets.sub (half a p q hz hhi) hc
  convert hv using 1
  funext l
  have hqeq : qa a l=Real.exp (-(8*l))*qnorm a l := q_identity a ha l
  have hre : Real.exp (-(l*x))*Real.exp (-(l*z))*Real.exp (-((8-x-z)*l))=Real.exp (-(8*l)) := by
    rw [←Real.exp_add,←Real.exp_add]; congr 1; ring
  rw [F,hqeq,←hre]; ring

/-- Both scaled heights are in the high region. The absolute lower scaled
height determines the common frequency rescaling. No height-ratio restriction
occurs, and the reflection still uses the actual ceiling four. -/
theorem high : ∃ C : ℝ, 0<C ∧ ∀ (p q : Bool) (a : ℕ), (a=1 ∨ a=2) →
    ∀ {x z r : ℝ}, 0<z → x≤4 → z≤x → 1≤r → 1≤z*r →
      Input3RemoteFloor.JetBound (F p q a x z) r C := by
  obtain ⟨C,hC,H⟩ := corrected
  refine ⟨C,hC,?_⟩
  intro p q a ha x z r hz hx4 hzx hr hu
  have h := H p q a ha x z hz hx4 hzx
  have hr' := domain_high ha hr
  refine ⟨(h.1 6).contDiffAt ((domain_open a).mem_nhds hr'),?_⟩
  intro k hk
  have e : Real.exp (-((x-z)*r)/2) ≤ 1 := Real.exp_le_one_iff.2 (by
    have := mul_nonneg (sub_nonneg.mpr hzx) (le_trans zero_le_one hr);linarith)
  exact (h.2 k hk r hr hu hr').trans (mul_le_of_le_one_right hC.le e)

end Input3RemoteHigh
