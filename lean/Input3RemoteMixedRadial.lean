import Input3RemoteLowRadial
import Input3ComparableColumns
open GmOffDiagSym159 GmHalflineProductSixJet175 GmWeightedExpLaurentSixJet175
open Input3ComparableColumns Input3ComparableJets Input3EulerColumns
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace Input3RemoteFloor

theorem to_bound {a : ℕ} {M A : ℝ} {f : ℝ→ℝ} (h : Jet a M 0 f A) (ha : a=1 ∨ a=2)
    {r : ℝ} (hr : 1≤r) (hMr : 1≤M*r) : JetBound f r A := by
  have hd := domain_high ha hr
  refine ⟨(h.1 6).contDiffAt ((domain_open a).mem_nhds hd),fun m hm => ?_⟩
  simpa using h.2 m hm r hr hMr hd

theorem decaying {p : Bool} {a : ℕ} (ha : a=1 ∨ a=2) :
    ∃ C : ℝ, 0<C ∧ ∀ {x r : ℝ}, 0<x → x≤4 → 1≤r → 1≤x*r →
      JetBound (fun t => Input3CollarBlocks.V p a (t*x)-Input3CollarBlocks.R p a (t*x)*qa a t) r C := by
  obtain ⟨Q,hQ,hquot⟩ := quotient
  let D0 := H*(B 1*common)
  let D1 := H*(H*(RC*Q)*common)
  have DB := B_pos 1 zero_lt_one
  have CT := common_pos
  have HT := H_pos
  have RT := RC_pos
  have D0pos : 0<D0 := by dsimp [D0];positivity
  have D1pos : 0<D1 := by dsimp [D1];positivity
  refine ⟨D0+D1,by positivity,?_⟩
  intro x r hx hx4 hr hxr
  have ev := e_mul (e_P 1 1 zero_lt_one le_rfl (idx a (!p)) 1 (by norm_num))
    (e_exp 1 zero_le_one) DB.le CT.le
  have hv := e_scale (e_gap ev D0pos.le (by norm_num : (0:ℝ)≤0+1)) (vsgn (!p))
  rw [vsgn_abs,one_mul] at hv
  have V : Jet a x 0 (fun t => Input3CollarBlocks.V p a (t*x)) D0 := by
    have he := rescale a hx hv
    simp only [zero_mul] at he
    convert he using 1
    funext t
    have e := v_expand a (!p) 1 (t*x)
    rw [mul_one] at e
    cases p <;> change _=vsgn _*(P _ _ _ _*Real.exp _) <;> rw [mul_comm x t] <;> simpa [mul_assoc] using e
  have R : Jet a x 0 (fun t => Input3CollarBlocks.R p a (t*x)*Real.exp (-(t*x))) RC := by
    have h := rescale a hx (regular a (!p) (show (1:ℝ)/2≤1 by norm_num))
    simp only [zero_mul] at h
    convert h using 1
    funext t;cases p <;> simp [Input3ComparableColumns.rn,Input3CollarBlocks.R,mul_comm]
  have sp := product (product R (hquot a ha x) RT.le hQ.le)
    (from_E (M:=x) a (e_gap (e_exp (8-x) (by linarith)) CT.le (by linarith : 0≤8-x))) (by positivity) CT.le
  simp only [zero_add] at sp
  have S : Jet a x 0 (fun t => Input3CollarBlocks.R p a (t*x)*qa a t) D1 := by
    convert sp using 1
    funext t
    have Hq : qa a t=Real.exp (-(8*t))*qnorm a t := q_identity a ha t
    have eq : Real.exp (-(t*x))*Real.exp (-((8-x)*t))=Real.exp (-(8*t)) := by
      rw [←Real.exp_add];congr 1;ring
    rw [Hq,←eq];ring
  exact to_bound (Input3ComparableJets.sub V S) ha hr hxr

theorem mixed (p q : Bool) (a : ℕ) (ha : a=1 ∨ a=2) :
    ∃ C : ℝ, 0<C ∧ ∀ {x z r : ℝ}, 0<x → x≤4 → 0<z → 1≤r → 1≤x*r → z*r≤1 →
      JetBound (F p q a x z) r (C*(z*r)) := by
  obtain ⟨D,hD,H⟩ := decaying (p:=p) ha
  let f := fun u : ℝ => u^a * Input3RemoteFloor.rn q a u
  have hs : ContDiff ℝ ∞ f := (contDiff_id.pow a).mul (smooth_norm q a ha).1
  obtain ⟨B,hB,HB⟩ := compact_jet f hs
  refine ⟨64*(D*B),by positivity,?_⟩
  intro x z r hx hx4 hz hr hxr hzr
  have hr0 : 0<r := by linarith
  have f0 : f 0=0 := by dsimp only [f];rw [zero_pow (show a≠0 by rcases ha with rfl|rfl <;> decide),zero_mul]
  have h := (HB hz.le hr0 hzr).2
  simp only [f0,sub_zero] at h
  have R : JetBound (fun t => Input3CollarBlocks.R q a (t*z)) r (B*(z*r)) := by
    apply h.congr
    filter_upwards [Ioi_mem_nhds hr0] with t ht
    change 0<t at ht
    dsimp only [f,Input3RemoteFloor.rn]
    rw [Function.update_of_ne (mul_pos hz ht).ne',mul_comm t z]
    field_simp
  exact ((H hx hx4 hr hxr).mul R hr0.le hD.le (by positivity)).mono (by ring_nf;exact le_rfl)

end Input3RemoteFloor
