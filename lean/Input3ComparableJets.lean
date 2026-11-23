import GmHalflineProductSixJet175
import GmOffDiagUpperCoefficientSixJet169
open scoped BigOperators
open GmHalflineProductSixJet175 GmOffDiagReciprocalSixJet1242
set_option autoImplicit false
noncomputable section
namespace Input3ComparableJets

def domain (a : ℕ) := Set.Ioi (0:ℝ) ∩ regularSet a
theorem domain_open (a : ℕ) : IsOpen (domain a) := isOpen_Ioi.inter (regularSet_open a)
theorem domain_high {a : ℕ} (ha : a=1 ∨ a=2) {l : ℝ} (hl : 1≤l) : l∈domain a :=
  ⟨lt_of_lt_of_le zero_lt_one hl,regularSet_member a ha l hl⟩

def Jet (a : ℕ) (M h : ℝ) (f : ℝ → ℝ) (A : ℝ) : Prop :=
  (∀ k : ℕ, ContDiffOn ℝ k f (domain a)) ∧
  ∀ k : ℕ, k≤6 → ∀ l : ℝ, 1≤l → 1≤M*l → l∈domain a →
    l^k*|iteratedDeriv k f l|≤A*Real.exp (-(h*l)/2)

theorem from_E {M h A : ℝ} {f : ℝ → ℝ} (a : ℕ) (hf : E h f A) : Jet a M h f A :=
  ⟨fun k x hx => (hf.1 k x hx.1).contDiffWithinAt,fun k hk x hx _ _ => hf.2 k hk x hx⟩

theorem rescale (a : ℕ) {M h A : ℝ} {f : ℝ → ℝ} (hM : 0<M) (hf : E h f A) :
    Jet a M (h*M) (fun t => f (M*t)) A := by
  have hd (k : ℕ) (l : ℝ) (hl : 0<l) : ContDiffAt ℝ k (fun t => f (M*t)) l :=
    (hf.1 k _ (mul_pos hM hl)).comp l (contDiffAt_const.mul contDiffAt_id)
  refine ⟨fun k x hx => (hd k x hx.1).contDiffWithinAt,?_⟩
  intro k hk l hl hU hdom
  have hlp : 0<l := hdom.1
  let I := Set.Ioi (0:ℝ)
  have hI : UniqueDiffOn ℝ I := isOpen_Ioi.uniqueDiffOn
  have hfI : ContDiffOn ℝ k f I := fun x hx => (hf.1 k x hx).contDiffWithinAt
  have h := iteratedDerivWithin_comp_const_smul (show l∈I from hlp) hI hfI M
    (fun x hx => mul_pos hM hx)
  have eq {g : ℝ → ℝ} {x : ℝ} (hx : x∈I) (hg : ContDiffAt ℝ k g x) :
      iteratedDerivWithin k g I x=iteratedDeriv k g x := by
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin,iteratedDeriv_eq_iteratedFDeriv,iteratedFDerivWithin_eq_iteratedFDeriv hI hg hx]
  rw [eq hlp (hd k l hlp),eq (mul_pos hM hlp) (hf.1 k _ (mul_pos hM hlp))] at h
  rw [h,smul_eq_mul,abs_mul,abs_of_nonneg (pow_nonneg hM.le k)]
  have hh := hf.2 k hk (M*l) hU
  rw [mul_pow] at hh
  simpa only [mul_assoc,mul_left_comm,mul_comm] using hh

theorem product {a : ℕ} {M h b A B : ℝ} {f g : ℝ → ℝ}
    (hf : Jet a M h f A) (hg : Jet a M b g B) (hA : 0≤A) (hB : 0≤B) :
    Jet a M (h+b) (fun t => f t*g t) (H*(A*B)) := by
  refine ⟨fun k => (hf.1 k).mul (hg.1 k),?_⟩
  intro m hm x hx hU hs
  have hx0 : 0<x := hs.1
  have hu : UniqueDiffOn ℝ (domain a) := (domain_open a).uniqueDiffOn
  have mf (k : ℕ) := (hf.1 k).contDiffAt ((domain_open a).mem_nhds hs)
  have mg (k : ℕ) := (hg.1 k).contDiffAt ((domain_open a).mem_nhds hs)
  have hb := norm_iteratedFDerivWithin_mul_le (hf.1 m) (hg.1 m) hu hs (n:=m) le_rfl
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hu ((mf m).mul (mg m)) hs,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs] at hb
  have eF (i : ℕ) : ‖iteratedFDerivWithin ℝ i f (domain a) x‖=|iteratedDeriv i f x| := by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hu (mf i) hs,norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs]
  have eG (i : ℕ) : ‖iteratedFDerivWithin ℝ i g (domain a) x‖=|iteratedDeriv i g x| := by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hu (mg i) hs,norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs]
  simp only [eF,eG] at hb
  apply (mul_le_mul_of_nonneg_left hb (pow_nonneg hx0.le _)).trans
  have he : Real.exp (-(h*x)/2)*Real.exp (-(b*x)/2)=Real.exp (-((h+b)*x)/2) := by
    rw [←Real.exp_add]; congr 1; ring
  calc
    _ ≤ GmOffDiagReciprocalSixJet1242.K m*(A*B*Real.exp (-((h+b)*x)/2)) := by
      rw [Finset.mul_sum,GmOffDiagReciprocalSixJet1242.K,Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i≤m := by have := Finset.mem_range.mp hi; omega
      have hp : m=i+(m-i) := by omega
      calc
        _ = (m.choose i:ℝ)*((x^i*|iteratedDeriv i f x|)*(x^(m-i)*|iteratedDeriv (m-i) g x|)) := by
            rw [show x^m=x^i*x^(m-i) by rw [←pow_add,←hp]]; ring
        _ ≤ (m.choose i:ℝ)*((A*Real.exp (-(h*x)/2))*(B*Real.exp (-(b*x)/2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hf.2 i (by omega) x hx hU hs)
            (hg.2 (m-i) (by omega) x hx hU hs) (by positivity) (by positivity)) (by positivity)
        _ = _ := by rw [show A*Real.exp (-(h*x)/2)*(B*Real.exp (-(b*x)/2))=A*B*(Real.exp (-(h*x)/2)*Real.exp (-(b*x)/2)) by ring,he]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right (GmOffDiagDecayingColumnSixJet172.K_le_H m hm) (show 0≤A*B*Real.exp (-((h+b)*x)/2) by positivity)
      exact h.trans_eq (by unfold H; ring)

theorem relax {a : ℕ} {M h b A : ℝ} {f : ℝ → ℝ}
    (hf : Jet a M h f A) (hA : 0≤A) (hb : b≤h) : Jet a M b f A := by
  refine ⟨hf.1,fun k hk l hl hU hs => (hf.2 k hk l hl hU hs).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hA)⟩
  nlinarith only [mul_le_mul_of_nonneg_right hb (lt_of_lt_of_le zero_lt_one hl).le]

theorem sub {a : ℕ} {M h A B : ℝ} {f g : ℝ → ℝ}
    (hf : Jet a M h f A) (hg : Jet a M h g B) : Jet a M h (fun t => f t-g t) (A+B) := by
  refine ⟨fun k => (hf.1 k).sub (hg.1 k),?_⟩
  intro k hk l hl hU hs
  change l^k*|iteratedDeriv k (f-g) l|≤_
  rw [iteratedDeriv_sub ((hf.1 k).contDiffAt ((domain_open a).mem_nhds hs)) ((hg.1 k).contDiffAt ((domain_open a).mem_nhds hs))]
  apply (mul_le_mul_of_nonneg_left (abs_sub _ _) (pow_nonneg (lt_of_lt_of_le zero_lt_one hl).le _)).trans
  nlinarith only [hf.2 k hk l hl hU hs,hg.2 k hk l hl hU hs]

end Input3ComparableJets
