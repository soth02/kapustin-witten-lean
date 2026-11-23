import GmOffDiagDecayingColumnSixJet172
import GmWeightedExpLaurentSixJet175
set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped BigOperators
namespace GmHalflineProductSixJet175
open GmWeightedExpLaurentSixJet175

/-- Weighted jets; an auxiliary estimate, not an assumed premise. -/
def E (h : ℝ) (f : ℝ → ℝ) (A : ℝ) : Prop :=
  (∀ n : ℕ, ∀ x : ℝ, 0 < x → ContDiffAt ℝ n f x) ∧
  ∀ m : ℕ, m ≤ 6 → ∀ x : ℝ, 1 ≤ x →
    x^m * |iteratedDeriv m f x| ≤ A * Real.exp (-(h*x)/2)

theorem e_add {h A B : ℝ} {f g : ℝ → ℝ} (hf : E h f A) (hg : E h g B) :
    E h (fun x => f x+g x) (A+B) := by
  refine ⟨fun n x hx => (hf.1 n x hx).add (hg.1 n x hx), ?_⟩
  intro m hm x hx
  rw [show (fun x => f x+g x) = f+g from rfl,
    iteratedDeriv_add (hf.1 m x (by linarith)) (hg.1 m x (by linarith))]
  calc
    _ ≤ x^m * (|iteratedDeriv m f x|+|iteratedDeriv m g x|) :=
      mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
    _ ≤ (A+B)*Real.exp (-(h*x)/2) := by
      have := hf.2 m hm x hx; have := hg.2 m hm x hx
      nlinarith [Real.exp_pos (-(h*x)/2)]

theorem e_scale {h A : ℝ} {f : ℝ → ℝ} (hf : E h f A) (b : ℝ) :
    E h (fun x => b*f x) (|b| *A) := by
  refine ⟨fun n x hx => contDiffAt_const.mul (hf.1 n x hx), ?_⟩
  intro m hm x hx
  rw [iteratedDeriv_const_mul (hf.1 m x (by linarith)), abs_mul]
  calc
    _ = |b| *(x^m*|iteratedDeriv m f x|) := by ring
    _ ≤ |b| *(A*Real.exp (-(h*x)/2)) :=
      mul_le_mul_of_nonneg_left (hf.2 m hm x hx) (abs_nonneg _)
    _ = _ := by ring

theorem e_mono {h A B : ℝ} {f : ℝ → ℝ} (hf : E h f A) (hAB : A ≤ B) : E h f B :=
  ⟨hf.1, fun m hm x hx => (hf.2 m hm x hx).trans
    (mul_le_mul_of_nonneg_right hAB (Real.exp_pos _).le)⟩

theorem e_one : E 0 (fun _ : ℝ => 1) 1 := by
  refine ⟨fun _ _ _ => contDiffAt_const, ?_⟩
  intro m hm x hx
  by_cases hz : m=0
  · subst m; simp
  · have he := congrFun (iteratedDeriv_exp_const_mul m (0:ℝ)) x
    have he' : iteratedDeriv m (fun _ : ℝ => (1:ℝ)) x = 0 := by simpa [hz] using he
    rw [he']; simp

theorem e_exp (h : ℝ) (hh : 0 ≤ h) :
    E h (fun x => Real.exp (-(h*x))) common := by
  refine ⟨fun n x _ => exp_smooth h n x, ?_⟩
  intro m hm x hx
  simpa using (weighted_bound 0 m h x hh (by linarith)).trans
    (mul_le_mul_of_nonneg_right (bound_le_common 0 m (by omega) hm) (Real.exp_pos _).le)

theorem e_inv : E 0 (fun x : ℝ => x⁻¹) common := by
  refine ⟨fun n x hx => by simpa using inv_smooth 1 n x (ne_of_gt hx), ?_⟩
  intro m hm x hx
  have hb := (weighted_bound 1 m 0 x (by norm_num) (by linarith)).trans
    (mul_le_mul_of_nonneg_right (bound_le_common 1 m (by omega) hm) (Real.exp_pos _).le)
  simp only [zero_mul, neg_zero, zero_div, Real.exp_zero, one_mul, mul_one, pow_one] at hb ⊢
  have hp : x^m ≤ x^(1+m) := by
    rw [pow_add, pow_one]; nlinarith [pow_nonneg (show 0≤x by linarith) m]
  exact (mul_le_mul_of_nonneg_right hp (abs_nonneg _)).trans hb

noncomputable def H : ℝ := GmOffDiagDecayingColumnSixJet172.H
theorem H_pos : 0 < H := GmOffDiagDecayingColumnSixJet172.H_pos

theorem e_mul {h k A B : ℝ} {f g : ℝ → ℝ}
    (hf : E h f A) (hg : E k g B) (hA : 0≤A) (hB : 0≤B) :
    E (h+k) (fun x => f x*g x) (H*(A*B)) := by
  refine ⟨fun n x hx => (hf.1 n x hx).mul (hg.1 n x hx), ?_⟩
  intro m hm x hx
  have hx0 : 0<x := by linarith
  have hs : UniqueDiffOn ℝ (Set.Ioi (0:ℝ)) := isOpen_Ioi.uniqueDiffOn
  have hfon : ContDiffOn ℝ m f (Set.Ioi (0:ℝ)) :=
    fun z hz => (hf.1 m z hz).contDiffWithinAt
  have hgon : ContDiffOn ℝ m g (Set.Ioi (0:ℝ)) :=
    fun z hz => (hg.1 m z hz).contDiffWithinAt
  have hb := norm_iteratedFDerivWithin_mul_le hfon hgon hs hx0 (n := m) le_rfl
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hs
    ((hf.1 m x hx0).mul (hg.1 m x hx0)) hx0,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at hb
  have heF (i : ℕ) : ‖iteratedFDerivWithin ℝ i f (Set.Ioi (0:ℝ)) x‖ =
      |iteratedDeriv i f x| := by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hs (hf.1 i x hx0) hx0,
      norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  have heG (i : ℕ) : ‖iteratedFDerivWithin ℝ i g (Set.Ioi (0:ℝ)) x‖ =
      |iteratedDeriv i g x| := by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hs (hg.1 i x hx0) hx0,
      norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  simp only [heF, heG] at hb
  apply (mul_le_mul_of_nonneg_left hb (pow_nonneg hx0.le _)).trans
  have he : Real.exp (-(h*x)/2)*Real.exp (-(k*x)/2) = Real.exp (-((h+k)*x)/2) := by
    rw [← Real.exp_add]; congr 1; ring
  calc
    _ ≤ GmOffDiagReciprocalSixJet1242.K m * (A*B*Real.exp (-((h+k)*x)/2)) := by
      rw [Finset.mul_sum, GmOffDiagReciprocalSixJet1242.K, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i≤m := by have := Finset.mem_range.mp hi; omega
      have hp : m=i+(m-i) := by omega
      calc
        _ = (m.choose i:ℝ) * ((x^i*|iteratedDeriv i f x|)*
            (x^(m-i)*|iteratedDeriv (m-i) g x|)) := by rw [show x^m = x^i*x^(m-i) by rw [← pow_add, ← hp]]; ring
        _ ≤ (m.choose i:ℝ)*((A*Real.exp (-(h*x)/2))*(B*Real.exp (-(k*x)/2))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (hf.2 i (hi'.trans hm) x hx)
              (hg.2 (m-i) (by omega) x hx) (by positivity) (by positivity)) (by positivity)
        _ = _ := by rw [show (A*Real.exp (-(h*x)/2))*(B*Real.exp (-(k*x)/2)) =
            A*B*(Real.exp (-(h*x)/2)*Real.exp (-(k*x)/2)) by ring, he]
    _ ≤ _ := by
      have hk := GmOffDiagDecayingColumnSixJet172.K_le_H m hm
      have ht := mul_le_mul_of_nonneg_right hk (show 0 ≤ A*B*Real.exp (-((h+k)*x)/2) by positivity)
      calc _ ≤ _ := ht
           _ = _ := by unfold H; ring

noncomputable def r (y x : ℝ) : ℝ := y⁻¹*x⁻¹
noncomputable def P (j : ℕ) (b y x : ℝ) : ℝ :=
  if j=0 then 1 else if j=1 then 1+b*r y x else 1+3*b*r y x+3*(r y x*r y x)
noncomputable def R (c : ℝ) : ℝ := common/c
noncomputable def B (c : ℝ) : ℝ := 1+3*R c+3*(H*(R c*R c))

theorem R_pos (c : ℝ) (hc : 0<c) : 0<R c := div_pos common_pos hc
theorem B_pos (c : ℝ) (hc : 0<c) : 0<B c := by
  have := R_pos c hc; have := H_pos; unfold B; positivity

theorem e_r (c y : ℝ) (hc : 0<c) (hy : c≤y) : E 0 (r y) (R c) := by
  have hy0 : 0<y := lt_of_lt_of_le hc hy
  have he := e_scale e_inv y⁻¹
  apply e_mono he
  rw [abs_of_pos (inv_pos.mpr hy0)]
  unfold R
  have hi : y⁻¹ ≤ c⁻¹ := by simpa only [one_div] using one_div_le_one_div_of_le hc hy
  simpa [div_eq_mul_inv, mul_comm] using mul_le_mul_of_nonneg_right hi common_pos.le

theorem e_P (c y : ℝ) (hc : 0<c) (hy : c≤y) (j : ℕ) (b : ℝ) (hb : |b|=1) :
    E 0 (P j b y) (B c) := by
  have hr := e_r c y hc hy
  have hrr : E 0 (fun x => r y x*r y x) (H*(R c*R c)) := by
    simpa using e_mul hr hr (R_pos c hc).le (R_pos c hc).le
  have hs := e_add e_one (e_scale hr b)
  have hl := e_add (e_add e_one (e_scale hr (3*b))) (e_scale hrr 3)
  simp only [abs_mul, hb, abs_of_pos (by norm_num : (0:ℝ)<3), mul_one, one_mul] at hs hl
  have hR := (R_pos c hc).le
  have hQ : 0≤H*(R c*R c) := by have := H_pos; positivity
  by_cases h0 : j=0
  · simpa [P,h0] using e_mono e_one (show (1:ℝ)≤B c by unfold B; nlinarith)
  · by_cases h1 : j=1
    · simpa [P,h0,h1] using e_mono hs (show 1+R c≤B c by unfold B; nlinarith)
    · rw [show P j b y = (fun x => 1+3*b*r y x+3*(r y x*r y x)) by
        funext x; simp only [P,if_neg h0,if_neg h1]]
      exact hl

def idx (a : ℕ) (b : Bool) : ℕ := if a=1 then (if b then 1 else 0) else (if b then 2 else 1)
noncomputable def sign (j : ℕ) : ℝ := if j=1 then 1 else -1
noncomputable def vsgn (b : Bool) : ℝ := if b then -1 else 1
theorem sign_abs (j : ℕ) : |sign j|=1 := by unfold sign; split_ifs <;> norm_num
theorem vsgn_abs (b : Bool) : |vsgn b|=1 := by cases b <;> norm_num [vsgn]

theorem r_expand (a : ℕ) (b : Bool) (y x : ℝ) :
    (if b then GmOffDiagSym159.Rm a (x*y) else GmOffDiagSym159.Rp a (x*y)) =
      (P (idx a b) (-1) y x * Real.exp (x*y) +
        sign (idx a b)*P (idx a b) 1 y x*Real.exp (-(x*y)))/2 := by
  cases b <;> by_cases ha : a=1 <;>
    simp [idx,ha,P,sign,GmOffDiagSym159.Rp,GmOffDiagSym159.Rm,
      Real.sinh_eq,Real.cosh_eq,r,div_eq_mul_inv,mul_inv_rev,inv_pow] <;> ring

theorem v_expand (a : ℕ) (b : Bool) (y x : ℝ) :
    (if b then GmOffDiagSym159.Vm a (x*y) else GmOffDiagSym159.Vp a (x*y)) =
      vsgn b*P (idx a b) 1 y x*Real.exp (-(x*y)) := by
  cases b <;> by_cases ha : a=1 <;>
    simp [GmOffDiagDecayingColumnSixJet172.vp_expansion,
      GmOffDiagDecayingColumnSixJet172.vm_expansion,
      GmOffDiagDecayingColumnSixJet172.r_literal,
      idx,ha,P,vsgn,r,div_eq_mul_inv,mul_inv_rev,inv_pow] <;> ring

theorem e_gap {h k A : ℝ} {f : ℝ → ℝ} (hf : E k f A) (hA : 0≤A) (hh : h≤k) : E h f A := by
  refine ⟨hf.1, fun m hm x hx => (hf.2 m hm x hx).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ hA
  apply Real.exp_le_exp.mpr
  have : 0≤x := by linarith
  nlinarith

noncomputable def D (c : ℝ) : ℝ := H*(H*(B c*B c)*common)
theorem D_pos (c : ℝ) (hc : 0<c) : 0<D c := by
  have := H_pos; have := B_pos c hc; have := common_pos; unfold D; positivity

theorem product_envelope (c y s : ℝ) (hc : 0<c) (hy : c≤y) (hs : c≤s) (hys : y≤s)
    (a : ℕ) (b d : Bool) :
    E (s-y) (fun x =>
      (if b then GmOffDiagSym159.Rm a (x*y) else GmOffDiagSym159.Rp a (x*y))*
      (if d then GmOffDiagSym159.Vm a (x*s) else GmOffDiagSym159.Vp a (x*s))) (D c) := by
  have hB := (B_pos c hc).le
  have hQ : 0≤H*(B c*B c) := by have := H_pos; positivity
  have pv := e_scale (e_P c s hc hs (idx a d) 1 (by norm_num)) (vsgn d)
  rw [vsgn_abs,one_mul] at pv
  have pp := e_mul (e_P c y hc hy (idx a b) (-1) (by norm_num)) pv hB hB
  have pm := e_mul (e_P c y hc hy (idx a b) 1 (by norm_num)) pv hB hB
  simp only [zero_add] at pp pm
  have ep := e_mul pp (e_exp (s-y) (by linarith)) hQ common_pos.le
  have em := e_mul pm (e_exp (s+y) (by linarith)) hQ common_pos.le
  simp only [zero_add] at ep em
  have em' := e_gap em (D_pos c hc).le (show s-y≤s+y by linarith)
  have ems := e_scale em' (sign (idx a b))
  rw [sign_abs,one_mul] at ems
  have ee := e_scale (e_add ep ems) (1/2)
  have heq : (fun x => (1/2:ℝ)*
      ((P (idx a b) (-1) y x*(vsgn d*P (idx a d) 1 s x))*Real.exp (-((s-y)*x))+
      sign (idx a b)*((P (idx a b) 1 y x*(vsgn d*P (idx a d) 1 s x))*Real.exp (-((s+y)*x))))) =
      (fun x => (if b then GmOffDiagSym159.Rm a (x*y) else GmOffDiagSym159.Rp a (x*y))*
      (if d then GmOffDiagSym159.Vm a (x*s) else GmOffDiagSym159.Vp a (x*s))) := by
    funext x
    rw [r_expand,v_expand]
    have he1 : Real.exp (-((s-y)*x)) = Real.exp (x*y)*Real.exp (-(x*s)) := by
      rw [← Real.exp_add]; congr 1; ring
    have he2 : Real.exp (-((s+y)*x)) = Real.exp (-(x*y))*Real.exp (-(x*s)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [he1,he2]; ring
  rw [heq] at ee
  rw [abs_of_pos (by norm_num : (0:ℝ)<1/2)] at ee
  convert ee using 1
  norm_num [D]; ring

theorem envelope_conclusion {h A : ℝ} {f : ℝ → ℝ} (hf : E h f A) :
    (∀ l : ℝ, 1≤l → ContDiffAt ℝ 6 f l) ∧
    ∀ m : ℕ, m≤6 → ∀ l : ℝ, 1≤l →
      |iteratedDeriv m f l| ≤ A*(l⁻¹)^m*Real.exp (-(h*l)/2) := by
  refine ⟨fun l hl => hf.1 6 l (by linarith), ?_⟩
  intro m hm l hl
  have hb := mul_le_mul_of_nonneg_left (hf.2 m hm l hl)
    (pow_nonneg (inv_nonneg.mpr (show 0≤l by linarith)) m)
  have he : (l⁻¹)^m*l^m=1 := by
    rw [← mul_pow, inv_mul_cancel₀ (show l≠0 by linarith),one_pow]
  calc
    _ = (l⁻¹)^m*(l^m*|iteratedDeriv m f l|) := by rw [← mul_assoc,he,one_mul]
    _ ≤ (l⁻¹)^m*(A*Real.exp (-(h*l)/2)) := hb
    _ = _ := by ring

theorem halfline_product_sixjet175 :
    ∀ c : ℝ, 0 < c → c < 2 → ∃ C : ℝ, 0 < C ∧
      ∀ a : ℕ, (a = 1 ∨ a = 2) →
      ∀ F G : ℝ → ℝ,
        (F = GmOffDiagSym159.Rp a ∨ F = GmOffDiagSym159.Rm a) →
        (G = GmOffDiagSym159.Vp a ∨ G = GmOffDiagSym159.Vm a) →
      ∀ y s : ℝ, c ≤ y → y ≤ 4 - c → c ≤ s → s ≤ 4 - c → y ≤ s →
        (∀ l : ℝ, 1 ≤ l →
          ContDiffAt ℝ 6 (fun t : ℝ => F (t * y) * G (t * s)) l) ∧
        ∀ m : ℕ, m ≤ 6 → ∀ l : ℝ, 1 ≤ l →
          |iteratedDeriv m (fun t : ℝ => F (t * y) * G (t * s)) l| ≤
            C * (l⁻¹)^m * Real.exp (-((s - y) * l) / 2) := by
  intro c hc _
  refine ⟨D c,D_pos c hc,?_⟩
  intro a _ F G hF hG y s hy _ hs _ hys
  rcases hF with rfl | rfl <;> rcases hG with rfl | rfl
  · exact envelope_conclusion (product_envelope c y s hc hy hs hys a false false)
  · exact envelope_conclusion (product_envelope c y s hc hy hs hys a false true)
  · exact envelope_conclusion (product_envelope c y s hc hy hs hys a true false)
  · exact envelope_conclusion (product_envelope c y s hc hy hs hys a true true)

end GmHalflineProductSixJet175

