import GmOffDiagSym159
import UpperFactors169
set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped BigOperators
namespace GmOffDiagDecayingColumnSixJet172
open GmOffDiagDenominatorSixJet166
open GmOffDiagUpperCoefficientSixJet169

noncomputable def r (y x : ℝ) : ℝ := (4/y) * t x

theorem r_literal (y x : ℝ) : r y x = 1/(x*y) := by
  simp only [r, t, div_eq_mul_inv, mul_inv_rev]
  ring

theorem r_smooth (y : ℝ) (n : ℕ) (x : ℝ) (hx : x ≠ 0) :
    ContDiffAt ℝ n (r y) x := contDiffAt_const.mul (t_smooth n x hx)

theorem vp_expansion (a : ℕ) (y x : ℝ) :
    GmOffDiagSym159.Vp a (x*y) =
      (if a = 1 then 1 else 1+r y x) * Real.exp (-(x*y)) := by
  simp only [GmOffDiagSym159.Vp, r_literal]
  split_ifs <;> ring

theorem vm_expansion (a : ℕ) (y x : ℝ) :
    GmOffDiagSym159.Vm a (x*y) =
      -(if a = 1 then 1+r y x else 1+3*r y x+3*(r y x*r y x)) *
        Real.exp (-(x*y)) := by
  simp only [GmOffDiagSym159.Vm, r_literal]
  split_ifs <;> simp only [div_eq_mul_inv, inv_pow] <;> ring

theorem vp_one_first (y x : ℝ) :
    deriv (fun z : ℝ => GmOffDiagSym159.Vp 1 (z*y)) x =
      -y * Real.exp (-(x*y)) := by
  have h := (((hasDerivAt_id x).mul_const y).neg.exp).deriv
  simpa [GmOffDiagSym159.Vp, mul_comm] using h

/-- A pointwise finite jet bound on a fixed open set; not an analytic premise. -/
def Jet (f : ℝ → ℝ) (A : ℝ) : Prop :=
  (∀ n : ℕ, ContDiffOn ℝ n f (Set.Ioi (0:ℝ))) ∧
  ∀ m : ℕ, m ≤ 6 → ∀ x : ℝ, 1 ≤ x → |iteratedDeriv m f x| ≤ A

theorem jet_one : Jet (fun _ : ℝ => 1) 1 := by
  refine ⟨fun _ => contDiffOn_const, ?_⟩
  intro m hm x hx
  by_cases hz : m=0
  · subst m; norm_num
  · have he := congrFun (iteratedDeriv_exp_const_mul m (0:ℝ)) x
    have he' : iteratedDeriv m (fun _ : ℝ => (1:ℝ)) x = 0 := by simpa [hz] using he
    rw [he']; norm_num

theorem jet_add {f g : ℝ → ℝ} {A B : ℝ} (hf : Jet f A) (hg : Jet g B) :
    Jet (fun x => f x+g x) (A+B) := by
  refine ⟨fun n => (hf.1 n).add (hg.1 n), ?_⟩
  intro m hm x hx
  have hxp : x ∈ Set.Ioi (0:ℝ) := by change 0<x; linarith
  rw [show (fun x => f x+g x) = f+g from rfl,
    iteratedDeriv_add ((hf.1 m).contDiffAt (isOpen_Ioi.mem_nhds hxp))
      ((hg.1 m).contDiffAt (isOpen_Ioi.mem_nhds hxp))]
  exact (abs_add_le _ _).trans (add_le_add (hf.2 m hm x hx) (hg.2 m hm x hx))

theorem jet_mul_const {f : ℝ → ℝ} {A : ℝ} (hf : Jet f A) (b : ℝ) :
    Jet (fun x => b*f x) (|b| * A) := by
  refine ⟨fun n => contDiffOn_const.mul (hf.1 n), ?_⟩
  intro m hm x hx
  have hxp : x ∈ Set.Ioi (0:ℝ) := by change 0<x; linarith
  rw [iteratedDeriv_const_mul ((hf.1 m).contDiffAt (isOpen_Ioi.mem_nhds hxp)), abs_mul]
  exact mul_le_mul_of_nonneg_left (hf.2 m hm x hx) (abs_nonneg _)

noncomputable def H : ℝ := 1 + ∑ j ∈ Finset.range 7, GmOffDiagReciprocalSixJet1242.K j

theorem K_nonneg (m : ℕ) : 0 ≤ GmOffDiagReciprocalSixJet1242.K m := by
  unfold GmOffDiagReciprocalSixJet1242.K
  exact Finset.sum_nonneg (fun i hi => by positivity)

theorem H_pos : 0 < H := by
  have := Finset.sum_nonneg (fun j (_ : j ∈ Finset.range 7) => K_nonneg j)
  unfold H; linarith

theorem K_le_H (m : ℕ) (hm : m ≤ 6) : GmOffDiagReciprocalSixJet1242.K m ≤ H := by
  have := Finset.single_le_sum (fun j (_ : j ∈ Finset.range 7) => K_nonneg j)
    (show m ∈ Finset.range 7 by simp; omega)
  unfold H; linarith

theorem jet_mul {f g : ℝ → ℝ} {A B : ℝ} (hf : Jet f A) (hg : Jet g B)
    (hA : 0 ≤ A) (hB : 0 ≤ B) : Jet (fun x => f x*g x) (H*(A*B)) := by
  refine ⟨fun n => (hf.1 n).mul (hg.1 n), ?_⟩
  intro m hm x hx
  apply (product_bound isOpen_Ioi hf.1 hg.1 m x (by change 0<x; linarith) A B
    (fun k hk => hf.2 k (hk.trans hm) x hx)
    (fun k hk => hg.2 k (hk.trans hm) x hx)).trans
  exact mul_le_mul_of_nonneg_right (K_le_H m hm) (mul_nonneg hA hB)

theorem jet_r (c y : ℝ) (hc : 0<c) (hy : c ≤ y) : Jet (r y) (720/c) := by
  have hy0 : 0<y := lt_of_lt_of_le hc hy
  refine ⟨fun n x hx => (r_smooth y n x (ne_of_gt hx)).contDiffWithinAt, ?_⟩
  intro m hm x hx
  change |iteratedDeriv m (fun x => (4/y)*t x) x| ≤ _
  rw [iteratedDeriv_const_mul (t_smooth m x (by linarith)), abs_mul,
    abs_of_pos (div_pos (by norm_num) hy0)]
  have ht := t_jet_bound m x hx
  have hfac : (m.factorial:ℝ)/4 ≤ 180 := by
    have : m=0 ∨ m=1 ∨ m=2 ∨ m=3 ∨ m=4 ∨ m=5 ∨ m=6 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [Nat.factorial]
  have hdiv : 4/y ≤ 4/c := by exact div_le_div_of_nonneg_left (by norm_num) hc hy
  calc
    _ ≤ (4/y)*180 := mul_le_mul_of_nonneg_left (ht.trans hfac) (by positivity)
    _ ≤ (4/c)*180 := mul_le_mul_of_nonneg_right hdiv (by norm_num)
    _ = 720/c := by ring

end GmOffDiagDecayingColumnSixJet172
namespace GmOffDiagDecayingColumnSixJet172
open GmOffDiagUpperCoefficientSixJet169

theorem jet_mono {f : ℝ → ℝ} {A B : ℝ} (hf : Jet f A) (h : A ≤ B) : Jet f B :=
  ⟨hf.1, fun m hm x hx => (hf.2 m hm x hx).trans h⟩

noncomputable def amp (a : ℕ) (minus : Bool) (y x : ℝ) : ℝ :=
  if minus then -(if a=1 then 1+r y x else 1+3*r y x+3*(r y x*r y x))
  else if a=1 then 1 else 1+r y x

noncomputable def A (c : ℝ) : ℝ := 1+3*(720/c)+3*(H*((720/c)*(720/c)))

theorem A_pos (c : ℝ) (hc : 0<c) : 0 < A c := by
  have := H_pos
  unfold A; positivity

theorem amp_jet (c y : ℝ) (hc : 0<c) (hy : c≤y) (a : ℕ) (b : Bool) :
    Jet (amp a b y) (A c) := by
  have hr := jet_r c y hc hy
  have hrr := jet_mul hr hr (by positivity) (by positivity)
  have hone := jet_one
  have hsmall := jet_add hone hr
  have hlarge := jet_add (jet_add hone (jet_mul_const hr 3)) (jet_mul_const hrr 3)
  have hR : 0 ≤ 720/c := by positivity
  have hQ : 0 ≤ H*((720/c)*(720/c)) := mul_nonneg H_pos.le (mul_nonneg hR hR)
  have h1 : 1 ≤ A c := by unfold A; nlinarith
  have hs : 1+720/c ≤ A c := by unfold A; nlinarith
  have hl : Jet (fun x => 1+3*r y x+3*(r y x*r y x)) (A c) := by
    simpa only [abs_of_pos (by norm_num : (0:ℝ)<3), A] using hlarge
  cases b <;> by_cases ha : a=1 <;> dsimp only [amp] <;> try simp only [if_false, if_true, ha]
  · exact jet_mono hone h1
  · have he : amp a false y = (fun x => 1+r y x) := by
      funext x; simp [amp, ha]
    rw [he]
    exact jet_mono hsmall hs
  · have hn := jet_mul_const (jet_mono hsmall hs) (-1)
    simpa only [abs_neg, abs_one, one_mul, neg_one_mul] using hn
  · have hn := jet_mul_const hl (-1)
    have he : amp a true y = (fun x => -(1+3*r y x+3*(r y x*r y x))) := by
      funext x; simp [amp, ha]
    rw [he]
    simpa only [abs_neg, abs_one, one_mul, neg_one_mul] using hn

theorem exp_smooth (y : ℝ) (n : ℕ) :
    ContDiffOn ℝ n (fun x : ℝ => Real.exp (-(x*y))) (Set.Ioi (0:ℝ)) :=
  (contDiffOn_id.mul contDiffOn_const).neg.exp

theorem exp_bound (y : ℝ) (hy : 0≤y) (hy4 : y≤4) (m : ℕ) (hm : m≤6) (x : ℝ) :
    |iteratedDeriv m (fun z : ℝ => Real.exp (-(z*y))) x| ≤
      4096 * Real.exp (-(x*y)) := by
  have he : (fun z : ℝ => Real.exp (-(z*y))) = (fun z => Real.exp ((-y)*z)) := by
    funext z; congr 1; ring
  rw [he, congrFun (iteratedDeriv_exp_const_mul m (-y)) x, abs_mul, abs_pow,
    abs_neg, abs_of_nonneg hy, abs_of_pos (Real.exp_pos _)]
  have hp : y^m ≤ (4:ℝ)^6 :=
    (pow_le_pow_left₀ hy hy4 m).trans (pow_le_pow_right₀ (by norm_num) hm)
  have hp' : y^m ≤ 4096 := by norm_num at hp ⊢; exact hp
  convert mul_le_mul_of_nonneg_right hp' (Real.exp_pos ((-y)*x)).le using 1 <;>
    congr 1 <;> ring

theorem profile_envelope (c y : ℝ) (hc : 0<c) (hy : c≤y) (hy4 : y≤4)
    (a : ℕ) (b : Bool) :
    (∀ x : ℝ, 1≤x → ContDiffAt ℝ 6
      (fun z => amp a b y z * Real.exp (-(z*y))) x) ∧
    ∀ m : ℕ, m≤6 → ∀ x : ℝ, 1≤x →
      |iteratedDeriv m (fun z => amp a b y z * Real.exp (-(z*y))) x| ≤
        (H*(A c*4096))*Real.exp (-(x*y)) := by
  have ha := amp_jet c y hc hy a b
  have hAc := A_pos c hc
  have hy0 : 0≤y := (lt_of_lt_of_le hc hy).le
  refine ⟨fun x hx => ((ha.1 6).mul (exp_smooth y 6)).contDiffAt
    (isOpen_Ioi.mem_nhds (by change 0<x; linarith)), ?_⟩
  intro m hm x hx
  have hb := product_bound isOpen_Ioi ha.1 (exp_smooth y) m x
    (by change 0<x; linarith) (A c) (4096*Real.exp (-(x*y)))
    (fun k hk => ha.2 k (hk.trans hm) x hx)
    (fun k hk => exp_bound y hy0 hy4 k (hk.trans hm) x)
  calc
    _ ≤ GmOffDiagReciprocalSixJet1242.K m * (A c*(4096*Real.exp (-(x*y)))) := hb
    _ ≤ H * (A c*(4096*Real.exp (-(x*y)))) :=
      mul_le_mul_of_nonneg_right (K_le_H m hm) (by positivity)
    _ = _ := by ring

theorem decaying_column_sixjet172 :
    ∀ c : ℝ, 0 < c → c < 2 → ∃ C : ℝ, 0 < C ∧
      ∀ a : ℕ, (a = 1 ∨ a = 2) →
      ∀ F : ℝ → ℝ, (F = GmOffDiagSym159.Vp a ∨ F = GmOffDiagSym159.Vm a) →
      ∀ y : ℝ, c ≤ y → y ≤ 4 - c →
        (∀ l : ℝ, 1 ≤ l → ContDiffAt ℝ 6 (fun t : ℝ => F (t * y)) l) ∧
        ∀ m : ℕ, m ≤ 6 → ∀ l : ℝ, 1 ≤ l →
          |iteratedDeriv m (fun t : ℝ => F (t * y)) l| ≤ C * Real.exp (-(l * y)) := by
  intro c hc hc2
  refine ⟨H*(A c*4096), mul_pos H_pos (mul_pos (A_pos c hc) (by norm_num)), ?_⟩
  intro a ha F hF y hy hy4
  have hy4' : y≤4 := by linarith
  rcases hF with rfl | rfl
  · have he : (fun z => GmOffDiagSym159.Vp a (z*y)) =
        (fun z => amp a false y z * Real.exp (-(z*y))) := by
      funext z; exact vp_expansion a y z
    rw [he]; exact profile_envelope c y hc hy hy4' a false
  · have he : (fun z => GmOffDiagSym159.Vm a (z*y)) =
        (fun z => amp a true y z * Real.exp (-(z*y))) := by
      funext z; exact vm_expansion a y z
    rw [he]; exact profile_envelope c y hc hy hy4' a true

end GmOffDiagDecayingColumnSixJet172

