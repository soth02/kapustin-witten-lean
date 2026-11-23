import Input3RemoteHighRadial
import Input3RemoteMixedRadial
open Set Filter GmOffDiagSym159 Input3EulerColumns
open scoped Topology ContDiff
set_option autoImplicit false
noncomputable section
namespace Input3RemoteFloor

theorem jet_const (c : ℝ) {r : ℝ} (hr : 1≤r) : JetBound (fun _ => c) r |c| := by
  have h := (GmHalflineProductSixJet175.e_one.2 0 (by decide) r hr)
  have H : JetBound (fun _ => (1:ℝ)) r 1 := ⟨contDiffAt_const,fun m hm => by
    simpa using GmHalflineProductSixJet175.e_one.2 m hm r hr⟩
  simpa only [mul_one] using H.const_mul c

theorem principal (p q : Bool) (a : ℕ) (ha : a=1 ∨ a=2) (x z : ℝ) :
    central p q a x z=(z/x)^a*(if p=false ∧ q=true then -1 else 0) := by
  rcases ha with rfl|rfl <;> cases p <;> cases q <;> norm_num [central,vzero,rzero,Input3LowTaylor.m]

theorem scalar_cost (p q : Bool) (a : ℕ) (ha : a=1 ∨ a=2) :
    ∃ C : ℝ, 0<C ∧ ∀ {x z r : ℝ}, 0<z → z≤x → x≤4 → 1≤r →
      JetBound (F p q a x z) r C ∧
      JetBound (fun t => F p q a x z t-central p q a x z) r (C*(z*r)) := by
  obtain ⟨A,hA,low'⟩ := low p q a ha
  obtain ⟨B,hB,mix⟩ := mixed p q a ha
  obtain ⟨D,hD,high'⟩ := Input3RemoteHigh.high
  let C := A+B+D+3
  have hC : 0<C := by dsimp [C];positivity
  refine ⟨C,hC,?_⟩
  intro x z r hz hzx hx4 hr
  have hx := hz.trans_le hzx
  have hr0 := lt_of_lt_of_le zero_lt_one hr
  let J := central p q a x z
  have ht : 0<z/x := div_pos hz hx
  have ht' : z/x≤1 := (div_le_one hx).2 hzx
  have hp : (z/x)^a≤z/x := by rcases ha with rfl|rfl; simp;rw [pow_two];exact mul_le_of_le_one_left ht.le ht'
  have hj : |J|≤z/x := by
    dsimp only [J]
    rw [principal p q a ha,abs_mul,abs_of_nonneg (pow_nonneg ht.le _)]
    split_ifs <;> simp [hp,ht.le]
  have hJ := (jet_const J hr).mono (hj.trans ht')
  have hzb := mul_pos hz hr0
  by_cases h : x*r≤1
  · have L := low' hz hzx hr h
    have X := L.add hJ hr0.le
    have hzr := (mul_le_mul_of_nonneg_right hzx hr0.le).trans h
    have h1 : A*(z*r)+1≤C := by dsimp [C];linarith [mul_le_of_le_one_right hA.le hzr]
    refine ⟨?_,L.mono (mul_le_mul_of_nonneg_right (by dsimp [C];linarith) hzb.le)⟩
    simpa only [J,sub_add_cancel] using X.mono h1
  · have X : 1≤x*r := le_of_not_ge h
    have jr : |J|≤z*r := hj.trans ((div_le_iff₀ hx).mpr (by nlinarith only [mul_le_mul_of_nonneg_left X hz.le]))
    by_cases t : z*r≤1
    · have M := mix hx hx4 hz hr X t
      have K := M.sub ((jet_const J hr).mono jr) hr0.le
      refine ⟨M.mono ?_,K.mono ?_⟩
      · dsimp [C];linarith [mul_le_of_le_one_right hB.le t]
      · dsimp [C];nlinarith only [mul_nonneg hA.le hzb.le,mul_nonneg hD.le hzb.le,hzb.le]
    · have hx' : 1≤z*r := le_of_not_ge t
      have D' := high' p q a ha hz hx4 hzx hr hx'
      refine ⟨D'.mono (by dsimp [C];linarith),(D'.sub hJ hr0.le).mono ?_⟩
      have he : D+1≤C := by dsimp [C];linarith
      exact he.trans (le_mul_of_one_le_right hC.le hx')

theorem costs {P : Bool → Bool → ℕ → ℝ → Prop}
    (mono : ∀ p q a {C D : ℝ}, C≤D → P p q a C → P p q a D)
    (ex : ∀ p q a, a=1 ∨ a=2 → ∃ C : ℝ, 0<C ∧ P p q a C) :
    ∃ C : ℝ, 0<C ∧ ∀ p q a, a=1 ∨ a=2 → P p q a C := by
  let I := Bool × Bool × Bool
  let b := fun i : I => if i.2.2 then 1 else 2
  have e (i : I) : ∃ C : ℝ, 0<C ∧ P i.1 i.2.1 (b i) C := ex _ _ _ (by dsimp [b];split <;> simp)
  choose A hp HA using e
  let C := 1+∑ i : I,A i
  have B (i : I) : A i≤C := (Finset.single_le_sum (fun j _ => (hp j).le) (Finset.mem_univ i)).trans (by dsimp [C];linarith)
  refine ⟨C,(hp (true,true,true)).trans_le (B _),?_⟩
  intro p q a ha
  rcases ha with rfl|rfl
  · exact mono p q 1 (B (p,q,true)) (HA (p,q,true))
  · exact mono p q 2 (B (p,q,false)) (HA (p,q,false))

theorem centered_six : ∃ C : ℝ, 0<C ∧ ∀ p q a, a=1 ∨ a=2 →
    ∀ {x z r : ℝ}, 0<z → z≤x → x≤4 → 1≤r →
      JetBound (F p q a x z) r C ∧ JetBound (fun t => F p q a x z t-central p q a x z) r (C*(z*r)) := by
  apply costs (ex:=scalar_cost)
  intro p q a C D h H x z r hz hzx hx hr
  obtain ⟨A,B⟩ := H hz hzx hx hr
  exact ⟨A.mono h,B.mono (mul_le_mul_of_nonneg_right h (mul_nonneg hz.le (le_trans zero_le_one hr)))⟩

end Input3RemoteFloor
