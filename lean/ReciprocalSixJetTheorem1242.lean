import ReciprocalInduction1242
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace GmOffDiagReciprocalSixJet1242
open GmOffDiagRadialDenominator160 GmOffDiagDenominatorSixJet166
open ReciprocalInduction1242

noncomputable def regularSet (a : ℕ) : Set ℝ := {x | x ≠ 0 ∧ d a x ≠ 0}

theorem regularSet_open (a : ℕ) : IsOpen (regularSet a) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  exact (eventually_ne_nhds hx.1).and
    ((d_smooth 0 a x hx.1).continuousAt.eventually_ne hx.2)

theorem regularSet_member (a : ℕ) (ha : a=1 ∨ a=2) (x : ℝ) (hx : 1 ≤ x) :
    x ∈ regularSet a := ⟨by linarith, denominator_ne a ha x hx⟩

theorem d_regular (a k : ℕ) : ContDiffOn ℝ k (d a) (regularSet a) :=
  fun x hx => (d_smooth k a x hx.1).contDiffWithinAt

theorem r_regular (a k : ℕ) :
    ContDiffOn ℝ k (fun x => (d a x)⁻¹) (regularSet a) :=
  fun x hx => ((d_smooth k a x hx.1).inv hx.2).contDiffWithinAt

theorem dr_regular (a k : ℕ) : ContDiffOn ℝ k (deriv (d a)) (regularSet a) := by
  exact (d_regular a (k+1)).deriv_of_isOpen (regularSet_open a) (by norm_cast)

theorem inverse_differential (a : ℕ) : Set.EqOn
    (deriv (fun x => (d a x)⁻¹))
    (fun x => -(deriv (d a) x * ((d a x)⁻¹ * (d a x)⁻¹))) (regularSet a) := by
  intro x hx
  have hd := (d_smooth 1 a x hx.1).differentiableAt (by norm_num)
  rw [(hd.hasDerivAt.inv hx.2).deriv]
  simp only [div_eq_mul_inv, inv_pow, pow_two]
  ring

noncomputable def K (n : ℕ) : ℝ := ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ)

theorem K_nonneg (n : ℕ) : 0 ≤ K n := by unfold K; positivity

/-- A finite-order majorant obtained from the differentiated inverse identity.
The order is arbitrary here, but the final consumer below uses only six. -/
theorem reciprocal_finite (a : ℕ) (ha : a=1 ∨ a=2) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ j ≤ N, ∀ x : ℝ, 1 ≤ x →
      x^j * |iteratedDeriv j (fun y => (d a y)⁻¹) x| ≤ C := by
  induction N with
  | zero =>
    refine ⟨4, by norm_num, ?_⟩
    intro j hj x hx
    have hj0 : j=0 := by omega
    subst j
    simpa using reciprocal_zero_bound a ha x hx
  | succ n ih =>
    obtain ⟨C, hC, hbound⟩ := ih
    let D : ℝ := ∑ i ∈ Finset.range (n+2), bc i
    let E : ℝ := ∑ i ∈ Finset.range (n+1), K i
    have hD : 0 ≤ D := Finset.sum_nonneg (fun i hi => (bc_pos i).le)
    have hE : 0 ≤ E := Finset.sum_nonneg (fun i hi => K_nonneg i)
    have hKn := K_nonneg n
    have hstep : 0 ≤ K n * D * (E*(C*C)) := by positivity
    refine ⟨C+1+K n * D * (E*(C*C)), by linarith, ?_⟩
    intro j hj x hx
    by_cases hjn : j ≤ n
    · exact (hbound j hjn x hx).trans (by linarith)
    have hjs : j=n+1 := by omega
    subst j
    have hxs := regularSet_member a ha x hx
    have hx0 : 0 ≤ x := by linarith
    have hdB (i : ℕ) (hi : i ≤ n) :
        x^(i+1) * |iteratedDeriv i (deriv (d a)) x| ≤ D := by
      rw [← iteratedDeriv_succ']
      apply (d_weighted a (i+1) ha x hx).trans
      apply Finset.single_le_sum (fun k hk => (bc_pos k).le)
      exact Finset.mem_range.mpr (by omega)
    have hrB (i : ℕ) (hi : i ≤ n) :
        x^(i+0) * |iteratedDeriv i (fun y => (d a y)⁻¹) x| ≤ C := by
      simpa using hbound i hi x hx
    have hrrB (i : ℕ) (hi : i ≤ n) :
        x^(i+0) * |iteratedDeriv i (fun y => (d a y)⁻¹ * (d a y)⁻¹) x| ≤ E*(C*C) := by
      have hb := weighted_product (regularSet_open a) (r_regular a) (r_regular a)
        i 0 0 x hxs hx0 C C
        (fun k hk => hrB k (hk.trans hi)) (fun k hk => hrB k (hk.trans hi))
      have hki : K i ≤ E := by
        apply Finset.single_le_sum (fun k hk => K_nonneg k)
        exact Finset.mem_range.mpr (by omega)
      calc
        _ ≤ K i * (C*C) := by simpa only [Nat.add_zero, K] using hb
        _ ≤ E * (C*C) := mul_le_mul_of_nonneg_right hki (by positivity)
    have hb := weighted_product (regularSet_open a) (dr_regular a)
      (fun k => (r_regular a k).mul (r_regular a k))
      n 1 0 x hxs hx0 D (E*(C*C)) hdB hrrB
    have hid := (inverse_differential a).iteratedDeriv_of_isOpen (regularSet_open a) n hxs
    rw [iteratedDeriv_neg] at hid
    rw [iteratedDeriv_succ', hid, abs_neg]
    have hb' : x^(n+1) * |iteratedDeriv n
        (fun y => deriv (d a) y * ((d a y)⁻¹ * (d a y)⁻¹)) x| ≤
        K n * D * (E*(C*C)) := by
      simpa only [K, Nat.add_zero, mul_assoc] using hb
    exact hb'.trans (by linarith)

theorem reciprocal_sixjet1242 :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℕ, (a=1 ∨ a=2) →
      (∀ l : ℝ, 1 ≤ l → ContDiffAt ℝ 6 (fun x : ℝ => (d a x)⁻¹) l) ∧
      ∀ m : ℕ, m ≤ 6 → ∀ l : ℝ, 1 ≤ l →
        |iteratedDeriv m (fun x : ℝ => (d a x)⁻¹) l| ≤ C/l^m := by
  obtain ⟨C₁, hC₁, h₁⟩ := reciprocal_finite 1 (Or.inl rfl) 6
  obtain ⟨C₂, hC₂, h₂⟩ := reciprocal_finite 2 (Or.inr rfl) 6
  refine ⟨C₁+C₂, by linarith, ?_⟩
  intro a ha
  refine ⟨fun l hl => reciprocal_smooth 6 a ha l hl, ?_⟩
  intro m hm l hl
  apply (le_div_iff₀ (by positivity : 0 < l^m)).mpr
  rw [mul_comm]
  rcases ha with rfl | rfl
  · exact (h₁ m hm l hl).trans (by linarith)
  · exact (h₂ m hm l hl).trans (by linarith)

end GmOffDiagReciprocalSixJet1242
