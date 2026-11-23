import Input3ComparableSecond
import Input3ShortComparable
import Input3SecondHigh
open scoped BigOperators
open GmOffDiagSym159 GmAffineEntrySumNorm1301 GmActualSegment224 GmOffDiagOverlap159
open Input3SeparatedKernel Input3UniformModes Input3HRGuard
set_option autoImplicit false
noncomputable section
namespace Input3ComparableStencil

theorem segment :
    ∃ C : ℝ, 0<C ∧ ∀ (a : ℕ), (a=1 ∨ a=2) → ∀ (y s : ℝ) (β : Bool),
      0<y → y≤4 → 0<s → s≤4 → (if β then s≤y else y≤s) → max y s≤2*min y s →
      ∀ (ξ : Fin 3 → ℝ) (j : Fin 3) (i : Fin 5) (h R : ℝ), 0<h → 1<R →
      (∀ t ∈ Set.Icc 0 (2*h), R≤radius (shift ξ j t)) →
      N (Nat.iterate (fun g : ℝ → M24 => fun t => g (t+h)-g t) 2 (rowCurve a y s β ξ j i) 0)
        ≤ C*h^2*(max y s)*R⁻¹*Real.exp (-(|y-s| *R)/2) := by
  obtain ⟨A,hA,H⟩ := Input3ComparableSecond.rows
  refine ⟨576*A,by positivity,?_⟩
  intro a ha y s β hy hy4 hs hs4 hord hcomp ξ j i h R hh hR guard
  let Q := rowCurve a y s β ξ j i
  let M := max y s
  let d := |y-s|
  let K := A*M*R⁻¹*Real.exp (-(d*R)/2)
  have hm : 0<M := hy.trans_le (le_max_left _ _)
  have hd0 : 0≤d := abs_nonneg _
  have hr0 : 0<R := lt_trans zero_lt_one hR
  have data (b : ℝ) (hb : b∈Set.Icc 0 (2*h)) :
      (∀ p q, ContDiffAt ℝ 6 (fun u => Q u p q) b) ∧
      (∀ p q, ‖iteratedDeriv 2 (fun u => Q u p q) b‖≤K) := by
    let r := radius (shift ξ j b)
    have hRr : R≤r := guard b hb
    have hr := hr0.trans_le hRr
    have hd := H a ha y s β hy hy4 hs hs4 hord hcomp (shift ξ j b) j (hR.trans_le hRr) i
    change (∀ p q, ContDiffAt ℝ 6 (fun u => rowCurve a y s β (shift ξ j b) j i u p q) 0) ∧
      N (J 2 (rowCurve a y s β (shift ξ j b) j i))≤A*M*r⁻¹*Real.exp (-(d*r)/2) at hd
    rw [row_translate] at hd
    refine ⟨fun p q => smooth_unshift (fun u => Q u p q) b (hd.1 p q),?_⟩
    intro p q
    have he := GmActualSegment224.entry_le (J 2 (fun u => Q (b+u))) p q
    have eq := congrFun (iteratedDeriv_comp_const_add 2 (fun v => Q v p q) b) 0
    change iteratedDeriv 2 (fun u => Q (b+u) p q) 0=iteratedDeriv 2 (fun u => Q u p q) (b+0) at eq
    change ‖iteratedDeriv 2 (fun u => Q (b+u) p q) 0‖≤_ at he
    rw [eq,add_zero] at he
    have hi := (inv_le_inv₀ hr hr0).2 hRr
    have hx : Real.exp (-(d*r)/2)≤Real.exp (-(d*R)/2) := Real.exp_le_exp.2 (by nlinarith only [mul_le_mul_of_nonneg_left hRr hd0])
    exact he.trans (hd.2.trans (mul_le_mul (mul_le_mul_of_nonneg_left hi (by positivity)) hx (Real.exp_pos _).le (by positivity)))
  have he (p q : Fin 24) := GmDifferenceTower223.difference_bound223
    (fun r => iteratedDeriv r (fun u => Q u p q)) 2 0 h K hh (by dsimp only [K]; positivity)
    (by intro r hr b hb; exact tower_deriv _ b ((data b (by simpa using hb)).1 p q) r (by omega))
    (by intro b hb; exact (data b (by simpa using hb)).2 p q)
  unfold N
  calc
    _ ≤ ∑ p : Fin 24, ∑ q : Fin 24, h^2*K := by
      apply Finset.sum_le_sum; intro p _; apply Finset.sum_le_sum; intro q _
      rw [entry_difference]
      simpa only [iteratedDeriv_zero] using he p q
    _ = _ := by simp [K,d,M]; ring

set_option maxHeartbeats 1200000 in
theorem high :
    ∃ C : ℝ, 0<C ∧ ∀ (i : Fin 5) (j : Fin 3) (y s : ℝ),
      0<y → y≤4 → 0<s → s≤4 → max y s≤2*min y s → ∀ n : Lattice, (∃ k, 12 < |(n k:ℝ)|) →
      N ((diff j)^[2] (coeff i y s) n)≤C*(max y s)*(weight n)⁻¹*Real.exp (-(|y-s| *lam n)/4) := by
  obtain ⟨A,hA,H⟩ := segment
  let h := Real.pi/3
  have hh : 0<h := by dsimp [h]; positivity
  refine ⟨2*A*h^2*(24/Real.pi),by positivity,?_⟩
  intro i j y s hy hy4 hs hs4 hor n hn
  let β : Bool := decide (s≤y)
  have hb : (if β then s≤y else y≤s) := by
    by_cases h : s≤y
    · simp [β,h]
    · simp [β,h,(lt_of_not_ge h).le]
  let Q := fun a : ℕ => rowCurve a y s β (xi n) j i
  let R := lam n/2
  let M := max y s
  let d := |y-s|
  have hR : 1<R := by dsimp [R]; linarith [lam_large244 n hn,Real.pi_gt_three]
  have hr0 := lt_trans zero_lt_one hR
  have hM := hy.trans_le (le_max_left y s)

  have bound (a : ℕ) (ha : a=1 ∨ a=2) : N (Nat.iterate (fun g : ℝ → M24 => fun t => g (t+h)-g t) 2 (Q a) 0)
      ≤ A*h^2*M*R⁻¹*Real.exp (-(d*R)/2) :=
    H a ha y s β hy hy4 hs hs4 hb hor _ j i h R hh hR (fun v hv =>
      segment_radius244 n hn j v ⟨hv.1,by have hv' : v≤2*(Real.pi/3) := hv.2; linarith [Real.pi_pos]⟩)
  have samp (k : ℕ) (hk : k≤6) : coeff i y s (n+k • ej j)=Q 1 ((k:ℝ)*h)+Q 2 ((k:ℝ)*h) :=
    GmLatticeSampleBinding244.lattice_sample_binding244 y s (n+k • ej j)
      (sample_ne_zero244 n hn j k hk) _ (xi_shift244 n j k) i
  have tr := GmLatticeSegmentTransport244.iterate_diff_samples244 j (coeff i y s) (fun v => Q 1 v+Q 2 v) n h samp 2 0 (by decide)
  simp only [zero_smul,add_zero,Nat.cast_zero,zero_mul] at tr
  rw [tr,GmLatticeSegmentTransport244.iterate_segment_add244]
  refine (N_add _ _).trans ((add_le_add (bound 1 (Or.inl rfl)) (bound 2 (Or.inr rfl))).trans ?_)
  have hn0 : n≠0 := by simpa using sample_ne_zero244 n hn j 0 (by decide)
  have hw : weight n≤(24/Real.pi)*R := by dsimp [R]; convert weight_le_lam244 n hn0 using 1; ring
  have hi : R⁻¹≤(24/Real.pi)*(weight n)⁻¹ := by
    simpa only [one_mul,one_div,div_eq_mul_inv] using
      ((div_le_div_iff₀ hr0 (weight_pos n)).mpr (by simpa using hw) : 1/R≤(24/Real.pi)/weight n)
  rw [show -(d*R)/2=-(d*lam n)/4 by dsimp [R]; ring]
  change _ ≤ (2*A*h^2*(24/Real.pi))*M*(weight n)⁻¹*Real.exp (-(d*lam n)/4)
  nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi
    (by change 0≤2*A*h^2*(max y s); positivity)) (Real.exp_pos (-(d*lam n)/4)).le]

theorem envelope :
    ∃ C : ℝ, 0<C ∧ ∀ (i : Fin 5) (j : Fin 3) (y s : ℝ),
      0<y → y≤4 → 0<s → s≤4 → max y s≤2*min y s → ∀ n : Lattice,
      N ((diff j)^[2] (coeff i y s) n)≤C*(max y s)*(weight n)⁻¹*Real.exp (-(|y-s| *lam n)/4) := by
  obtain ⟨A,hA,H⟩ := high
  obtain ⟨B,hB,J⟩ := Input3ShortComparable.envelope
  refine ⟨max A B,lt_of_lt_of_le hA (le_max_left _ _),?_⟩
  intro i j y s hy hy4 hs hs4 hor n
  have hM := hy.trans_le (le_max_left y s)
  have hw := weight_pos n
  by_cases hn : ∃ k, 12 < |(n k:ℝ)|
  · apply (H i j y s hy hy4 hs hs4 hor n hn).trans
    gcongr
    exact le_max_left _ _
  · push_neg at hn
    apply (J i j y s hy hy4 hs hs4 n hn).trans
    gcongr
    exact le_max_right _ _

end Input3ComparableStencil
