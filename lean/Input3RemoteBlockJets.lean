import Input3RemoteAngularJets
open GmOffDiagSym159 GmActualOrderedBlock207 GmAffineEntrySumNorm1301 Input3EulerColumns Input3CoordinateBlock Input3ComparableCoordinate
open scoped BigOperators
set_option autoImplicit false
noncomputable section
namespace Input3RemoteFloor

theorem block_six : ∃ C : ℝ, 0<C ∧ ∀ (a : ℕ), (a=1 ∨ a=2) → ∀ (y s : ℝ) (β : Bool),
    0<y → y≤4 → 0<s → s≤4 → (if β then s≤y else y≤s) →
    ∀ (ξ : Fin 3→ℝ) (j : Fin 3), 1≤radius ξ → ∀ b : Bool,
    let K := fun t => blockCurve a y s β ξ j t-(if b then blockCenter a y s β else 0)
    (∀ i k, ContDiffAt ℝ 6 (fun t => K t i k) 0) ∧
    ∀ m : ℕ, m≤6 → N (J m K) ≤ C*(if b then min y s*radius ξ else 1)*(radius ξ)⁻¹^m := by
  obtain ⟨A,hA,H⟩ := centered_six
  let W' := 1+W 1+W 2
  have hW : 0<W' := by dsimp [W'];linarith [W_nonneg 1,W_nonneg 2]
  have hT : 0<total := by unfold total; linarith [Finset.sum_nonneg (s:=Finset.range 7) (fun m _ => cost_nonneg m)]
  refine ⟨total*A*W',by positivity,?_⟩
  intro a ha y s β hy hy4 hs hs4 ho ξ j hr b K
  let x := if β then y else s
  let z := if β then s else y
  let r := radius ξ
  let P := if b then z*r else 1
  have hx : 0<x := by cases β <;> assumption
  have hz : 0<z := by cases β <;> assumption
  have hx4 : x≤4 := by cases β <;> assumption
  have hzx : z≤x := by cases β <;> exact ho
  have hmin : min y s=z := by cases β <;> dsimp [z] at *;exact min_eq_left ho;exact min_eq_right ho
  have hr0 : 0<r := lt_of_lt_of_le zero_lt_one hr
  have hp : 0<P := by dsimp only [P];split <;> positivity
  let g := fun (i : Fin 8) (t : ℝ) => curve a y s β ξ j i t-(if b then axisCenter a y s β i else 0)
  let ρ := fun t : ℝ => Real.sqrt ((ξ j+t)^2+transverse ξ j)
  obtain ⟨hB,hX,hrad⟩ := radial_guards ξ j hr
  have he : ρ 0=r := by simpa [ρ,r] using hrad.symm
  have hd : ContDiffAt ℝ 6 ρ 0 := by
    apply ContDiffAt.sqrt
    · exact ((contDiffAt_const.add contDiffAt_id).pow 2).add contDiffAt_const
    · simpa using hX.ne'
  have coordJet (i : Fin 8) :
      ContDiffAt ℝ 6 (g i) 0 ∧ ∀ m : ℕ, m≤6 → |iteratedDeriv m (g i) 0|≤total*(A*P)*r⁻¹^m := by
    let p := vb β (slot i)
    let q := rb β (slot i)
    let f := fun v => F p q a x z v - (if b then central p q a x z else 0)
    have hf : JetBound f r (A*P) := by
      obtain ⟨U,V⟩ := H p q a ha hz hzx hx4 hr
      cases b <;> simp only [f,P,Bool.false_eq_true,if_false,if_true,sub_zero,mul_one] <;> assumption
    let V := fun t : ℝ => ((ξ (coord i)+velocity j i*t)/ρ t)^degree i
    have GI : g i = fun t => tableSign (slot i)*(f (ρ t)*V t) := by
      funext t
      dsimp only [g,curve,V,axisCenter,f,p,q,ρ,x,z]
      rw [genuine_profile]
      rcases axis_center_guard a ha y s β i with h|h
      · rw [h,pow_zero];cases b <;> simp
        ring
      · rw [h];cases b <;> simp <;> ring
    have hfs := hf.1
    rw [←he] at hfs
    have hvs : ContDiffAt ℝ 6 V 0 := ((contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).div hd
      (by rw [he];exact hr0.ne')).pow _
    rw [GI]
    refine ⟨contDiffAt_const.mul ((hfs.comp 0 hd).mul hvs),?_⟩
    intro m hm
    have h' := angular_transfer hr (mul_nonneg hA.le hp.le) f hf (degree i) m (by have := (guard β i).1; omega) hm
      (ξ j) (transverse ξ j) (ξ (coord i)) (velocity j i) hB hX hrad ((angular_guards ξ j).2.1 i) ((angular_guards ξ j).2.2 i)
    change |iteratedDeriv m (fun t => f (ρ t)*V t) 0|≤_ at h'
    rcases tableSign_mem (slot i) with h|h
    · rw [h];simpa only [one_mul] using h'
    · rw [h];simpa only [neg_one_mul,iteratedDeriv_neg,abs_neg] using h'
  have eq : K=fun t => ∑ i : Fin 8, ((g i t : ℝ):ℂ) • weights a i := by
    funext t
    dsimp only [K]
    rw [entire_curve]
    cases b <;> simp only [Bool.false_eq_true,if_false,if_true,sub_zero,g,curve,pow_zero,mul_one]
    rw [center_eq a ha,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Complex.ofReal_sub,sub_smul]
  rw [eq]
  have ht := GmFiniteMatrixLift202.finite_matrix_sixjet202 8 g (weights a) (fun i => (coordJet i).1)
  refine ⟨ht.1,?_⟩
  intro m hm
  refine ((ht.2 m (by omega)).2).trans ?_
  have Hs := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => mul_le_mul_of_nonneg_right ((coordJet i).2 m hm) (N_nonneg (weights a i)))
  rw [←Finset.mul_sum] at Hs
  change _≤total*(A*P)*r⁻¹^m*W a at Hs
  rw [hmin]
  change _≤total*A*W'*P*r⁻¹^m
  apply Hs.trans
  have hwa : W a≤W' := by rcases ha with rfl|rfl <;> dsimp [W'] <;> linarith [W_nonneg 1,W_nonneg 2]
  have H' := mul_le_mul_of_nonneg_left hwa (show 0≤total*(A*P)*r⁻¹^m by positivity)
  linarith only [H']

end Input3RemoteFloor
