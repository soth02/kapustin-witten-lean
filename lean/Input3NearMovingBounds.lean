import Input3NearActionSuppliers

open Set MeasureTheory KWTargetPerturbation Input3PhysicalKernel KWFprime255
open MWLitSmoothCutoffAdmissibility1197
set_option autoImplicit false
noncomputable section
namespace Input3Shell

theorem near_ball_bound {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ) {A : ℝ} (hA : NearEstimates ζ A)
    (i : Fin 5) {H : Point → KWFmu370.St} (hc : ContinuousOn H KWMW272.Slab)
    (hP : KWGraph545.PeriodicInterior 0 H) (hb : ChartBdd H) {p q : Point}
    (hp : p ∈ KWMW268.Q0box 0) (hq : q ∈ KWMW268.Q0box 0) {R : ℝ} (hr : rT p q/p 3 ≤ R) :
    ‖applyKernel (near ζ i) H p q‖ ≤ (2*A*NN H)*shellWeight p (-4+1/3) R q := by
  have e := near_increment_bound hζ hA i hc hP hb hp hq
  have hy := pos3 hp
  have ht : 0 ≤ rT p q/p 3 := div_nonneg (Real.sqrt_nonneg _) hy.le
  apply e.trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by linarith [hA.1]) (bounds hb).1)
  unfold shellWeight
  by_cases h : 0 < rT p q/p 3
  · rw [indicator_of_mem (show rT p q/p 3 ∈ Ioc 0 R from ⟨h,hr⟩)]
    by_cases hm : rT p q/p 3 ≤ 1/32
    · rw [indicator_of_mem (show rT p q/p 3 ∈ Ioc 0 (1/32) from ⟨h,hm⟩)]
    · rw [indicator_of_not_mem (show rT p q/p 3 ∉ Ioc 0 (1/32) from fun h' => hm h'.2)]
      exact mul_nonneg (Real.rpow_nonneg hy.le _) (Real.rpow_nonneg ht _)
  · rw [indicator_of_not_mem (show rT p q/p 3 ∉ Ioc 0 (1/32) from fun h' => h h'.1),
      indicator_of_not_mem (show rT p q/p 3 ∉ Ioc 0 R from fun h' => h h'.1)]

theorem union_scale {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ) (i : Fin 5)
    {p p' q : Point} (hp : p ∈ KWMW272.Slab) (hp' : p' ∈ KWMW272.Slab)
    (hs : rT p p' ≤ p 3/1024) (h : near ζ i p q ≠ 0 ∨ near ζ i p' q ≠ 0) :
    rT p q / p 3 ≤ 3/64 := by
  have hy : 0 < p 3 := hp.1
  have hy' : 0 < p' 3 := hp'.1
  apply (div_le_iff₀ hy).mpr
  rcases h with h | h
  · have e := (div_lt_iff₀ hy).mp (near_support hζ i p q h).2
    linarith
  · have e := (div_lt_iff₀ hy').mp (near_support hζ i p' q h).2
    have hyH := (abs_le.mp (radius_coords p p').2).1
    linarith [radius_triangle p p' q]

def annularWeight (p : Point) (a L R : ℝ) (q : Point) : ℝ :=
  (Ioc L R).indicator (fun t => (p 3)^(-3:ℝ)*t^a) (rT p q/p 3)

/-- The exterior difference of the actual near operators, before adding
the constant-in-source term controlled by the separate matrix cancellation. -/
theorem near_move_bound {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ) {A : ℝ}
    (hA : NearEstimates ζ A) (i : Fin 5) {H : Point → KWFmu370.St}
    (hc : ContinuousOn H KWMW272.Slab) (hP : KWGraph545.PeriodicInterior 0 H) (hb : ChartBdd H)
    {p p' q : Point} (hp : p ∈ KWMW268.Q0box 0) (hp' : p' ∈ KWMW268.Q0box 0)
    (hq : q ∈ KWMW268.Q0box 0) (hd : 0 < rT p p') (hs : rT p p' ≤ p 3/1024)
    (hout : 4*rT p p' < rT p q) :
    ‖(near ζ i p q-near ζ i p' q) (H q-H p)‖ ≤
      (2*A*NN H*(rT p p'/p 3))*annularWeight p (-5+1/3) (4*(rT p p'/p 3)) (3/64) q := by
  let δ := rT p p'/p 3
  let t := rT p q/p 3
  have hy := pos3 hp
  have ht : 0 < t := div_pos (by linarith) hy
  have hδ : 0 ≤ δ := (div_pos hd hy).le
  obtain ⟨hN,hR⟩ := bounds hb
  have hpos : 0 ≤ 2*A*NN H*δ := mul_nonneg (mul_nonneg (by linarith [hA.1]) hN) hδ
  by_cases hk : near ζ i p q = 0 ∧ near ζ i p' q = 0
  · rw [hk.1,hk.2,sub_self,ContinuousLinearMap.zero_apply,norm_zero]
    apply mul_nonneg hpos
    exact indicator_nonneg (fun _ hm => mul_nonneg (Real.rpow_nonneg hy.le _)
      (Real.rpow_nonneg (by change 4*δ < _ ∧ _ at hm; linarith [hm.1]) _)) _
  · have hu := union_scale hζ i hp.2 hp'.2 hs (not_and_or.mp hk)
    have hm : t ∈ Ioc (4*δ) (3/64) := ⟨by dsimp [δ,t]; rw [← mul_div_assoc]; exact div_lt_div_of_pos_right hout hy,hu⟩
    have hhalf : rT p q ≤ p 3/2 := by have e := (div_le_iff₀ hy).mp hu; linarith
    have hh := torus_increment hc hP hN hR (closed_of_Q hp) (closed_of_Q hq) hhalf
    rw [norm_sub_rev] at hh
    have hn : rT p q ≠ 0 := by linarith
    have hM := (hA.2 i p q hp.2 hq.2 hn).2 p' hp'.2 hd (by linarith) hout.le
    have ex : t^(-nu i-1) ≤ t^(-5:ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_ge ht (by linarith [hm.2])
      unfold nu; split_ifs <;> norm_num
    have hb' : 0 ≤ A*(p 3)^(-3:ℝ)*δ := mul_nonneg (mul_nonneg hA.1 (Real.rpow_nonneg hy.le _)) hδ
    have hM' := hM.trans (mul_le_mul_of_nonneg_left ex hb')
    have e := ((near ζ i p q-near ζ i p' q).le_opNorm (H q-H p)).trans
      (mul_le_mul hM' hh (norm_nonneg _) (mul_nonneg hb' (Real.rpow_nonneg ht.le _)))
    unfold annularWeight
    rw [indicator_of_mem hm,Real.rpow_add ht]
    exact e.trans_eq (by dsimp [t,δ]; ring)

end Input3Shell
