import Input3ChartActionBounds

open Set Filter KWTargetPerturbation KWFprime255 Input3PhysicalKernel
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Input3Shell

def ClosedCell (p : Point) : Prop := (∀ j : Fin 3, |p j.castSucc| ≤ 3) ∧ p 3 ∈ Ioo (0:ℝ) 4

theorem closed_of_Q {p : Point} (hp : p ∈ KWMW268.Q0box 0) : ClosedCell p := by
  refine ⟨fun j => ?_,hp.2⟩
  exact (abs_lt.mpr (show -3 < p j.castSucc ∧ p j.castSucc < 3 by simpa [KWMW268.a] using hp.1 j)).le

noncomputable def contract (t : ℝ) (p : Point) : Point := fun j => if j=3 then p j else t*p j

theorem contract_mem {p : Point} (hp : ClosedCell p) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    contract t p ∈ KWMW268.Q0box 0 := by
  refine ⟨fun j => ?_,by simpa [contract] using hp.2⟩
  have e : |t*p j.castSucc| < 3 := by
    rw [abs_mul,abs_of_pos ht.1]
    exact (mul_le_mul_of_nonneg_left (hp.1 j) ht.1.le).trans_lt (by linarith [ht.2])
  have hn : j.castSucc ≠ (3:Fin 4) := Fin.castSucc_ne_last j
  simpa [contract,hn,KWMW268.a] using abs_lt.mp e

theorem contract_dist {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (p q : Point) :
    dist (contract t p) (contract t q) ≤ dist p q := by
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro j
  by_cases hj : j=3
  · simpa only [contract,if_pos hj] using dist_le_pi_dist p q j
  · simp only [contract,if_neg hj,Real.dist_eq,← mul_sub,abs_mul,abs_of_pos ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2.le).trans ((Real.dist_eq ..) ▸ dist_le_pi_dist p q j)

theorem contract_limit (p : Point) : Tendsto (fun t => contract t p) (𝓝[<] 1) (𝓝 p) := by
  apply tendsto_pi_nhds.mpr
  intro j
  by_cases h : j=3
  · simp only [contract,if_pos h]; exact tendsto_const_nhds
  · simp only [contract,if_neg h]
    have e : Tendsto (fun t : ℝ => t) (𝓝[<] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [one_mul] using e.mul_const (p j)

theorem closed_increment {H : Point → KWFmu370.St} (hc : ContinuousOn H KWMW272.Slab)
    {N : ℝ} (hN : 0 ≤ N) (hR : RhoBound N H) {p q : Point} (hp : ClosedCell p) (hq : ClosedCell q)
    (d : ℝ) (hd : dist p q ≤ d) (hhalf : d ≤ p 3/2) :
    ‖H p - H q‖ ≤ N*(d/p 3)^(1/3:ℝ) := by
  have tlim (z : Point) (hz : ClosedCell z) : Tendsto (fun t => H (contract t z)) (𝓝[<] 1) (𝓝 (H z)) :=
    ((hc z hz.2).continuousAt (KWMW272.Slab_open.mem_nhds hz.2)).tendsto.comp (contract_limit z)
  apply le_of_tendsto ((tlim p hp).sub (tlim q hq)).norm
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0:ℝ)<1)] with t ht
  have htc := (contract_dist ht p q).trans hd
  have hh : contract t p 3 = p 3 := by simp [contract]
  have e := hR.2 _ (contract_mem hp ht) _ (contract_mem hq ht) (hh.symm ▸ htc.trans hhalf)
  rw [hh] at e
  exact e.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_nonneg dist_nonneg hp.2.1.le)
    (div_le_div_of_nonneg_right htc hp.2.1.le) (by norm_num)) hN)

end Input3Shell
