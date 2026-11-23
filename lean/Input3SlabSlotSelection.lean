import Input3PeriodicSlabHolder
import Input3LocallyCompactSelection
import Mathlib.Topology.MetricSpace.Equicontinuity

open KWTargetPerturbation Set Filter Metric
open KWFmu370 (St)
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Input3FiniteForcing

abbrev Slab := KWMW272.Slab

theorem slot_selection (u : ℕ → Fin 5 → Point → St) (M : ℝ) (hM : 0≤M)
    (hc : ∀ n j, ContinuousOn (u n j) Slab)
    (hp : ∀ n j, KWGraph545.PeriodicInterior 0 (u n j))
    (hb : ∀ n j, KWFprime255.RhoBound M (u n j)) :
    ∃ b : C(Slab,Fin 5 → St), ∃ σ : ℕ → ℕ, StrictMono σ ∧
      TendstoLocallyUniformly (fun n (p:Slab) j => u (σ n) j p) b atTop := by
  letI : LocallyCompactSpace Slab := KWMW272.Slab_open.locallyCompactSpace
  let a (n : ℕ) : C(Slab,Fin 5 → St) :=
    ⟨fun p j => u n j p,continuous_pi (fun j => continuousOn_iff_continuous_restrict.mp (hc n j))⟩
  have he : Equicontinuous (fun n p => a n p) := by
    intro p
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    let w (q : Slab) := 7*M*(dist (p:Point) (q:Point)/p.val 3)^(1/3:ℝ)
    have hw : Continuous w := continuous_const.mul ((Real.continuous_rpow_const (by norm_num : 0≤(1/3:ℝ))).comp
      ((continuous_const.dist continuous_subtype_val).div_const _))
    have hw0 : w p=0 := by simp [w,Real.zero_rpow (by norm_num : (1/3:ℝ)≠0)]
    have hnear := (isOpen_lt hw continuous_const).mem_nhds (show w p<ε from hw0 ▸ hε)
    have hnear' : ∀ᶠ q : Slab in 𝓝 p, dist (p:Point) q.val<p.val 3/2 :=
      (isOpen_lt (continuous_const.dist continuous_subtype_val) continuous_const).mem_nhds
        (show dist (p:Point) p.val < p.val 3/2 by rw [dist_self]; exact half_pos p.property.1)
    filter_upwards [hnear,hnear'] with q hq hd n
    apply lt_of_le_of_lt ((dist_pi_le_iff (show 0≤w q from mul_nonneg (mul_nonneg (by norm_num) hM) (Real.rpow_nonneg (div_nonneg dist_nonneg p.property.1.le) _))).mpr ?_) hq
    intro j
    rw [dist_eq_norm]
    exact Input3PeriodicHolder.global_increment (hc n j) (hp n j) hM (hb n j) p.property q.property hd.le
  have hsup (n : ℕ) (p : Slab) : ‖a n p‖≤M := by
    apply (pi_norm_le_iff_of_nonneg hM).mpr
    intro j
    exact KWFprimeBoxSlab265.boxToSlab_holds _ M (hc n j) (hp n j) (hb n j).1 _ p.property
  exact locally_uniform_subsequence a he M hsup

end Input3FiniteForcing
