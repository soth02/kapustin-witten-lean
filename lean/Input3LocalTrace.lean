import Input3PeriodicAxisHolder
import Input3PairedProfile
import X3bTrace361

open Set Filter KWTargetPerturbation KWXprimeU1
open Input3PhysicalKernel (pt pt_slab)
open Input3OriginalProjectors (band)
open KWFmu370 (St)
open KWXprimeX3b361 (projected)
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Input3FiniteForcing

theorem uniform_face {u : Point → St} (hc : ContinuousOn u KWMW272.Slab)
    (hp : KWGraph545.PeriodicInterior 0 u) {M : ℝ} (hM : 0≤M)
    (hb : KWFprime255.RhoBound M u) (htr : TraceBC u) (x : Fin 3 → ℝ)
    {s : ℝ} (hs : s∈Ioo (3:ℝ) 4) :
    ‖projected (u (pt x s))‖ ≤ ‖projected‖*(M*((4-s)/s)^(1/3:ℝ)) := by
  have hs0 : 0<s := by linarith [hs.1]
  have ht := htr x
  rw [nhdsWithin_Ioo_eq_nhdsLT (by norm_num : (0:ℝ)<4)] at ht
  have hh : Tendsto (fun t => projected (u (pt x s))-projected (u (pt x t))) (𝓝[<] 4)
      (𝓝 (projected (u (pt x s)))) := by
    simpa only [Input3PairedImage.atHeight_eq,KWXprimeX3b361.projected_apply,sub_zero] using
      (ht.const_sub (projected (u (pt x s))))
  apply le_of_tendsto hh.norm
  filter_upwards [Ioo_mem_nhdsLT hs.2] with t ht
  have ht0 : 0<t := hs0.trans ht.1
  have hd : |s-t|≤4-s := by rw [abs_of_neg (sub_neg.mpr ht.1)]; linarith [ht.2]
  have hdist : |s-t|≤s/2 := hd.trans (by linarith [hs.1])
  have h1 := Input3PeriodicHolder.vertical_increment hc hp hM hb x ⟨hs0,hs.2⟩ ⟨ht0,ht.2⟩ hdist
  rw [←map_sub]
  exact (projected.le_opNorm _).trans (mul_le_mul_of_nonneg_left (h1.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_nonneg (abs_nonneg _) hs0.le)
      (div_le_div_of_nonneg_right hd hs0.le) (by norm_num)) hM)) (norm_nonneg projected))

theorem trace_of_pointwise {u : ℕ → Point → St} {U : Point → St} {M : ℝ} (hM : 0≤M)
    (hc : ∀ n, ContinuousOn (u n) KWMW272.Slab) (hp : ∀ n, KWGraph545.PeriodicInterior 0 (u n))
    (hb : ∀ n, KWFprime255.RhoBound M (u n)) (htr : ∀ n, TraceBC (u n))
    (hlim : ∀ p∈KWMW272.Slab, Tendsto (fun n => u n p) atTop (𝓝 (U p))) : TraceBC U := by
  intro x
  rw [nhdsWithin_Ioo_eq_nhdsLT (by norm_num : (0:ℝ)<4)]
  have bound (s : ℝ) (hs : s∈Ioo (3:ℝ) 4) :
      ‖projected (U (pt x s))‖ ≤ ‖projected‖*(M*((4-s)/s)^(1/3:ℝ)) := by
    have hs' : s∈band := ⟨by linarith [hs.1],hs.2⟩
    apply le_of_tendsto' (projected.continuous.continuousAt.tendsto.comp
      (hlim _ ((pt_slab x s).2 hs'))).norm
    exact fun n => uniform_face (hc n) (hp n) hM (hb n) (htr n) x hs
  have lim : Tendsto (fun s : ℝ => ‖projected‖*(M*((4-s)/s)^(1/3:ℝ))) (𝓝[<] 4) (𝓝 0) := by
    have hc' : ContinuousAt (fun s : ℝ => ‖projected‖*(M*((4-s)/s)^(1/3:ℝ))) 4 :=
      continuousAt_const.mul (continuousAt_const.mul ((Real.continuous_rpow_const (by norm_num : 0≤(1/3:ℝ))).continuousAt.comp
        ((continuousAt_const.sub continuousAt_id).div continuousAt_id (by norm_num))))
    simpa using hc'.tendsto.mono_left nhdsWithin_le_nhds
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ lim
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (3:ℝ)<4)] with s hs
  simpa only [Input3PairedImage.atHeight_eq,KWXprimeX3b361.projected_apply] using bound s hs

end Input3FiniteForcing
