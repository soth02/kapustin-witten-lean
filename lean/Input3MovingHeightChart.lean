import Input3MovingNormalContinuity

open KWTargetPerturbation Input3PhysicalKernel Input3NearSlope Input3Shell Input3N2
open Input3SeparatedKernel Input3SourceBand Set
set_option autoImplicit false
noncomputable section
namespace Input3MovingNormal

theorem radial_joint : Continuous (fun q : Point×Point => rT q.1 q.2) := by
  have e : (fun q : Point×Point => rT q.1 q.2) = fun q => rT 0 (q.2-q.1) := by
    funext q
    simp [rT,neg_sub]
  rw [e];exact (Input3FarCutoff.continuous_radius 0).comp (continuous_snd.sub continuous_fst)

theorem pt_radius (x : Tangent) (u v : ℝ) : rT (pt x u) (pt x v)=|u-v| := by
  have z : toIocMod (by norm_num : (0:ℝ)<6) (-3) 0 = 0 := (toIocMod_eq_self _).mpr (by norm_num)
  simp only [rT,pt_height,show ∀ (j : Fin 3) (h : ℝ), pt x h j.castSucc=x j from fun j h => Fin.snoc_castSucc ..,sub_self,z,abs_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,Finset.sum_const_zero,zero_add,Real.sqrt_sq_eq_abs]

theorem at_height {x : Tangent} {y : ℝ} {q : Point} (hy : 0<y) (hy4 : y<4)
    (hq : q∈KWMW272.Slab) (hne : y≠q 3) (i : Fin 5) :
    HasDerivAt (fun t => physical i (pt x t) q) (heightD i (pt x y) q) y := by
  let p := pt x y
  have hp : p∈KWMW272.Slab := (pt_slab ..).mpr ⟨hy,hy4⟩
  have hd := update_derivative (F:=fun z => physical i z q) (p:=p) (j:=3)
    (height_derivative i hp hq (by simpa only [p,pt_height] using hne))
  have e (t : ℝ) : Function.update p 3 t=pt x t := by
    funext j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · change Function.update p 3 t 3=pt x t 3;simp [pt_height]
    · rw [Function.update_of_ne (show k.castSucc ≠ (3:Fin 4) from Fin.castSucc_ne_last k)]
      change pt x y k.castSucc = pt x t k.castSucc
      simp only [pt,Fin.snoc_castSucc]
  simpa only [p,pt_height,e] using hd

theorem chart_maps (x : Tangent) (s : ℝ) :
    Continuous (fun v : ℝ×Tangent => (pt x v.1,pt v.2 s)) :=
  (continuous_pt.comp (continuous_fst.prodMk continuous_const)).prodMk
    (continuous_pt.comp (continuous_const.prodMk continuous_snd))

theorem chart_phys {x : Tangent} {s : ℝ} (i : Fin 5) {u : ℝ×Tangent} (hy : 0<u.1)
    (hy4 : u.1<4) (hs : 0<s) (hs4 : s<4) (hn : u.1≠s) :
    ContinuousAt (fun v : ℝ×Tangent => physical i (pt x v.1) (pt v.2 s)) u := by
  have guard := Input3MovingOperators.slice_guard (p:=pt x u.1) ((pt_slab ..).mpr ⟨hy,hy4⟩) hs hs4
    (by simpa only [pt_height] using hn) u.2
  exact ((Input3PhysicalKernel.continuousOn i).continuousAt (guard_open.mem_nhds guard)).comp (chart_maps x s).continuousAt

theorem chart_major {x : Tangent} {s : ℝ} {u : ℝ×Tangent} (hy : 0<u.1)
    (hy4 : u.1<4) (hs : 0<s) (hs4 : s<4) (hn : u.1≠s) :
    ContinuousAt (fun v : ℝ×Tangent => major (pt x v.1) (pt v.2 s)) u := by
  have m (j : Fin 3) : ContinuousAt (fun v : ℝ×Tangent => mag j (pt x v.1) (pt v.2 s)) u :=
    (joint_freq 0 j hy hy4 hs hs4 hn).norm.add (joint_freq 4 j hy hy4 hs hs4 hn).norm
  exact ((continuous_fst.continuousAt.inv₀ hy.ne').mul (chart_phys 4 hy hy4 hs hs4 hn).norm).add
    (((m 0).add (m 1)).add (m 2))

theorem chart_D {x : Tangent} {s : ℝ} {u : ℝ×Tangent} (i : Fin 5) (hy : 0<u.1)
    (hy4 : u.1<4) (hs : 0<s) (hs4 : s<4) (hn : u.1≠s) :
    ContinuousAt (fun v : ℝ×Tangent => heightD i (pt x v.1) (pt v.2 s)) u := by
  have V : ContinuousAt (fun v : ℝ×Tangent => valueD (pt x v.1) (pt v.2 s)) u :=
    (continuous_fst.continuousAt.inv₀ hy.ne').smul (chart_phys 4 hy hy4 hs hs4 hn)
  have T (j : Fin 3) : ContinuousAt (fun v : ℝ×Tangent => tang j (pt x v.1) (pt v.2 s)) u :=
    (joint_freq 0 j hy hy4 hs hs4 hn).add (joint_freq 4 j hy hy4 hs hs4 hn)
  let post := fun L : Op => ContinuousLinearMap.compL ℝ KWFmu370.St KWFmu370.St KWFmu370.St L
  have J (j : Fin 3) := (post (opJ j)).continuous.continuousAt.comp (T j)
  fin_cases i
  · exact V
  · exact T 0
  · exact T 1
  · exact T 2
  · exact ((post opA).continuous.continuousAt.comp V).sub (((J 0).add (J 1)).add (J 2))

end Input3MovingNormal
