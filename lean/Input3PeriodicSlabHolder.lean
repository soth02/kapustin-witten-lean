import Input3PeriodicAxisHolder

open KWTargetPerturbation Set
open Input3PhysicalKernel (pt pt_height pt_slab)
open Input3OriginalProjectors (band)
open Input3FiniteChart (Space)
open KWFmu370 (St)
set_option autoImplicit false
noncomputable section
namespace Input3PeriodicHolder

theorem global_increment {U : Point → St} (hc : ContinuousOn U KWMW272.Slab)
    (hp : KWGraph545.PeriodicInterior 0 U) {C : ℝ} (hC : 0≤C) (h : KWFprime255.RhoBound C U)
    {p q : Point} (hs : p∈KWMW272.Slab) (ht : q∈KWMW272.Slab) (hd : dist p q≤p 3/2) :
    ‖U p-U q‖ ≤ 7*C*(dist p q/p 3)^(1/3:ℝ) := by
  let x := horiz p
  let z := horiz q
  let s := p 3
  let d := dist p q
  let E := C*(d/s)^(1/3:ℝ)
  let a (j : Fin 3) := z j-x j
  let g (w : Space) := U (pt w s)
  have hj (j : Fin 3) : |a j|≤d := by
    change |q j.castSucc -p j.castSucc|≤dist p q
    rw [abs_sub_comm]
    exact dist_le_pi_dist p q j.castSucc
  have mon (r : ℝ) (hr : 0≤r) (hrd : r≤d) :
      C*(r/s)^(1/3:ℝ)≤E := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
        (div_nonneg hr hs.1.le) (div_le_div_of_nonneg_right hrd hs.1.le) (by norm_num)) hC
  have step (w : Space) (j : Fin 3) : ‖g w-g (w+Pi.single j (a j))‖≤2*E := by
    rw [norm_sub_rev]
    exact (horizontal_increment hc hp hC h w hs j (a j) ((hj j).trans hd)).trans
      ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left (mon _ (abs_nonneg _) (hj j)) (by norm_num)))
  let u := x+Pi.single (0:Fin 3) (a 0)
  let v := u+Pi.single (1:Fin 3) (a 1)
  have endpt : v+Pi.single (2:Fin 3) (a 2)=z := by
    funext j
    fin_cases j <;> simp [v,u,a,Pi.single_apply]
  have hb0 : ‖g x-g u‖≤2*E := step x 0
  have hb1 : ‖g u-g v‖≤2*E := step u 1
  have hb2 : ‖g v-g z‖≤2*E := (endpt ▸ step v 2)
  have hzs : |s-q 3|≤d := dist_le_pi_dist p q 3
  have hb3 : ‖g z-U q‖≤E := by
    have hh := (vertical_increment hc hp hC h z hs ht (hzs.trans hd)).trans (mon _ (abs_nonneg _) hzs)
    simpa only [z,pt_horiz] using hh
  have h1 := norm_sub_le_norm_sub_add_norm_sub (g x) (g u) (U q)
  have h2 := norm_sub_le_norm_sub_add_norm_sub (g u) (g v) (U q)
  have h3 := norm_sub_le_norm_sub_add_norm_sub (g v) (g z) (U q)
  have hg : g x=U p := congrArg U (pt_horiz p)
  rw [←hg,mul_assoc]
  change ‖g x-U q‖≤7*E
  linarith only [h1,h2,h3,hb0,hb1,hb2,hb3]

end Input3PeriodicHolder
