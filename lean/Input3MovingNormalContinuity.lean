import Input3MovingNormalRows
import Input3SeparatedTest

open KWTargetPerturbation Input3PhysicalKernel Input3NearSlope Input3Shell
open Input3SeparatedKernel Input3SourceBand Input3SeparatedTest
open Set Filter GmOffDiagOverlap159 GmOffDiagSym159
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Input3MovingNormal

theorem freq_band (i : Fin 5) (j : Fin 3) (k l : Fin 24) {c g : ℝ} (hc : 0<c)
    (hg : 0<g) (hg4 : g≤4) : ContinuousOn (fun q : Variables => freqEntry i j q.1.1 q.1.2 q.2 k l) (region c g) := by
  obtain ⟨A,hA,h⟩ := weighted_envelope
  obtain ⟨_,_,H⟩ := Input3UniformCollarSums.mass
  let K := A*g⁻¹*(1+4*4/g)
  let w (n : Lattice) := K*Real.exp (-(lam n*g)/4)
  have hw : Summable w := (H g hg hg4).1.mul_left K
  let T (n : Lattice) (q : Variables) := (1/216:ℂ)*(ephase q.2 n*(xiFactor j n*Input3SeparatedKernel.coeff i q.1.1 q.1.2 n k l))
  have cont (n : Lattice) : ContinuousOn (T n) (region c g) := by
    have m := (coeff_continuous i n hc hg).comp continuous_fst.continuousOn
      (show MapsTo Prod.fst (region c g) (band c g) from fun q hq => hq.1)
    exact continuousOn_const.mul (((GmParamFourier251.continuous_ephase251 n).comp continuous_snd).continuousOn.mul
      (continuousOn_const.mul ((continuous_apply l).comp_continuousOn ((continuous_apply k).comp_continuousOn m))))
  have dom (n : Lattice) (q : Variables) (hq : q∈region c g) : ‖T n q‖≤w n := by
    obtain ⟨hy,hy4,hs,hs4,_⟩ := separated hc hg hq.1
    apply (entry_majorant i j q.1.1 q.1.2 q.2 k l n).trans
    apply (h i j _ _ g hy hy4.le hs hs4.le hg hq.1.2.2.2.2 n).trans
    dsimp [w,K];gcongr
  exact continuousOn_tsum cont hw dom

theorem freq_cont_at (i : Fin 5) (j : Fin 3) (k l : Fin 24) (q : Variables)
    (hy : 0<q.1.1) (hy4 : q.1.1<4) (hs : 0<q.1.2) (hs4 : q.1.2<4) (hn : q.1.1≠q.1.2) :
    ContinuousAt (fun u : Variables => freqEntry i j u.1.1 u.1.2 u.2 k l) q := by
  let c := min (min q.1.1 (4-q.1.1)) (min q.1.2 (4-q.1.2))/2
  let g := |q.1.1-q.1.2|/2
  have hm : 0<min (min q.1.1 (4-q.1.1)) (min q.1.2 (4-q.1.2)) := lt_min (lt_min hy (by linarith)) (lt_min hs (by linarith))
  have hd : 0 < |q.1.1-q.1.2| := abs_pos.mpr (sub_ne_zero.mpr hn)
  have hc : 0<c := half_pos hm
  have hg : 0<g := half_pos hd
  have hg4 : g≤4 := by have h : |q.1.1-q.1.2|≤4 := abs_le.mpr ⟨by linarith,by linarith⟩; dsimp [g];linarith
  have ha (x : ℝ) (hx : min (min q.1.1 (4-q.1.1)) (min q.1.2 (4-q.1.2))≤x) : c<x :=
    (half_lt_self hm).trans_le hx
  have yc := ha _ ((min_le_left ..).trans (min_le_left ..))
  have cy := ha _ ((min_le_left ..).trans (min_le_right ..))
  have sc := ha _ ((min_le_right ..).trans (min_le_left ..))
  have cs := ha _ ((min_le_right ..).trans (min_le_right ..))
  have ycont : Continuous (fun u : Variables => u.1.1) := continuous_fst.comp continuous_fst
  have scont : Continuous (fun u : Variables => u.1.2) := continuous_snd.comp continuous_fst
  apply (freq_band i j k l hc hg hg4).continuousAt
  have nhy := ycont.continuousAt (isOpen_Ioo.mem_nhds (show q.1.1 ∈ Ioo c (4-c) from ⟨yc,by linarith⟩))
  have nhs := scont.continuousAt (isOpen_Ioo.mem_nhds (show q.1.2 ∈ Ioo c (4-c) from ⟨sc,by linarith⟩))
  have nhd := (ycont.sub scont).abs.continuousAt (Ioi_mem_nhds (show g < |q.1.1-q.1.2| from half_lt_self hd))
  filter_upwards [nhy,nhs,nhd] with t h1 h2 h3
  exact ⟨⟨h1.1.le,h1.2.le,h2.1.le,h2.2.le,le_of_lt h3⟩,mem_univ _⟩

theorem joint_freq {x : Tangent} {s : ℝ} (i : Fin 5) (j : Fin 3) {u : ℝ×Tangent}
    (hy : 0<u.1) (hy4 : u.1<4) (hs : 0<s) (hs4 : s<4) (hn : u.1≠s) :
    ContinuousAt (fun v : ℝ×Tangent => freqOp i j (pt x v.1) (pt v.2 s)) u := by
  let L : Matrix (Fin 24) (Fin 24) ℝ →L[ℝ] Op := LinearMap.toContinuousLinearMap GmLiftAssy269.liftL269
  let f := fun v : ℝ×Tangent => ((v.1,s),x-v.2)
  have hf : Continuous f := (continuous_fst.prodMk continuous_const).prodMk (continuous_const.sub continuous_snd)
  change ContinuousAt (fun v : ℝ×Tangent => L (fun k l => (freqEntry i j v.1 s (x-v.2) k l).re)) u
  apply L.continuous.continuousAt.comp
  apply continuousAt_pi.mpr
  intro k
  apply continuousAt_pi.mpr
  intro l
  exact Complex.continuous_re.continuousAt.comp ((freq_cont_at i j k l (f u) hy hy4 hs hs4 hn).comp hf.continuousAt)

end Input3MovingNormal
