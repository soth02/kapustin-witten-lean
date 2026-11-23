import Input3InteriorRapidDecay
import Input3InteriorWaveJet
open Set Filter KWTargetPerturbation KWMW268 KWMW272 KWGraph545 KWFmu370 Input3AllPeriod Input3SeparatedKernel
open CubeOrthogonality1160 (phase)
open Input3PhysicalKernel (pt pt_height)
open Input3OriginalProjectors (slice_cont band)
open Input3AllPeriodSeparation (profile coefficient periodic_slice cube_reconstruction)
open Input3SourceModes (coord)
set_option autoImplicit false
noncomputable section
namespace Input3InteriorSmooth

theorem conjugate_negative (k : ℕ) (n : Lattice) (x : Input3AllPeriod.Space) :
    (starRingEnd ℂ) (phase (a k) (-n) x)=phase (a k) n x := by
  rw [phase,phase,←Complex.exp_conj]
  congr 1
  simp only [map_mul,Complex.conj_I,map_sum,Complex.conj_ofReal,Pi.neg_apply,Int.cast_neg,mul_neg,neg_div,
    Complex.ofReal_neg,neg_mul,Finset.sum_neg_distrib,neg_neg,map_neg]

theorem point_read (p : Point) : pt (horizontal p) (p 3)=p := by
  funext l
  exact Fin.lastCases (by rfl) (fun i => by simp [pt,horizontal,Fin.snoc_castSucc]) l

theorem coordinate_sum {k : ℕ} {U : Point→St} (hU : ContinuousOn U Slab) (hp : PeriodicInterior k U)
    {p : Point} (hy : p 3∈band) {H : Lattice→ℝ} (hs : Summable H) (hh : ∀ n, ‖profile k U (p 3) n‖≤H n)
    (l : Fin 24) : HasSum (fun n => term k n (fun y => profile k U y n) p l) (coord l (U p)) := by
  let x := horizontal p
  let y := p 3
  let f := fun r => coord l (U (pt r y))
  let b := coefficient (a k) f
  have ha : Summable (fun n => b (-n)) := Summable.of_norm_bounded H hs (fun n =>
    (norm_le_pi_norm (profile k U y n) l).trans (hh n))
  have HR := cube_reconstruction (a_pos k) f ((coord l).continuous.comp (slice_cont U hU hy))
    (periodic_slice hp hy l) (((Equiv.neg Lattice).summable_iff (f:=b)).mp ha) x
  let T := fun n => b n*(starRingEnd ℂ) (phase (a k) n x)
  have eq := ((Equiv.neg Lattice).hasSum_iff (f:=T)).mpr HR
  rw [show coord l (U p)=f x from congrArg (fun z => coord l (U z)) (point_read p).symm]
  apply eq.congr_fun
  intro n
  change Complex.exp (angle k n p)*profile k U y n l=b (-n)*(starRingEnd ℂ) (phase (a k) (-n) x)
  rw [conjugate_negative,←phase_angle];exact mul_comm .. 

theorem read_realize (v : Vec) (l : Fin 24) : KWXprimeU0.flat (realize v) l=(v l).re := by
  change KWXprimeU0.flat (KWXprimeU0.flat.symm (fun j => (v j).re)) l=_
  rw [KWXprimeU0.flat.apply_symm_apply]

theorem reconstruct {k : ℕ} {U : Point→St} (hU : ContinuousOn U Slab) (hp : PeriodicInterior k U)
    {p : Point} (hy : p 3∈band) {H : Lattice→ℝ} (hs : Summable H) (hh : ∀ n, ‖profile k U (p 3) n‖≤H n) :
    realize (∑' n, term k n (fun y => profile k U y n) p)=U p := by
  let w (n : Lattice) := term k n (fun z => profile k U z n) p
  have he : HasSum w (fun l => coord l (U p)) := by
    apply tendsto_pi_nhds.mpr
    intro l
    have h := coordinate_sum (k:=k) (p:=p) (U:=U) hU hp hy hs hh l
    change Tendsto (fun s : Finset Lattice => ∑ n ∈ s,w n l) Filter.atTop (nhds (coord l (U p))) at h
    simpa only [Finset.sum_apply] using h
  change realize (∑' n,w n)=U p
  rw [he.tsum_eq]
  apply KWXprimeU0.flat.injective
  funext l
  rw [read_realize];rfl

end Input3InteriorSmooth
