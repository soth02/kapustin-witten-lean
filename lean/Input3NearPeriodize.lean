import Input3PeriodLift
open Set Filter KWTargetPerturbation KWMW268 KWMW272 KWSeam449 Input3Period
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Input3NearSource

abbrev Index := Fin 3 → ℤ

noncomputable def center (p : Point) : Index := fun j => -⌊(p j.castSucc+3)/6⌋

theorem shift_coord (z : Index) (p : Point) (j : Fin 3) :
    shift 0 z p j.castSucc = p j.castSucc + 6*(z j:ℝ) := by
  simp only [shift,show j.castSucc.val<3 from j.isLt,dif_pos]
  norm_num [a]

theorem center_range (p : Point) (j : Fin 3) :
    shift 0 (center p) p j.castSucc ∈ Ico (-3:ℝ) 3 := by
  rw [shift_coord];simp only [center,Int.cast_neg]
  constructor <;> linarith [Int.floor_le ((p j.castSucc+3)/6),Int.lt_floor_add_one ((p j.castSucc+3)/6)]

theorem chart_center (p : Point) (hy : p 3 ∈ Icc (0:ℝ) 4) :
    chart 0 (proj 0 p hy) = shift 0 (center p) p := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change chart 0 _ 3 = shift 0 _ p 3
    rw [chart_height,shift_height];rfl
  · let b := shift 0 (center p) p j.castSucc
    have hc : ((b:ℝ):AddCircle (2*a 0))=(p j.castSucc:AddCircle (2*a 0)) := by
      dsimp only [b];rw [shift_coord]
      simpa only [show 2*a 0=(6:ℝ) by norm_num [a]] using circle_shift (2*a 0) (p j.castSucc) (center p j)
    have hmem : b∈Ico (-a 0) (-a 0+2*a 0) := by
      convert center_range p j using 1
      norm_num [a]
    simp only [chart,show j.castSucc.val<3 from j.isLt,dif_pos,proj]
    change ((AddCircle.equivIco (2*a 0) (-a 0) ((p j.castSucc:ℝ):AddCircle (2*a 0))):ℝ)=b
    rw [←hc,KWMW268N.equivIco_coe 0 hmem]

theorem only_center {p : Point} {z : Index} (h : shift 0 z p ∈ Q0box 0) : z=center p := by
  funext j
  have h1 := h.1 j
  have h2 := center_range p j
  rw [shift_coord] at h1 h2
  norm_num [a] at h1
  have hlo : ((z j:ℤ):ℝ)-(center p j:ℝ)<1 := by linarith [h2.1,h2.2]
  have hhi : ((center p j:ℤ):ℝ)-(z j:ℝ)<1 := by linarith [h2.1,h2.2]
  have h3 : z j-center p j<1 := by exact_mod_cast hlo
  have h4 : center p j-z j<1 := by exact_mod_cast hhi
  omega

theorem shift_cont (z : Index) : Continuous (shift 0 z) := by
  apply continuous_pi
  intro i
  unfold shift
  split <;> fun_prop

/-- Near any fixed lift only finitely many copies of the open physical box can contribute. -/
theorem local_indices (p : Point) :
    ∃ T : Finset Index, ∀ q : Point, dist q p<1 → ∀ z : Index, shift 0 z q∈Q0box 0 → z∈T := by
  classical
  obtain ⟨N,hN⟩ := exists_nat_gt (‖p‖+8)
  let S := Set.univ.pi (fun _ : Fin 3 => Set.Icc (-(N:ℤ)) (N:ℤ))
  have hS : S.Finite := Set.Finite.pi fun j => Set.finite_Icc ..
  refine ⟨hS.toFinset,?_⟩
  intro q hq z hz
  have hn := norm_sub_norm_le q p
  have hd : ‖q-p‖<1 := hq
  have H (j : Fin 3) := norm_le_pi_norm q j.castSucc
  apply hS.mem_toFinset.mpr
  have hz' (j : Fin 3) : -(N:ℤ)≤z j ∧ z j≤(N:ℤ) := by
    have hj := hz.1 j
    rw [shift_coord] at hj
    norm_num [a] at hj
    have hqj : |q j.castSucc|≤‖q‖ := H j
    obtain ⟨hm,hp⟩ := abs_le.mp hqj
    constructor
    · have : -(N:ℝ)≤(z j:ℝ) := by linarith [hj.1,hj.2,norm_nonneg p]
      exact_mod_cast this
    · have : (z j:ℝ)≤(N:ℝ) := by linarith [hj.1,hj.2,norm_nonneg p]
      exact_mod_cast this
  exact fun j _ => hz' j

/-- A chart field which is continuous after zero extension to the physical slab
has a continuous periodic lift through every horizontal cut. -/
theorem centered_continuous {F : Point → KWFmu370.St} (hc : ContinuousOn F Slab)
    (hz : ∀ p∈Slab, p∉Q0box 0 → F p=0) :
    ContinuousOn (fun p => F (shift 0 (center p) p)) Slab := by
  classical
  intro p hp
  obtain ⟨T,hT⟩ := local_indices p
  have H (z : Index) : ContinuousAt (fun q => F (shift 0 z q)) p := by
    have hs : shift 0 z p ∈ Slab := by change 0<_ ∧ _<4;rw [shift_height];exact hp
    exact ((hc _ hs).continuousAt (Slab_open.mem_nhds hs)).comp (shift_cont z).continuousAt
  have hsum (S : Finset Index) : ContinuousAt (fun q => ∑ z∈S, F (shift 0 z q)) p := by
    induction S using Finset.induction_on with
    | empty => simpa using (continuousAt_const : ContinuousAt (fun _ : Point => (0 : KWFmu370.St)) p)
    | insert z S he hi => simpa only [Finset.sum_insert he] using (H z).add hi
  apply ContinuousAt.continuousWithinAt
  apply (hsum T).congr_of_eventuallyEq
  filter_upwards [Slab_open.mem_nhds hp,Metric.ball_mem_nhds p (by norm_num : (0:ℝ)<1)] with q hq hd
  symm
  apply Finset.sum_eq_single (center q)
  · intro z _ h
    apply hz _ (by change 0<_ ∧ _<4;rw [shift_height];exact hq)
    exact fun hs => h (only_center hs)
  · intro h
    apply hz _ (by change 0<_ ∧ _<4;rw [shift_height];exact hq)
    exact fun hs => h (hT q hd _ hs)

end Input3NearSource
