import Input3HorizontalCutoff
open Set Filter KWTargetPerturbation KWMW268 KWMW272 KWGraph545 KWFmu370
open KWXprimeU1 (atHeight atHeight_y atHeight_tangential TraceBC)
open HordCompactLocalIntegrability843 (tau tau_three tau_castSucc indexBox)
open HordSmoothLatticePeriodization109 (tau_add coord_le_of_mem_ball)
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Input3Localization

def InteriorSupport (W : Point → St) := ∀ (q : Point) (j : Fin 3), 5/2≤|q j.castSucc| → W q=0

noncomputable def tile (W : Point → St) (p : Point) : St := ∑ᶠ m : Fin 3 → ℤ, W (p+tau 0 m)

theorem tile_finite {W : Point → St} (h : InteriorSupport W) {p : Point} {R : ℝ}
    (hp : ∀ j : Fin 3, |p j.castSucc|≤R) :
    tile W p=∑ m∈indexBox (⌈(5/2+R)/(2*a 0)⌉₊), W (p+tau 0 m) := by
  apply finsum_eq_sum_of_support_subset
  intro m hm
  rw [Finset.mem_coe,indexBox,Fintype.mem_piFinset]
  intro j
  apply HordCompactLatticeSupport109.coord_index_bound 0 (m j) _ (hp j)
  by_contra! hbad
  apply (Function.mem_support.mp hm)
  apply h _ j
  simpa only [Pi.add_apply,tau_castSucc] using hbad.le

theorem tile_chart {W : Point → St} (h : InteriorSupport W) : EqOn (tile W) W (Q0box 0) := by
  intro p hp
  have hz : tau 0 0=0 := by funext i;unfold tau;split <;> simp
  have H (m : Fin 3 → ℤ) (hm : m≠0) : W (p+tau 0 m)=0 := by
    obtain ⟨j,hj⟩ : ∃ j, m j≠0 := by
      by_contra! e;exact hm (funext e)
    apply h _ j
    rw [Pi.add_apply,tau_castSucc]
    have hx := hp.1 j
    norm_num [a] at hx ⊢
    rcases lt_or_gt_of_ne hj with hl|hl
    · have hi : (m j:ℝ) ≤ -1 := by exact_mod_cast (show m j≤ -1 by omega)
      rw [le_abs];right;linarith
    · have hi : (1:ℝ)≤m j := by exact_mod_cast (show 1≤m j by omega)
      rw [le_abs];left;linarith
  change (∑ᶠ m : Fin 3 → ℤ, W (p+tau 0 m))=_
  rw [finsum_eq_single _ 0 H,hz,add_zero]

theorem tile_per (W : Point → St) : PeriodicInterior 0 (tile W) := by
  intro p _ i
  let n : Fin 3 → ℤ := Pi.single i 1
  have he : tau 0 n=(Pi.single i.castSucc (2*a 0):Point) := by
    ext l
    refine Fin.lastCases ?_ (fun j => ?_) l
    · change tau 0 n 3=_
      rw [tau_three,Pi.single_eq_of_ne (Fin.castSucc_ne_last i).symm]
    · rw [tau_castSucc];by_cases e : i=j
      · subst j;simp [n]
      · simp [n,Pi.single_apply,e]
  change tile W (p+_)=_
  rw [←he]
  have h := finsum_comp_equiv (Equiv.addRight n) (f:=fun m : Fin 3 → ℤ => W (p+tau 0 m))
  unfold tile
  apply Eq.trans _ h
  apply finsum_congr
  intro m
  simp only [Equiv.coe_addRight,tau_add]
  congr 1;abel

theorem tile_smooth {W : Point → St} (hs : InteriorSupport W) (h : ContDiffOn ℝ 1 W Slab) :
    ContDiffOn ℝ 1 (tile W) Slab := by
  intro p hp
  let M := ⌈(5/2+(‖p‖+1))/(2*a 0)⌉₊
  have he : tile W =ᶠ[𝓝 p] fun q => ∑ m∈indexBox M, W (q+tau 0 m) := by
    filter_upwards [Metric.ball_mem_nhds p zero_lt_one] with q hq
    exact tile_finite hs (coord_le_of_mem_ball hq)
  apply ContDiffAt.contDiffWithinAt
  apply ContDiffAt.congr_of_eventuallyEq _ he
  apply ContDiffAt.sum
  intro m _
  exact (h.contDiffAt (Slab_open.mem_nhds (shift_slab (tau_three 0 m) hp))).comp p (contDiffAt_id.add contDiffAt_const)

theorem atHeight_translate (x : Fin 3 → ℝ) (y : ℝ) (v : Point) (hv : v 3=0) :
    atHeight x y+v=atHeight (fun j => x j+v j.castSucc) y := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change y+v 3=y;rw [hv,add_zero]
  · simp only [Pi.add_apply,atHeight_tangential]

theorem tile_trace {W : Point → St} (hs : InteriorSupport W) (ht : TraceBC W) : TraceBC (tile W) := by
  intro x
  let M := ⌈(5/2+‖x‖)/(2*a 0)⌉₊
  have he (y : ℝ) : KWXprimeU0.PiPlus (tile W (atHeight x y))=
      ∑ m∈indexBox M, KWXprimeU0.PiPlus (W (atHeight (fun j => x j+tau 0 m j.castSucc) y)) := by
    rw [tile_finite hs (R:=‖x‖) (fun j => by rw [atHeight_tangential];exact norm_le_pi_norm x j),map_sum]
    apply Finset.sum_congr rfl
    intro m _;rw [atHeight_translate x y _ (tau_three 0 m)]
  simp_rw [he]
  simpa only [Finset.sum_const_zero] using tendsto_finset_sum (indexBox M)
    (fun m _ => ht (fun j => x j+tau 0 m j.castSucc))

end Input3Localization
