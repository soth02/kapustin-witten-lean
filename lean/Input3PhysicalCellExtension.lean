import Input3LocalPeriodization
open Set Filter KWTargetPerturbation KWMW268 KWMW272 KWGraph545 KWFmu370
open HordCompactLocalIntegrability843 (tau tau_three tau_castSucc indexBox)
open HordSmoothLatticePeriodization109 (tau_add coord_le_of_mem_ball)
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Input3LocalGreen

def CellSupport (k : ℕ) (U : Point→St) := ∀ p∈Slab, p∉Q0box k → U p=0

def tile (k : ℕ) (U : Point→St) (p : Point) : St := ∑ᶠ m : Fin 3 → ℤ, U (p+tau k m)

theorem shift_mem (k : ℕ) (m : Fin 3→ℤ) {p : Point} (hp : p∈Slab) : p+tau k m∈Slab := by
  simpa only [Slab,mem_setOf_eq,Pi.add_apply,tau_three,add_zero] using hp

theorem finite_tile {k : ℕ} {U : Point→St} (h : CellSupport k U) {p : Point} (hS : p∈Slab)
    {R : ℝ} (hp : ∀ j : Fin 3, |p j.castSucc|≤R) :
    tile k U p=∑ m∈indexBox (⌈(a k+R)/(2*a k)⌉₊), U (p+tau k m) := by
  apply finsum_eq_sum_of_support_subset
  intro m hm
  rw [Finset.mem_coe,indexBox,Fintype.mem_piFinset]
  intro j
  apply HordCompactLatticeSupport109.coord_index_bound k (m j) _ (hp j)
  by_contra! hx
  apply Function.mem_support.mp hm
  apply h _ (shift_mem k m hS)
  intro hq
  have hh := abs_lt.mpr (hq.1 j)
  simp only [Pi.add_apply,tau_castSucc] at hh
  linarith

theorem tile_eq {k : ℕ} {U : Point→St} (h : CellSupport k U) : EqOn (tile k U) U (Q0box k) := by
  intro p hp
  have hz : tau k 0=0 := by funext i;unfold tau;split <;> simp
  have H (m : Fin 3 → ℤ) (hm : m≠0) : U (p+tau k m)=0 := by
    obtain ⟨j,hj⟩ : ∃ j, m j≠0 := by by_contra! e;exact hm (funext e)
    apply h _ (shift_mem k m hp.2)
    intro hx
    have hq := hx.1 j
    have hp' := hp.1 j
    rw [Pi.add_apply,tau_castSucc] at hq
    rcases lt_or_gt_of_ne hj with hl|hl
    · have hi : (m j:ℝ) ≤ -1 := by exact_mod_cast (show m j≤ -1 by omega)
      nlinarith [mul_le_mul_of_nonneg_left hi (a_pos k).le]
    · have hi : 1≤(m j:ℝ) := by exact_mod_cast (show 1≤m j by omega)
      nlinarith [mul_le_mul_of_nonneg_left hi (a_pos k).le]
  change (∑ᶠ m : Fin 3 → ℤ, U (p+tau k m))=_
  rw [finsum_eq_single _ 0 H,hz,add_zero]

theorem tile_per (k : ℕ) (U : Point→St) : PeriodicInterior k (tile k U) := by
  intro p _ i
  let n : Fin 3 → ℤ := Pi.single i 1
  have he : tau k n=(Pi.single i.castSucc (2*a k):Point) := by
    ext l
    refine Fin.lastCases ?_ (fun j => ?_) l
    · change tau k n 3=_
      rw [tau_three,Pi.single_eq_of_ne (Fin.castSucc_ne_last i).symm]
    · rw [tau_castSucc];by_cases e : i=j
      · subst j;simp [n]
      · simp [n,Pi.single_apply,e]
  change tile k U (p+_)=_
  rw [←he]
  have h := finsum_comp_equiv (Equiv.addRight n) (f:=fun m : Fin 3 → ℤ => U (p+tau k m))
  unfold tile
  apply Eq.trans _ h
  apply finsum_congr
  intro m
  simp only [Equiv.coe_addRight,tau_add]
  congr 1;abel

theorem tile_diff {k : ℕ} {U : Point→St} (hs : CellSupport k U) (hd : DifferentiableOn ℝ U Slab) :
    DifferentiableOn ℝ (tile k U) Slab := by
  intro p hp
  let M := ⌈(a k+(‖p‖+1))/(2*a k)⌉₊
  have he : tile k U =ᶠ[𝓝 p] fun q => ∑ m∈indexBox M, U (q+tau k m) := by
    filter_upwards [Metric.ball_mem_nhds p zero_lt_one,Slab_open.mem_nhds hp] with q hq hS
    exact finite_tile hs hS (coord_le_of_mem_ball hq)
  apply DifferentiableAt.differentiableWithinAt
  apply DifferentiableAt.congr_of_eventuallyEq _ he
  apply DifferentiableAt.sum
  intro m _
  exact ((hd _ (shift_mem k m hp)).differentiableAt (Slab_open.mem_nhds (shift_mem k m hp))).comp p
    (differentiableAt_id.add_const (tau k m))

theorem tile_slice_zero {k : ℕ} {U : Point→St} {b : ℝ} (hz : ∀ p : Point, p 3=b → U p=0)
    {p : Point} (hp : p 3=b) : tile k U p=0 := by
  unfold tile
  have H (m : Fin 3 → ℤ) : U (p+tau k m)=0 := hz _ (by rw [Pi.add_apply,tau_three,add_zero,hp])
  simp only [H,finsum_zero]

end Input3LocalGreen
