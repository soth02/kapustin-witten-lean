import Interface515
set_option autoImplicit false
noncomputable section
namespace KWJoin515
open KWCoordinateLaplacian KWMinimumTarget KWRLap453 KWEJoin467 KWE2499 KWEHead511
open scoped ContDiff Topology

theorem closed_compact (c : Point) (r : ℝ) (hr : 0 ≤ r) : IsCompact (eClosedBall c r) := by
  have hc : Continuous (fun p => sqDist p c) := by unfold sqDist; fun_prop
  apply (isCompact_closedBall c r).of_isClosed_subset (isClosed_le hc continuous_const)
  intro p hp
  change sqDist p c ≤ r^2 at hp
  have h1 : |p.1-c.1| ≤ r := by
    rw [abs_le]; unfold sqDist at hp
    constructor <;> nlinarith [sq_nonneg (p.2.1-c.2.1), sq_nonneg (p.2.2-c.2.2)]
  have h2 : |p.2.1-c.2.1| ≤ r := by
    rw [abs_le]; unfold sqDist at hp
    constructor <;> nlinarith [sq_nonneg (p.1-c.1), sq_nonneg (p.2.2-c.2.2)]
  have h3 : |p.2.2-c.2.2| ≤ r := by
    rw [abs_le]; unfold sqDist at hp
    constructor <;> nlinarith [sq_nonneg (p.1-c.1), sq_nonneg (p.2.1-c.2.1)]
  simpa only [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, max_le_iff] using
    And.intro h1 (And.intro h2 h3)

theorem value_error (v w : Point → ℝ) (p : Point) (eta : ℝ)
    (h : ‖iteratedFDeriv ℝ 0 w p - iteratedFDeriv ℝ 0 v p‖ ≤ eta) :
    |w p - v p| ≤ eta := by
  have hh := (iteratedFDeriv ℝ 0 w p - iteratedFDeriv ℝ 0 v p).le_opNorm (fun _ => 0)
  have hh' : |w p-v p| ≤ ‖iteratedFDeriv ℝ 0 w p-iteratedFDeriv ℝ 0 v p‖ := by
    simpa [ContinuousMultilinearMap.sub_apply, iteratedFDeriv_zero_apply] using hh
  exact hh'.trans h

theorem small_eta (e t C : ℝ) (he : 0 < e) (ht : 0 < t) :
    ∃ eta : ℝ, 0 < eta ∧ eta ≤ 1 ∧ eta ≤ e ∧ eta ≤ t ∧ C*eta ≤ 3*e := by
  have hd : 0 < |C|+1 := by positivity
  refine ⟨min 1 (min e (min t (3*e/(|C|+1)))), ?_, ?_, ?_, ?_, ?_⟩
  · exact lt_min (by norm_num) (lt_min he (lt_min ht (div_pos (by positivity) hd)))
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  · have hm : min 1 (min e (min t (3*e/(|C|+1)))) ≤ 3*e/(|C|+1) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hp : 0 ≤ min 1 (min e (min t (3*e/(|C|+1)))) := by positivity
    have hmul := (le_div_iff₀ hd).mp hm
    have hC := le_abs_self C
    nlinarith

theorem smooth_pair (ha : KWMollify512.C2Approximation)
    (lo hi : Point → ℝ) (hB : BarrierHyp lo hi) (n : ℕ) (hn : 2 ≤ n) :
    ∃ L U, SmoothPair lo hi n L U := by
  have hK := closed_compact (center n) (radius n) (radius_pos n hn).le
  have hH := closedBall_halfSpace n hn
  have hs := strict_barrier_step lo hi hB n hn
  have he := epsilon_pos n hn
  have hboundL := hK.bddAbove_image (hs.1.continuousOn.mono hH).norm
  have hboundU := hK.bddAbove_image (hs.2.1.continuousOn.mono hH).norm
  obtain ⟨BL, hBL⟩ := hboundL
  obtain ⟨BU, hBU⟩ := hboundU
  let B := max BL BU + 1
  have hLval (p : Point) (hp : p ∈ eClosedBall (center n) (radius n)) :
      |lower lo n p| ≤ B-1 := by
    have hh := hBL (Set.mem_image_of_mem (fun p => ‖lower lo n p‖) hp)
    have hm := le_max_left BL BU
    dsimp [B]; simpa only [Real.norm_eq_abs] using (show ‖lower lo n p‖ ≤ max BL BU + 1 - 1 by linarith)
  have hUval (p : Point) (hp : p ∈ eClosedBall (center n) (radius n)) :
      |KWEHead511.upper hi n p| ≤ B-1 := by
    have hh := hBU (Set.mem_image_of_mem (fun p => ‖KWEHead511.upper hi n p‖) hp)
    have hm := le_max_right BL BU
    dsimp [B]; simpa only [Real.norm_eq_abs] using (show ‖KWEHead511.upper hi n p‖ ≤ max BL BU + 1 - 1 by linarith)
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have hid : epsilon n * ((n:ℝ)*((radius n)^2+2)) = 1 := by unfold epsilon; field_simp
  have hin : (n:ℝ)*(1/(n:ℝ)) = 1 := by field_simp
  have ht : 0 < 1/(n:ℝ)-epsilon n*((radius n)^2+1) := by nlinarith [mul_pos he hn0]
  obtain ⟨eta, heta, heta1, hetae, hetat, hetaC⟩ := small_eta (epsilon n)
    (1/(n:ℝ)-epsilon n*((radius n)^2+1))
    (3+2*sSup (coefficient '' eClosedBall (center n) (radius n))*Real.exp (2*B)) he ht
  obtain ⟨L, hLs, hLa⟩ := ha scalarHalfSpace _ (lower lo n) isOpen_scalarHalfSpace hK hH hs.1 eta heta
  obtain ⟨U, hUs, hUa⟩ := ha scalarHalfSpace _ (KWEHead511.upper hi n) isOpen_scalarHalfSpace hK hH hs.2.1 eta heta
  have hLe (p : Point) (hp : p ∈ eClosedBall (center n) (radius n)) := value_error _ _ p eta (hLa p hp 0 (by omega))
  have hUe (p : Point) (hp : p ∈ eClosedBall (center n) (radius n)) := value_error _ _ p eta (hUa p hp 0 (by omega))
  have hLr := KWMollify512.residual_transfer_sup (lower lo n) L _ hK eta B heta heta1 hLval hLe (fun p hp => hLa p hp 2 (by omega))
  have hUr := KWMollify512.residual_transfer_sup (KWEHead511.upper hi n) U _ hK eta B heta heta1 hUval hUe (fun p hp => hUa p hp 2 (by omega))
  refine ⟨L, U, hLs, hUs, ?_⟩
  intro p hp
  have hb := bump_bounds (center n) (radius n) p hp
  have ho := hB.2.2.1 p (hH hp)
  have hl := abs_le.mp (hLe p hp)
  have hu := abs_le.mp (hUe p hp)
  have hrL := abs_le.mp ((hLr p hp).trans hetaC)
  have hrU := abs_le.mp ((hUr p hp).trans hetaC)
  have hstrict := hs.2.2 p hp
  dsimp [lower, KWEHead511.upper] at hl hu
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · nlinarith only [hl.2, hu.1, ho, hetae, mul_le_mul_of_nonneg_left hb.1 he.le]
  · linarith only [hrL.1, hstrict.1, he]
  · linarith only [hrU.2, hstrict.2.1, he]
  · rw [abs_le]; constructor <;> nlinarith only [hl.1, hl.2, hetat, he, hb.1, mul_le_mul_of_nonneg_left hb.2 he.le]
  · rw [abs_le]; constructor <;> nlinarith only [hu.1, hu.2, hetat, he, hb.1, mul_le_mul_of_nonneg_left hb.2 he.le]
end KWJoin515
