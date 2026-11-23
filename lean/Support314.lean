import Rebind288
import RGainAt304
/-! Job 314: ORDINARY-EXTXLAMS-SUPPORT-Lean. `ExtXlamS` (Rebind288.lean:25) and `ExtSeam268`
(RGainAt304.lean:17) from a tangential support margin `|p_j| ≤ a k - δ` on `Ω n`. The periodic lift of
`ext268 (1_halfSpace · F)` is, near each slab point, either a fixed lattice translate of `F` (all three
tangential representatives interior) or identically zero (some representative within `δ` of the seam face). -/
noncomputable section
open Set Filter Metric
open scoped Topology Classical

namespace KWExtXlamS314
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272

/-- The real `Ico (-a) a` representative of a tangential coordinate (the chart's reduction). -/
noncomputable def e (k : ℕ) (x : ℝ) : ℝ :=
  ((AddCircle.equivIco (2 * a k) (-a k) (x : AddCircle (2 * a k))) : ℝ)

theorem e_mem (k : ℕ) (x : ℝ) : e k x ∈ Ico (-a k) (-a k + 2 * a k) :=
  (AddCircle.equivIco (2 * a k) (-a k) (x : AddCircle (2 * a k))).2

theorem e_eq (k : ℕ) (x : ℝ) (m : ℤ) (h : x - m * (2 * a k) ∈ Ico (-a k) (-a k + 2 * a k)) :
    e k x = x - m * (2 * a k) := by
  have hc : ((x - m * (2 * a k) : ℝ) : AddCircle (2 * a k)) = (x : AddCircle (2 * a k)) :=
    (QuotientAddGroup.eq_iff_sub_mem).2
      (AddSubgroup.mem_zmultiples_iff.2 ⟨-m, by rw [zsmul_eq_mul]; push_cast; ring⟩)
  unfold e
  rw [← hc, KWMW268N.equivIco_coe k h]

theorem e_rep (k : ℕ) (x : ℝ) : ∃ m : ℤ, e k x = x - m * (2 * a k) := by
  have hp : (0 : ℝ) < 2 * a k := by have := a_pos k; linarith
  refine ⟨toIcoDiv hp (-a k) x, e_eq k x _ ?_⟩
  rw [← zsmul_eq_mul, self_sub_toIcoDiv_zsmul]
  exact toIcoMod_mem_Ico hp _ _

/-- Per-coordinate dichotomy near `x0`: locally a fixed translate, or locally `δ`-close to the seam face. -/
theorem seam_dich (k : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδa : δ ≤ a k) (x0 : ℝ) :
    (∃ m : ℤ, ∃ η > 0, ∀ x, |x - x0| < η → e k x = x - m * (2 * a k)) ∨
    (∃ η > 0, ∀ x, |x - x0| < η → a k - δ < |e k x|) := by
  obtain ⟨m, hm⟩ := e_rep k x0
  have hmem := e_mem k x0
  have ha := a_pos k
  rcases eq_or_lt_of_le hmem.1 with h | h
  · right
    refine ⟨δ, hδ, fun x hx => ?_⟩
    obtain ⟨hx1, hx2⟩ := abs_lt.1 hx
    by_cases hc : -a k ≤ x - m * (2 * a k)
    · rw [e_eq k x m ⟨hc, by linarith⟩]
      have : x - m * (2 * a k) < -a k + δ := by linarith
      have := neg_le_abs (x - m * (2 * a k)); linarith
    · push_neg at hc
      have e1 := e_eq k x (m - 1) ⟨by push_cast; linarith, by push_cast; linarith⟩
      rw [e1]; push_cast
      have := le_abs_self (x - (m - 1) * (2 * a k)); linarith
  · left
    refine ⟨m, min (e k x0 + a k) (-a k + 2 * a k - e k x0), lt_min (by linarith) (by linarith [hmem.2]),
      fun x hx => e_eq k x m ?_⟩
    obtain ⟨hx1, hx2⟩ := abs_lt.1 hx
    have h1 := min_le_left (e k x0 + a k) (-a k + 2 * a k - e k x0)
    have h2 := min_le_right (e k x0 + a k) (-a k + 2 * a k - e k x0)
    constructor <;> linarith

/-- The chart image of `proj`: tangential representatives, height unchanged. -/
noncomputable def rho (k : ℕ) (q : Point) : Point := fun i =>
  if h : (i : ℕ) < 3 then e k (q (Fin.castSucc ⟨i, h⟩)) else q 3

theorem rho_tan (k : ℕ) (q : Point) (j : Fin 3) : rho k q (Fin.castSucc j) = e k (q (Fin.castSucc j)) := by
  unfold rho; rw [dif_pos (show ((Fin.castSucc j : Fin 4) : ℕ) < 3 from j.isLt)]; rfl

theorem rho_three (k : ℕ) (q : Point) : rho k q 3 = q 3 := by
  unfold rho; rw [dif_neg (by decide)]

theorem halfSpace_open : IsOpen halfSpace := isOpen_lt continuous_const (continuous_apply 3)

theorem lift_ext_eq (k : ℕ) (F : StateField) {q : Point} (hq : q ∈ Slab) :
    lift k (ext268 k (KWReal196.cutR halfSpace (fun _ => (1 : ℝ)) F)) q = F (rho k q) := by
  have hI : q 3 ∈ Icc (0:ℝ) 4 := ⟨hq.1.le, hq.2.le⟩
  have hH : rho k q ∈ halfSpace := by show (0:ℝ) < rho k q 3; rw [rho_three]; exact hq.1
  simp only [lift, dif_pos hI, ext268, extV, LinearMap.comp_apply, LinearMap.funLeft_apply]
  have hc : chart k (proj k q hI) = rho k q := rfl
  rw [hc]
  show (if rho k q ∈ halfSpace then (1 : ℝ) • (if rho k q ∈ halfSpace then (1 : ℝ) • F (rho k q) else 0)
    else 0) = F (rho k q)
  rw [if_pos hH, if_pos hH, one_smul, one_smul]

/-- Core: under a tangential margin the periodic lift of the extension is differentiable on the slab. -/
theorem diff_lift_margin (k : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδa : δ ≤ a k) (F : StateField)
    (hF : DifferentiableOn ℝ F halfSpace)
    (h0 : ∀ z ∈ halfSpace, (∃ j : Fin 3, a k - δ < |z (Fin.castSucc j)|) → F z = 0) :
    DifferentiableOn ℝ (lift k (ext268 k (KWReal196.cutR halfSpace (fun _ => (1 : ℝ)) F))) Slab := by
  intro p hp
  refine DifferentiableAt.differentiableWithinAt ?_
  have hco : ∀ (i : Fin 4) (q : Point), |q i - p i| ≤ dist q p := fun i q => by
    rw [← Real.dist_eq]; exact dist_le_pi_dist q p i
  by_cases hB : ∃ j : Fin 3, ∃ η > 0, ∀ x, |x - p (Fin.castSucc j)| < η → a k - δ < |e k x|
  · obtain ⟨j, η, hη, hfar⟩ := hB
    refine (differentiableAt_const (0 : KWA1BackgroundInteraction.State)).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds p hη, Slab_open.mem_nhds hp] with q hq hqS
    rw [lift_ext_eq k F hqS]
    have hH : rho k q ∈ halfSpace := by show (0:ℝ) < rho k q 3; rw [rho_three]; exact hqS.1
    refine h0 _ hH ⟨j, ?_⟩
    rw [rho_tan]
    exact hfar _ (lt_of_le_of_lt (hco _ q) hq)
  · push_neg at hB
    have hA : ∀ j : Fin 3, ∃ m : ℤ, ∃ η > 0, ∀ x, |x - p (Fin.castSucc j)| < η → e k x = x - m * (2 * a k) :=
      fun j => (seam_dich k hδ hδa (p (Fin.castSucc j))).resolve_right (fun ⟨η, hη, h⟩ => by
        obtain ⟨x, hx1, hx2⟩ := hB j η hη; exact absurd (h x hx1) (not_lt.2 hx2))
    choose m η hη hloc using hA
    set η0 : ℝ := Finset.univ.inf' Finset.univ_nonempty η with hη0
    have hη0p : 0 < η0 := (Finset.lt_inf'_iff _).2 (fun j _ => hη j)
    have hη0le : ∀ j, η0 ≤ η j := fun j => Finset.inf'_le _ (Finset.mem_univ j)
    let c : Point := fun i => if h : (i : ℕ) < 3 then (m ⟨i, h⟩ : ℝ) * (2 * a k) else 0
    have hpc : p - c ∈ halfSpace := by
      show (0:ℝ) < (p - c) 3
      simp only [Pi.sub_apply, c, dif_neg (show ¬ ((3 : Fin 4) : ℕ) < 3 by decide), sub_zero]; exact hp.1
    have hFd : DifferentiableAt ℝ F (p - c) := hF.differentiableAt (halfSpace_open.mem_nhds hpc)
    have hT : DifferentiableAt ℝ (fun q : Point => F (q - c)) p :=
      hFd.comp p (differentiableAt_id.sub_const c)
    refine hT.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds p hη0p, Slab_open.mem_nhds hp] with q hq hqS
    rw [lift_ext_eq k F hqS]
    congr 1
    funext i
    by_cases hi : (i : ℕ) < 3
    · have hq' : |q (Fin.castSucc ⟨i, hi⟩) - p (Fin.castSucc ⟨i, hi⟩)| < η ⟨i, hi⟩ :=
        lt_of_le_of_lt (hco _ q) (lt_of_lt_of_le hq (hη0le _))
      have hii : (Fin.castSucc ⟨i, hi⟩ : Fin 4) = i := Fin.ext rfl
      simp only [rho, dif_pos hi, Pi.sub_apply, c]
      rw [hloc _ _ hq', hii]
    · have hi3 : i = 3 := Fin.ext (by have := i.isLt; simp at hi ⊢; omega)
      subst hi3
      simp only [rho, Pi.sub_apply, c, dif_neg (show ¬ ((3 : Fin 4) : ℕ) < 3 by decide), sub_zero]

/-- The tangential margin binder (the card's smallest margin: `δ` inside the chart half-width). -/
def TanMargin (k : ℕ) (δ : ℝ) (Ω : ℕ → Set Point) (N : ℕ) : Prop :=
  0 < δ ∧ δ ≤ a k ∧ ∀ n < N, ∀ p ∈ Ω n, ∀ j : Fin 3, |p (Fin.castSucc j)| ≤ a k - δ

theorem margin_sub_Q0box {k : ℕ} {δ : ℝ} {Ω : ℕ → Set Point} {N : ℕ} (hm : TanMargin k δ Ω N) :
    ∀ n < N, ∀ p ∈ Ω n, ∀ j : Fin 3, -a k < p (Fin.castSucc j) ∧ p (Fin.castSucc j) < a k :=
  fun n hn p hp j => by
    have h := hm.2.2 n hn p hp j
    obtain ⟨h1, h2⟩ := abs_le.1 h
    exact ⟨by linarith [hm.1], by linarith [hm.1]⟩

/-- (b)-shape: `ExtSeam268` under the tangential margin (no `BProp268` needed). -/
theorem extSeam_of_margin (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (Gm : MSource k →ₗ[ℝ] MState k) (lam : ℝ)
    (Ω : ℕ → Set Point) (N : ℕ) (δ : ℝ) (hm : TanMargin k δ Ω N) :
    KWRGainAt304.ExtSeam268 k Lm Gm lam Ω N :=
  fun n hn w hw => diff_lift_margin k hm.1 hm.2.1 _
    (hw.1.differentiableOn (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)))
    (fun z hz ⟨j, hj⟩ => hw.2.1 z hz (fun hzΩ => absurd (hm.2.2 n hn z hzΩ j) (not_le.2 hj)))

/-- PRIMARY (i-) (a): `BProp268` and the tangential margin give `ExtXlamS`. -/
theorem extXlamS_of_margin (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (Gm : MSource k →ₗ[ℝ] MState k) (lam : ℝ)
    (Ω : ℕ → Set Point) (N : ℕ) (δ : ℝ) (hb : BProp268 k Lm Gm lam Ω N) (hm : TanMargin k δ Ω N) :
    KWHORD288.ExtXlamS k Lm Gm lam Ω N :=
  fun n hn w hw => ⟨extSeam_of_margin k Lm Gm lam Ω N δ hm n hn w hw, hb.1 n hn w hw⟩

/-- Consumer form (288): `BPropS` from `BProp268` and the margin. -/
theorem bpropS_of_margin (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (Gm : MSource k →ₗ[ℝ] MState k) (lam : ℝ)
    (Ω : ℕ → Set Point) (N : ℕ) (δ : ℝ) (hb : BProp268 k Lm Gm lam Ω N) (hm : TanMargin k δ Ω N) :
    KWHORD288.BPropS k Lm Gm lam Ω N :=
  KWHORD288.bpropS_of k Lm Gm lam Ω N hb (extXlamS_of_margin k Lm Gm lam Ω N δ hb hm)

end KWExtXlamS314
