import Cover308

/-!
# Job energy-stepc3-s12-cover-repair-lean-308: compiled satisfiability of the corrected cover clause `CoverH`

For every `R > 0`, every knot radius `dp > 0` and every strip-height function `dD > 0` there are `h > 0` and a
finite ambient-open family `U` with `CoverH d R h dp dD U`: planar compactness of the square of side `7R/2`,
covered by the two planar knot disks of radius `dp p / 2` and by disks of the uniform radius
`ρ = min (dp 0) (dp 1) / 4` (closure avoids both knot points), lifted to cylinders; `Ω` takes the rest.
This is the cover clause only; the `GlueAnalytic` clause of `PUCoverH` is not claimed here.
-/

set_option autoImplicit false

noncomputable section

namespace KWEnergyStepC3S12Cover308

open KWEnergyStepC3S12Seam287 (Rp knotBall OmegaSet)
open KWEnergyStepC3S11Lean245 (strip rBall diskD1 rootFree)
open KWEnergyStepC3S7Lean246 (rad clX CoverHyp)

/-- Open planar Euclidean disk. -/
def pdisk (x : ℝ × ℝ) (ρ : ℝ) : Set (ℝ × ℝ) :=
  setOf (fun y : ℝ × ℝ => (y.1 - x.1) ^ 2 + (y.2 - x.2) ^ 2 < ρ ^ 2)

theorem pdisk_open (x : ℝ × ℝ) (ρ : ℝ) : IsOpen (pdisk x ρ) :=
  isOpen_lt (by fun_prop) continuous_const

theorem pdisk_D1 (d : KWTargetApproximation.Data) (x : ℝ × ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hfar : ∀ j : Fin 2, ρ ^ 2 < (KWTargetApproximation.center d j - x.1) ^ 2 + ((0 : ℝ) - x.2) ^ 2) :
    diskD1 d (pdisk x ρ) := by
  refine ⟨⟨?_, ?_⟩, ⟨x, ρ, hρ, rfl⟩⟩
  · refine (Metric.isBounded_closedBall (x := x) (r := ρ)).subset ?_
    intro y hy
    have hy' : (y.1 - x.1) ^ 2 + (y.2 - x.2) ^ 2 < ρ ^ 2 := hy
    rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    refine max_le (abs_le.mpr ⟨?_, ?_⟩) (abs_le.mpr ⟨?_, ?_⟩) <;>
      nlinarith [sq_nonneg (y.1 - x.1), sq_nonneg (y.2 - x.2), sq_nonneg (y.1 - x.1 + ρ),
        sq_nonneg (y.1 - x.1 - ρ), sq_nonneg (y.2 - x.2 + ρ), sq_nonneg (y.2 - x.2 - ρ)]
  · intro j hj
    have hsub : closure (pdisk x ρ) ⊆
        setOf (fun y : ℝ × ℝ => (y.1 - x.1) ^ 2 + (y.2 - x.2) ^ 2 ≤ ρ ^ 2) :=
      closure_lt_subset_le (by fun_prop) continuous_const
    have h1 := hsub hj
    simp only [Set.mem_setOf_eq] at h1
    linarith [hfar j]

/-- Ambient-open cylinder over a planar set below a height. -/
def cyl (O : Set (ℝ × ℝ)) (t : ℝ) : Set KWA3StaticSlices.SpatialPoint :=
  setOf (fun w : KWA3StaticSlices.SpatialPoint => (w 0, w 1) ∈ O ∧ w 2 < t)

theorem cyl_open (O : Set (ℝ × ℝ)) (hO : IsOpen O) (t : ℝ) : IsOpen (cyl O t) := by
  have hc : Continuous (fun w : KWA3StaticSlices.SpatialPoint => (w 0, w 1)) := by fun_prop
  exact (hO.preimage hc).inter (isOpen_lt (continuous_apply 2) continuous_const)

theorem abs_le_rad (z : KWA3StaticSlices.SpatialPoint) : |z 0| ≤ rad z ∧ |z 1| ≤ rad z := by
  constructor
  · rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (z 1), sq_nonneg (z 2)])
  · rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (z 0), sq_nonneg (z 2)])

/-- **Satisfiability of the corrected cover clause** (compiled instance for every `R > 0`, `dp`, `dD`). -/
theorem coverH_sat (d : KWTargetApproximation.Data) (R : ℝ) (hR : 0 < R) (dp : Fin 2 → ℝ)
    (dD : Set (ℝ × ℝ) → ℝ) (hdp : ∀ p, 0 < dp p) (hdD : ∀ D, 0 < dD D) :
    ∃ (h : ℝ) (N : ℕ) (U : Fin N → Set KWA3StaticSlices.SpatialPoint), 0 < h ∧ CoverH d R h dp dD U := by
  classical
  set c : Fin 2 → ℝ := fun p => KWTargetApproximation.center d p with hc
  set ρ : ℝ := min (dp 0) (dp 1) / 4 with hρdef
  have hρ : 0 < ρ := by have := hdp 0; have := hdp 1; positivity
  have hρle : ∀ p : Fin 2, ρ ≤ dp p / 4 := by
    intro p
    fin_cases p
    · show min (dp 0) (dp 1) / 4 ≤ dp 0 / 4
      linarith [min_le_left (dp 0) (dp 1)]
    · show min (dp 0) (dp 1) / 4 ≤ dp 1 / 4
      linarith [min_le_right (dp 0) (dp 1)]
  let Wk : Fin 2 → Set (ℝ × ℝ) := fun p => pdisk (c p, 0) (dp p / 2)
  let O : ℝ × ℝ → Set (ℝ × ℝ) := fun x =>
    if x ∈ Wk 0 then Wk 0 else if x ∈ Wk 1 then Wk 1 else pdisk x ρ
  let hgt : ℝ × ℝ → ℝ := fun x =>
    if x ∈ Wk 0 then dp 0 / 2 else if x ∈ Wk 1 then dp 1 / 2 else dD (pdisk x ρ)
  have hgt_pos : ∀ x, 0 < hgt x := by
    intro x
    simp only [hgt]
    split_ifs
    · linarith [hdp 0]
    · linarith [hdp 1]
    · exact hdD _
  have hO_nhds : ∀ x ∈ Metric.closedBall (0 : ℝ × ℝ) (7 * R / 4), O x ∈ nhds x := by
    intro x _
    simp only [O]
    split_ifs with h0 h1
    · exact (pdisk_open _ _).mem_nhds h0
    · exact (pdisk_open _ _).mem_nhds h1
    · refine (pdisk_open _ _).mem_nhds ?_
      show (x.1 - x.1) ^ 2 + (x.2 - x.2) ^ 2 < ρ ^ 2
      rw [sub_self, sub_self]
      nlinarith [pow_pos hρ 2]
  obtain ⟨t, -, hPt⟩ := (isCompact_closedBall (0 : ℝ × ℝ) (7 * R / 4)).elim_nhds_subcover O hO_nhds
  set s : Finset ℝ := insert (1 : ℝ) (t.image hgt) with hs
  have hsne : s.Nonempty := Finset.insert_nonempty _ _
  set m : ℝ := s.min' hsne with hmdef
  have hm0 : 0 < m := by
    refine (Finset.lt_min'_iff s hsne).2 (fun y hy => ?_)
    rcases Finset.mem_insert.1 hy with rfl | hy
    · norm_num
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hy
      exact hgt_pos x
  have hm : ∀ x ∈ t, m ≤ hgt x := fun x hx =>
    Finset.min'_le s _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx))
  let Ω : Set KWA3StaticSlices.SpatialPoint :=
    setOf (fun w : KWA3StaticSlices.SpatialPoint => m / 2 < w 2 ∧ rad w < 2 * R + 2)
  let U : Fin (t.card + 1) → Set KWA3StaticSlices.SpatialPoint := fun i =>
    Fin.cases (motive := fun _ => Set KWA3StaticSlices.SpatialPoint) Ω
      (fun k => cyl (O (t.equivFin.symm k)) (hgt (t.equivFin.symm k))) i
  refine ⟨m, t.card + 1, U, hm0, ⟨⟨?_, ?_⟩, ?_⟩⟩
  · -- openness
    intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · show IsOpen Ω
      exact (isOpen_lt continuous_const (continuous_apply 2)).inter
        (isOpen_lt (Real.continuous_sqrt.comp (by fun_prop)) continuous_const)
    · show IsOpen (cyl (O (t.equivFin.symm k)) (hgt (t.equivFin.symm k)))
      refine cyl_open _ ?_ _
      simp only [O]
      split_ifs
      · exact pdisk_open _ _
      · exact pdisk_open _ _
      · exact pdisk_open _ _
  · -- covering
    intro z hzX hzr
    by_cases hz2 : m ≤ z 2
    · refine ⟨0, ?_⟩
      show m / 2 < z 2 ∧ rad z < 2 * R + 2
      exact ⟨by linarith, by linarith⟩
    · push_neg at hz2
      have hzP : (z 0, z 1) ∈ Metric.closedBall (0 : ℝ × ℝ) (7 * R / 4) := by
        rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        simp only [Prod.fst_zero, Prod.snd_zero, sub_zero]
        exact max_le ((abs_le_rad z).1.trans hzr) ((abs_le_rad z).2.trans hzr)
      obtain ⟨x, hxt, hx⟩ := Set.mem_iUnion₂.1 (hPt hzP)
      refine ⟨Fin.succ (t.equivFin ⟨x, hxt⟩), ?_⟩
      show z ∈ cyl (O (t.equivFin.symm (t.equivFin ⟨x, hxt⟩))) (hgt (t.equivFin.symm (t.equivFin ⟨x, hxt⟩)))
      rw [Equiv.symm_apply_apply]
      exact ⟨hx, lt_of_lt_of_le hz2 (hm x hxt)⟩
  · -- corrected region clause
    intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · refine Or.inr (Or.inr ?_)
      rintro w ⟨⟨h1, h2⟩, _⟩
      exact ⟨h2, h1⟩
    · show RegionH d R m dp dD (cyl (O (t.equivFin.symm k)) (hgt (t.equivFin.symm k)))
      set x : ℝ × ℝ := (t.equivFin.symm k : ℝ × ℝ)
      have knot : ∀ p : Fin 2, RegionH d R m dp dD (cyl (Wk p) (dp p / 2)) := by
        intro p
        refine Or.inl ⟨p, ?_⟩
        rintro w ⟨⟨hw1, hw2⟩, hwH⟩
        have hw1' : (w 0 - c p) ^ 2 + (w 1 - 0) ^ 2 < (dp p / 2) ^ 2 := hw1
        have hwH' : 0 < w 2 := hwH
        show Real.sqrt ((w 0 - KWTargetApproximation.center d p) ^ 2 + w 1 ^ 2 + w 2 ^ 2) < dp p
        rw [Real.sqrt_lt' (hdp p)]
        have : (w 0 - KWTargetApproximation.center d p) ^ 2 + w 1 ^ 2 < (dp p / 2) ^ 2 := by
          simpa [hc] using hw1'
        nlinarith [hdp p]
      simp only [O, hgt]
      split_ifs with h0 h1
      · exact knot 0
      · exact knot 1
      · refine Or.inr (Or.inl ⟨pdisk x ρ, pdisk_D1 d x ρ hρ ?_, ?_⟩)
        · intro p
          have hnot : x ∉ Wk p := by fin_cases p <;> assumption
          have hge : (dp p / 2) ^ 2 ≤ (x.1 - c p) ^ 2 + (x.2 - 0) ^ 2 :=
            not_lt.mp (fun hlt => hnot hlt)
          have hρ2 : ρ ^ 2 ≤ (dp p / 4) ^ 2 := pow_le_pow_left₀ hρ.le (hρle p) 2
          have hdp4 : (dp p / 4) ^ 2 < (dp p / 2) ^ 2 := by nlinarith [hdp p]
          have : (x.1 - c p) ^ 2 + (x.2 - 0) ^ 2 = (KWTargetApproximation.center d p - x.1) ^ 2 +
              ((0 : ℝ) - x.2) ^ 2 := by simp only [hc]; ring
          linarith
        · rintro w ⟨⟨hw1, hw2⟩, hwH⟩
          exact ⟨hw1, hwH, hw2⟩

end KWEnergyStepC3S12Cover308
