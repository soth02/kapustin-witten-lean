import Input3ContinuousForcingPhysicalODE
open Set Filter MeasureTheory GmOffDiagSym159
open Input3OriginalProjectors (band)
open Input3AllPeriodSeparation (Label)
open Input3AllPeriod (branch generator)
open scoped Topology Interval Matrix
set_option autoImplicit false
noncomputable section
namespace Input3ForcedFlux

abbrev V := Fin 24 → ℂ

theorem pairing_deriv {k : ℕ} {n : Label} {w g : ℝ → V} {s : ℝ} (hs : s∈band)
    (hd : HasDerivAt w ((generator k n s).mulVec (w s)+g s) s)
    (side : Bool) (y : ℝ) (i : Fin 24) :
    HasDerivAt (fun t => (branch side k n y t).mulVec (w t) i)
      ((branch side k n y s).mulVec (g s) i) s := by
  simpa only [add_sub_cancel_left] using Input3SourceHeight.mulVec_product (branch side k n y)
    (generator k n s) (Input3AllPeriod.source_deriv side k n y hs.1)
    w _ (hasDerivAt_pi.mp hd) i

theorem branch_source_cont {k : ℕ} {n : Label} {g : ℝ → V} (hc : ContinuousOn g band)
    (side : Bool) (y : ℝ) (i : Fin 24) :
    ContinuousOn (fun t => (branch side k n y t).mulVec (g t) i) band := by
  change ContinuousOn (fun t => ∑ l : Fin 24, branch side k n y t i l * g t l) band
  apply continuousOn_finset_sum
  intro l _
  exact (show ContinuousOn (fun t => branch side k n y t i l) band from fun t ht => (Input3AllPeriod.source_deriv side k n y ht.1 i l).continuousAt.continuousWithinAt).mul
    ((continuous_apply l).comp_continuousOn hc)

theorem green_finite {k : ℕ} {n : Label} {w g : ℝ → V} (hc : ContinuousOn g band)
    (hd : ∀ s∈band, HasDerivAt w ((generator k n s).mulVec (w s)+g s) s)
    {a y b : ℝ} (ha : 0<a) (hay : a≤y) (hyb : y≤b) (hb : b<4) (i : Fin 24) :
    w y i = (∫ s in a..y, (branch true k n y s).mulVec (g s) i) +
      (∫ s in y..b, (branch false k n y s).mulVec (g s) i) +
      (branch true k n y a).mulVec (w a) i - (branch false k n y b).mulVec (w b) i := by
  have ft (side : Bool) {t r : ℝ} (ht : 0<t) (htr : t≤r) (hr : r<4) :
      (∫ s in t..r, (branch side k n y s).mulVec (g s) i) =
      (branch side k n y r).mulVec (w r) i - (branch side k n y t).mulVec (w t) i := by
    have sub : uIcc t r ⊆ band := by
      rw [uIcc_of_le htr]
      exact fun s hs => ⟨ht.trans_le hs.1,hs.2.trans_lt hr⟩
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => pairing_deriv (sub hs) (hd s (sub hs)) side y i)
      ((branch_source_cont hc side y i).mono sub).intervalIntegrable
  rw [ft true ha hay (hyb.trans_lt hb),ft false (ha.trans_le hay) hyb hb]
  have e := congrArg (fun B : M24 => B.mulVec (w y) i) (Input3AllPeriod.jump k n y (ha.trans_le hay))
  simp only [Matrix.sub_mulVec,Pi.sub_apply,Matrix.one_mulVec] at e
  linear_combination -e

theorem pairing_floor {k : ℕ} {n : Label} {w : ℝ → V} {s : ℕ → ℝ}
    (hs : ∀ j, 0<s j) (hz : Tendsto s atTop (𝓝[>] 0))
    (hf : Tendsto (fun j => ((s j:ℝ):ℂ) • w (s j)) atTop (𝓝 0)) {y : ℝ} (hy : y∈band)
    (i : Fin 24) : Tendsto (fun j => (branch true k n y (s j)).mulVec (w (s j)) i) atTop (𝓝 0) := by
  obtain ⟨D,hD⟩ := Input3WeightedUniqueness.branch_floor k n hy
  have hsmall := hz.eventually hD
  have hzero (l : Fin 24) : Tendsto (fun j => branch true k n y (s j) i l*w (s j) l) atTop (𝓝 0) := by
    have hf' : Tendsto (fun j => ((s j:ℝ):ℂ)*w (s j) l) atTop (𝓝 0) := tendsto_pi_nhds.mp hf l
    have hbound : ∀ᶠ j in atTop, ‖branch true k n y (s j) i l/(s j:ℂ)‖≤D := by
      filter_upwards [hsmall] with j hj
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hs j),div_le_iff₀ (hs j)]
      exact hj i l
    apply (hf'.zero_mul_isBoundedUnder_le (isBoundedUnder_of_eventually_le hbound)).congr'
    apply Eventually.of_forall
    intro j
    field_simp [Complex.ofReal_ne_zero.mpr (hs j).ne']
    ring
  simpa [Matrix.mulVec,dotProduct] using tendsto_finset_sum Finset.univ (fun l _ => hzero l)

theorem green {k : ℕ} {n : Label} {w g : ℝ → V} (hc : ContinuousOn g band)
    (hd : ∀ s∈band, HasDerivAt w ((generator k n s).mulVec (w s)+g s) s)
    {s : ℕ → ℝ} (hs : ∀ j, 0<s j) (hz : Tendsto s atTop (𝓝[>] 0))
    (hf : Tendsto (fun j => ((s j:ℝ):ℂ) • w (s j)) atTop (𝓝 0))
    {y b : ℝ} (hy : 0<y) (hyb : y≤b) (hb : b<4) (i : Fin 24)
    (hi : IntervalIntegrable (fun t => (branch true k n y t).mulVec (g t) i) volume 0 y) :
    w y i = (∫ t in (0:ℝ)..y, (branch true k n y t).mulVec (g t) i) +
      (∫ t in y..b, (branch false k n y t).mulVec (g t) i) - (branch false k n y b).mulVec (w b) i := by
  have H := intervalIntegral.continuousOn_primitive_interval_left (intervalIntegrable_iff'.mp hi)
  rw [uIcc_of_le hy.le] at H
  have hev : ∀ᶠ j in atTop, s j<y := (hz.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds hy)
  have hz' : Tendsto s atTop (𝓝[Icc 0 y] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨hz.mono_right nhdsWithin_le_nhds, hev.mono (fun j h => ⟨(hs j).le,h.le⟩)⟩
  have hl := ((H 0 ⟨le_rfl,hy.le⟩).tendsto.comp hz').add
    (tendsto_const_nhds (x := (∫ t in y..b, (branch false k n y t).mulVec (g t) i)))
  have hz0 := pairing_floor hs hz hf (k:=k) (n:=n) ⟨hy,hyb.trans_lt hb⟩ i
  have h := (hl.add hz0).sub (tendsto_const_nhds (x := (branch false k n y b).mulVec (w b) i))
  rw [add_zero] at h
  apply tendsto_nhds_unique tendsto_const_nhds (h.congr' ?_)
  filter_upwards [hev] with j hj
  exact (green_finite hc hd (hs j) hj.le hyb hb i).symm

end Input3ForcedFlux
