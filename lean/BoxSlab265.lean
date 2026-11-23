import DescentLimit261

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace KWFprimeBoxSlab265
open Filter Topology KWTargetPerturbation KWMW268 KWMW272 KWFmu370
  KWFmu387 KWGraph545 KWFprime255 KWFprime257 KWFprimeLimit261

/-- Tangential translations leave both strict height inequalities unchanged. -/
theorem slab_translate {p v : Point} (hp : p ∈ Slab) (hv : v 3 = 0) :
    p + v ∈ Slab := by
  change 0 < p 3 + v 3 ∧ p 3 + v 3 < 4
  simpa only [hv, add_zero] using hp

/-- Every integer multiple of one tangential period preserves the value on Slab.
The auxiliary one-variable function is defined for every real translate, all at the same height. -/
theorem period_integer {h : Point → St} (hper : PeriodicInterior 0 h)
    (i : Fin 3) (n : ℤ) {p : Point} (hp : p ∈ Slab) :
    h (p + n • (Pi.single (Fin.castSucc i) (6 : ℝ) : Point)) = h p := by
  let v : Point := Pi.single (Fin.castSucc i) (6 : ℝ)
  have hv : v 3 = 0 := by
    have hne : (3 : Fin 4) ≠ Fin.castSucc i := (Fin.castSucc_lt_last i).ne'
    simp [v, Pi.single_apply, hne]
  have hs (t : ℝ) : p + t • v ∈ Slab :=
    slab_translate hp (by simp only [Pi.smul_apply, hv, smul_zero])
  have hper' : Function.Periodic (fun t : ℝ => h (p + t • v)) 1 := by
    intro t
    have ht := hper (p + t • v) (hs t) i
    have he : p + (t + 1) • v = (p + t • v) + v := by
      rw [add_smul, one_smul, add_assoc]
    change h (p + (t + 1) • v) = h (p + t • v)
    rw [he]
    simpa only [show 2 * a 0 = (6 : ℝ) by norm_num [a]] using ht
  have ht := hper'.zsmul_eq n
  simpa only [zsmul_eq_mul, mul_one, zero_smul, add_zero,
    Int.cast_smul_eq_zsmul] using ht

/-- Period reduction supplies a point in the closed tangential cube at the original height. -/
theorem reduce_closed {h : Point → St} (hper : PeriodicInterior 0 h)
    {p : Point} (hp : p ∈ Slab) :
    ∃ r : Point, r ∈ Slab ∧
      (∀ j : Fin 3, -3 ≤ r (Fin.castSucc j) ∧ r (Fin.castSucc j) ≤ 3) ∧ h r = h p := by
  let v : Fin 3 → Point := fun i => Pi.single (Fin.castSucc i) (6 : ℝ)
  let k : Fin 3 → ℤ := fun i => -toIcoDiv (by norm_num : (0 : ℝ) < 6) (-3) (p (Fin.castSucc i))
  let r : Point := p + k 0 • v 0 + k 1 • v 1 + k 2 • v 2
  have hv (i : Fin 3) : (k i • v i) 3 = 0 := by
    have hne : (3 : Fin 4) ≠ Fin.castSucc i := (Fin.castSucc_lt_last i).ne'
    simp [v, Pi.single_apply, hne]
  have hs0 : p + k 0 • v 0 ∈ Slab := slab_translate hp (hv 0)
  have hs1 : p + k 0 • v 0 + k 1 • v 1 ∈ Slab := slab_translate hs0 (hv 1)
  have hr : r ∈ Slab := slab_translate hs1 (hv 2)
  have he (j : Fin 3) : r (Fin.castSucc j) =
      toIcoMod (by norm_num : (0 : ℝ) < 6) (-3) (p (Fin.castSucc j)) := by
    fin_cases j <;> simp [r, v, k, toIcoMod, zsmul_eq_mul] <;> ring
  refine ⟨r, hr, fun j => ?_, ?_⟩
  · rw [he]
    have hm := toIcoMod_mem_Ico (by norm_num : (0 : ℝ) < 6) (-3) (p (Fin.castSucc j))
    norm_num only at hm
    exact ⟨hm.1, hm.2.le⟩
  · change h (p + k 0 • v 0 + k 1 • v 1 + k 2 • v 2) = h p
    rw [period_integer hper 2 (k 2) hs1, period_integer hper 1 (k 1) hs0,
      period_integer hper 0 (k 0) hp]

/-- At a fixed interior height, all tangential faces, edges and corners are limits of open-cell points. -/
theorem bound_closed {h : Point → St} {ε : ℝ} (hc : ContinuousOn h Slab)
    (hbox : ∀ p ∈ Q0box 0, ‖h p‖ ≤ ε) {r : Point} (hr : r ∈ Slab)
    (hrc : ∀ j : Fin 3, -3 ≤ r (Fin.castSucc j) ∧ r (Fin.castSucc j) ≤ 3) :
    ‖h r‖ ≤ ε := by
  let c : Point := Pi.single 3 (r 3)
  let t : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  let z : ℕ → Point := fun n => r + t n • (c - r)
  have ht0 (n : ℕ) : 0 < t n := by dsimp [t]; positivity
  have ht1 (n : ℕ) : t n ≤ 1 := by
    dsimp [t]
    rw [div_le_one (by positivity)]
    have := Nat.cast_nonneg (α := ℝ) n
    linarith
  have hz3 (n : ℕ) : z n 3 = r 3 := by
    simp only [z, c, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_eq_same,
      sub_self, smul_zero, add_zero]
  have hzj (n : ℕ) (j : Fin 3) : z n (Fin.castSucc j) =
      (1 - t n) * r (Fin.castSucc j) := by
    have hne : Fin.castSucc j ≠ (3 : Fin 4) := (Fin.castSucc_lt_last j).ne
    simp only [z, c, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
      Pi.single_apply, if_neg hne, smul_eq_mul]
    ring
  have hzbox (n : ℕ) : z n ∈ Q0box 0 := by
    refine ⟨fun j => ?_, ?_⟩
    · rw [hzj]
      change -(a 0) < (1 - t n) * r (Fin.castSucc j) ∧
        (1 - t n) * r (Fin.castSucc j) < a 0
      norm_num only [a, Nat.cast_zero, zero_add]
      obtain ⟨hl, hu⟩ := hrc j
      have ht := ht0 n
      have ht' := ht1 n
      constructor
      · nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - t n) (by linarith : 0 ≤ r (Fin.castSucc j) + 3)]
      · nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - t n) (by linarith : 0 ≤ 3 - r (Fin.castSucc j))]
    · change 0 < z n 3 ∧ z n 3 < 4
      rw [hz3]
      exact hr
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hzt : Tendsto z atTop (𝓝 r) := by
    have ht' := (tendsto_const_nhds.add (ht.smul tendsto_const_nhds) :
      Tendsto (fun n => r + t n • (c - r)) atTop (𝓝 (r + (0 : ℝ) • (c - r))))
    simpa only [zero_smul, add_zero] using ht'
  have hzS : Tendsto z atTop (𝓝[Slab] r) :=
    tendsto_nhdsWithin_iff.2 ⟨hzt, Eventually.of_forall fun n => (hzbox n).2⟩
  have hlim : Tendsto (fun n => ‖h (z n)‖) atTop (𝓝 ‖h r‖) :=
    ((hc r hr).tendsto.comp hzS).norm
  exact le_of_tendsto hlim (Eventually.of_forall fun n => hbox (z n) (hzbox n))

theorem boxToSlab_holds : KWFprimeLimit261.BoxToSlab := by
  intro h ε hc hper hbox p hp
  obtain ⟨r, hr, hrc, he⟩ := reduce_closed hper hp
  rw [← he]
  exact bound_closed hc hbox hr hrc

theorem primary_unconditional {q : ℕ → KWFprime255.Fprime} (hq : CauchySeq q) :
    TendstoUniformlyOn (fun n => yField (q n))
      (yField (qlimB boxToSlab_holds hq)) atTop (Q0box 0) :=
  primary_of_boxToSlab boxToSlab_holds hq

end KWFprimeBoxSlab265
