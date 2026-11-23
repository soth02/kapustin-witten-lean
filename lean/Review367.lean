import Controls367
/-! Review 367 (reviewer-owned, not a producer module). R1: the kernel of the weighted seminorm on
`XS k lam` is exactly the fields whose chart realization `T268 k u` vanishes on the open chart cube
`Q0box k` (so the completion identifies only fields that agree on the interior). R2: exponent mutant —
the un-square-rooted integral `wI` is NOT subadditive (compiled negation at `u = v = wX`), so the
`^(1/2)` in `wN` is a load-bearing factor of `wN_add`. R3: rfl probes that the norm is literally the
264 (b) integrand of `Xlam` (Carriers268.lean:98-108). Signature stamps with pp.fullNames. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal

namespace KWMW367R
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWMW343 KWMW367 KWMW367C KWMW272X

theorem wI_eq_zero_of_wN {k : ℕ} {lam : ℝ} {u : MState k} (hu : u ∈ XlamS k lam)
    (h : wN k lam u = 0) : wI k lam u = 0 := by
  have htop := (wI_lt_top hu).ne
  unfold wN at h
  rw [ENNReal.toReal_eq_zero_iff] at h
  rcases h with h | h
  · rw [ENNReal.rpow_eq_zero_iff] at h
    rcases h with h | h
    · exact h.1
    · exact absurd h.1 htop
  · exact absurd h (ENNReal.rpow_ne_top_of_nonneg (by norm_num) htop)

/-- R1 forward: seminorm zero forces `T268 k u = 0` on the open chart cube. -/
theorem wN_eq_zero_imp {k : ℕ} {lam : ℝ} {u : MState k} (hu : u ∈ XlamS k lam)
    (h : wN k lam u = 0) : ∀ p ∈ Q0box k, T268 k u p = 0 := by
  have hI := wI_eq_zero_of_wN hu h
  have hd : DifferentiableOn ℝ (T268 k u) (Q0box k) := hu.2.1
  rw [wI, lintegral_eq_zero_iff' (weightedDensity_aemeas lam hd), Filter.EventuallyEq,
    ae_restrict_iff' (Q0box_meas k)] at hI
  have hae : T268 k u =ᵐ[volume.restrict (Q0box k)] (0 : Point → KWA1BackgroundInteraction.State) := by
    rw [Filter.EventuallyEq, ae_restrict_iff' (Q0box_meas k)]
    refine hI.mono fun p hp hpQ => ?_
    have h1 := hp hpQ
    rw [Pi.zero_apply, ENNReal.ofReal_eq_zero] at h1
    have hr : 0 < rS (p 3) := rS_pos hpQ.2.1 hpQ.2.2
    have hw : 0 < rS (p 3) ^ (-2 * lam - 1) := Real.rpow_pos_of_pos hr _
    have hJ : scaledJet (T268 k u) p ≤ 0 := by
      unfold weightedDensity at h1
      by_contra hc
      push_neg at hc
      linarith [mul_pos hw hc]
    have hn : ‖T268 k u p‖ ^ 2 ≤ scaledJet (T268 k u) p := by
      unfold scaledJet
      have : 0 ≤ ∑ axis : Fin 4, ‖rS (p 3) • fderiv ℝ (T268 k u) p (Pi.single axis 1)‖ ^ 2 :=
        Finset.sum_nonneg fun i _ => sq_nonneg _
      linarith
    have h2 : ‖T268 k u p‖ ^ 2 = 0 := le_antisymm (hn.trans hJ) (sq_nonneg _)
    simpa using h2
  exact fun p hp => Measure.eqOn_open_of_ae_eq hae (Q0box_open k) hd.continuousOn continuousOn_const hp

/-- R1 backward: a field vanishing on the open chart cube has seminorm zero. -/
theorem wN_eq_zero_of {k : ℕ} {lam : ℝ} {u : MState k}
    (h : ∀ p ∈ Q0box k, T268 k u p = 0) : wN k lam u = 0 := by
  have hloc : ∀ p ∈ Q0box k, weightedDensity lam (T268 k u) p = weightedDensity lam (T268 k 0) p := by
    intro p hp
    have hev : T268 k u =ᶠ[𝓝 p] T268 k 0 := by
      rw [map_zero]
      filter_upwards [(Q0box_open k).mem_nhds hp] with q hq using h q hq
    unfold weightedDensity scaledJet
    rw [hev.eq_of_nhds, hev.fderiv_eq]
  have h1 : wN k lam u = wN k lam 0 := by
    unfold wN wI
    rw [setLIntegral_congr_fun (Q0box_meas k) (Eventually.of_forall fun p hp => by rw [hloc p hp])]
  rw [h1]
  have := wN_smul (k := k) (lam := lam) 0 (XlamS_zero k lam)
  simpa using this

/-- R1: exact kernel of the seminorm on `XlamS`. -/
theorem wN_eq_zero_iff {k : ℕ} {lam : ℝ} {u : MState k} (hu : u ∈ XlamS k lam) :
    wN k lam u = 0 ↔ ∀ p ∈ Q0box k, T268 k u p = 0 :=
  ⟨wN_eq_zero_imp hu, wN_eq_zero_of⟩

/-- R1 at the consumer object: the kernel of `embXS`. -/
theorem embXS_eq_zero_iff {k : ℕ} {lam : ℝ} (v : XS k lam) :
    embXS k lam v = 0 ↔ ∀ p ∈ Q0box k, T268 k (XS.val v) p = 0 := by
  rw [← norm_eq_zero, norm_embXS]
  exact wN_eq_zero_iff (XS.mem v)

/-- R2 exponent mutant (compiled negation): dropping `^(1/2)` breaks subadditivity at `u = v = wX`.
Unmutated chain: `KWMW367.wN_add` (amp^2 pointwise + Minkowski p = 2). -/
theorem mut_no_sqrt (k : ℕ) (lam : ℝ) :
    ¬ ∀ u ∈ XlamS k lam, ∀ v ∈ XlamS k lam,
      (wI k lam (u + v)).toReal ≤ (wI k lam u).toReal + (wI k lam v).toReal := by
  intro H
  have hw := wX_in_XlamS k lam
  have h := H _ hw _ hw
  have h2 : wX k + wX k = (2:ℝ) • wX k := (two_smul ℝ (wX k)).symm
  rw [h2, wI_smul 2 hw, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h
  have hpos : 0 < (wI k lam (wX k)).toReal :=
    ENNReal.toReal_pos (wI_wX_ne_zero k lam) (wI_lt_top hw).ne
  nlinarith

/-- R3: the `XS` norm is literally the 264 (b) integral (Carriers268.lean:98-103), by `rfl`. -/
theorem norm_is_264b (k : ℕ) (lam : ℝ) (u : XS k lam) :
    ‖u‖ = ((∫⁻ p in Q0box k, ENNReal.ofReal (rS (p 3) ^ (-2 * lam - 1) *
      (‖T268 k (XS.val u) p‖ ^ 2 + ∑ axis : Fin 4,
        ‖rS (p 3) • fderiv ℝ (T268 k (XS.val u)) p (Pi.single axis 1)‖ ^ 2))) ^ (1 / 2 : ℝ)).toReal := rfl

/-- R3: `wI` is the finiteness clause of `Xlam` (Carriers268.lean:105-108), by `Iff.rfl`. -/
theorem Xlam_iff_wI (k : ℕ) (lam : ℝ) (u : MState k) :
    u ∈ Xlam k lam ↔ DifferentiableOn ℝ (T268 k u) (Q0box k) ∧ wI k lam u < ⊤ := Iff.rfl

end KWMW367R

set_option pp.fullNames true in
#check @KWMW367.MISS_XBAR
set_option pp.fullNames true in
#check @KWMW367.wSeminorm
set_option pp.fullNames true in
#check @KWMW367.embXS
set_option pp.fullNames true in
#print KWMW367.XS
set_option pp.fullNames true in
#print KWMW367.XlamBar
#print axioms KWMW367R.wN_eq_zero_iff
#print axioms KWMW367R.embXS_eq_zero_iff
#print axioms KWMW367R.mut_no_sqrt
#print axioms KWMW367R.norm_is_264b
#print axioms KWMW367R.Xlam_iff_wI
