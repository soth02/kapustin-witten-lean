import Input3OriginalGermPeriodSix
open Set KWTargetPerturbation KWMW268 KWMW272 KWFmu370
open Input3PhysicalKernel (disp)
open GmOffDiagOverlap159 (dj)
open GmFourierContinuity249 (continuous_dj249 dj_eq_zero_iff249)
set_option autoImplicit false
noncomputable section
namespace Input3LocalGreen

theorem away_phase {e : ℝ} (he : 0<e) (he1 : e≤1) :
    ∃ C : ℝ, 0<C ∧ ∀ (r : Fin 3→ℝ) (j : Fin 3), e≤|r j| → |r j|≤6-e → C≤‖dj j r‖ := by
  let S : Set ℝ := Icc (-(6-e)) (6-e) ∩ {t | e≤|t|}
  have hK : IsCompact S := isCompact_Icc.inter_right (isClosed_le continuous_const continuous_abs)
  have hn : S.Nonempty := ⟨e,⟨⟨by linarith,by linarith⟩,le_abs_self e⟩⟩
  let f := fun t : ℝ => ‖dj 0 (fun _ => t)‖
  have hf : Continuous f := ((continuous_dj249 0).comp (continuous_pi fun _ => continuous_id)).norm
  obtain ⟨t,ht,hmin⟩ := hK.exists_isMinOn hn hf.continuousOn
  have hpos : 0<f t := by
    apply norm_pos_iff.mpr
    intro h
    obtain ⟨m,hm⟩ := (dj_eq_zero_iff249 0 (fun _ => t)).mp h
    have hm' : t=6*(m:ℝ) := hm
    rcases lt_trichotomy m 0 with h|h|h
    · have hz : (m:ℝ)≤ -1 := by exact_mod_cast (show m≤ -1 by omega)
      linarith [ht.1.1]
    · have eq : t=0 := by simpa [h] using hm'
      have := ht.2
      change e≤|t| at this
      rw [eq,abs_zero] at this
      linarith
    · have hz : 1≤(m:ℝ) := by exact_mod_cast (show 1≤m by omega)
      linarith [ht.1.2]
  refine ⟨f t,hpos,fun r j h1 h2 => ?_⟩
  exact hmin ⟨abs_le.mp h2,h1⟩

theorem translated_dist (q : Point) (j : Fin 3) (t : ℝ) : dist (q+Pi.single j.castSucc t) q=|t| := by
  simp only [dist_eq_norm,add_sub_cancel_left,Pi.norm_single,Real.norm_eq_abs]

theorem lateral_margin {q p : Point} {e d : ℝ} (he : 0<e) (hd : 2*e≤d)
    (hS : q∈Slab) (hne : dist q p<e) (hcell : ∀ w∈Slab, dist w p<d → w∈Q0box 0)
    (j : Fin 3) : |q j.castSucc|≤3-e := by
  have H (t : ℝ) (ht : |t|≤e) : q+Pi.single j.castSucc t∈Q0box 0 := by
    apply hcell
    · have hn : (3:Fin 4)≠j.castSucc := (Fin.castSucc_lt_last j).ne'
      simpa only [Slab,mem_setOf_eq,Pi.add_apply,Pi.single_eq_of_ne hn,add_zero] using hS
    · apply lt_of_le_of_lt (dist_triangle _ q _)
      rw [translated_dist]
      linarith
  have h1 := ((H e (by rw [abs_of_pos he])).1 j).2
  have h2 := ((H (-e) (by rw [abs_neg,abs_of_pos he])).1 j).1
  simp only [Pi.add_apply,Pi.single_eq_same] at h1 h2
  norm_num [a] at h1 h2
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- On a smaller physical tube every nonzero source in the period cell either
has a fixed vertical gap or an axial Fourier denominator uniformly away from zero.
The bound accounts for wraparound at both faces of the period-six torus. -/
theorem source_separation {Ω : Set Point} {G : Point→St} {d : ℝ} (hd : 0<d)
    (hT : ∀ p∈Ω, ∀ w∈Slab, dist w p<d → G w=0 ∧ w∈Q0box 0) :
    ∃ e C : ℝ, 0<e ∧ 0<C ∧ ∀ p∈Ω, ∀ q∈Slab, dist q p<e → ∀ z∈Q0box 0, G z≠0 →
      e≤|q 3-z 3| ∨ ∃ j : Fin 3, C≤‖dj j (disp q z)‖ := by
  let e := min (d/3) 1
  have he : 0<e := lt_min (by linarith) zero_lt_one
  have h2 : 2*e≤d := by have := min_le_left (d/3) 1;dsimp only [e];linarith
  obtain ⟨C,hC,hsep⟩ := away_phase he (min_le_right ..)
  refine ⟨e,C,he,hC,?_⟩
  intro p hp q hq hqp z hz hn
  have hD : e≤dist q z := by
    by_contra! h
    apply hn
    apply (hT p hp z hz.2 _).1
    have H := dist_triangle z q p
    rw [dist_comm z q] at H
    linarith
  by_cases hY : e≤|q 3-z 3|
  · exact Or.inl hY
  right
  have hJ : ∃ j : Fin 3, e≤|q j.castSucc-z j.castSucc| := by
    by_contra! h
    apply (not_lt.mpr hD)
    rw [dist_eq_norm]
    apply (pi_norm_lt_iff he).mpr
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Pi.sub_apply,Real.norm_eq_abs] using lt_of_not_ge hY
    · simpa only [Pi.sub_apply,Real.norm_eq_abs] using h j
  obtain ⟨j,hj⟩ := hJ
  refine ⟨j,hsep _ _ hj ?_⟩
  have hh := lateral_margin he h2 hq hqp (fun w hw h => (hT p hp w hw h).2) j
  have hz' := abs_lt.mpr (hz.1 j)
  norm_num [a] at hz'
  change |q j.castSucc-z j.castSucc|≤6-e
  linarith [abs_sub (q j.castSucc) (z j.castSucc)]

end Input3LocalGreen
