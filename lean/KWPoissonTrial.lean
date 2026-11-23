import KWPoissonSineDensity
import KWPoissonFaces

noncomputable section
open Filter Set KWBoxLinear KWCoordinateLaplacian KWScalarBox KWRLap453
open scoped ContDiff Topology
namespace KWPoisson

noncomputable def weight (n k : ℕ) (x : domain n) : ℝ := gate n x/(gate n x+step k)
theorem weight_bounds {n : ℕ} (hn : 0 < n) (k : ℕ) (x : domain n) : weight n k x ∈ Icc 0 1 :=
  ⟨div_nonneg (gate_bounds hn x).1 (add_pos_of_nonneg_of_pos (gate_bounds hn x).1 (step_pos _)).le,
    (div_le_one (add_pos_of_nonneg_of_pos (gate_bounds hn x).1 (step_pos _))).mpr (le_add_of_nonneg_right (step_pos _).le)⟩
theorem step_small (k : ℕ) : step k ≤ 1 := (div_le_one (by positivity : 0 < (k:ℝ)+1)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])

structure Trial (n k : ℕ) (f : Field n) where
  force : Field n
  val : Point → ℝ
  solves : Solves n force val
  error : ∀ x : domain n, |force x-weight n k x*f x| ≤ step k

noncomputable def trial {n : ℕ} (hn : 0 < n) (f : Field n) (k : ℕ) : Trial n k f := by
  classical
  exact Classical.choice (show Nonempty (Trial n k f) from by
    obtain ⟨g,hg,he⟩ := approximate hn f (step_pos k)
    obtain ⟨u,hu⟩ := modes_solve hn hg
    exact ⟨⟨g,u,hu,he⟩⟩)

noncomputable def value {n k : ℕ} {f : Field n} (t : Trial n k f) := onBox n t.val t.solves.1.continuous

theorem force_bound {n k : ℕ} (hn : 0 < n) {f : Field n} (t : Trial n k f) (x : domain n) :
    |t.force x| ≤ ‖f‖+1 := by
  have h := t.error x
  have w := weight_bounds hn k x
  have ab : |weight n k x * f x| ≤ ‖f‖ := by
    rw [abs_mul,abs_of_nonneg w.1]
    simpa using mul_le_mul w.2 (f.norm_coe_le_norm x) (abs_nonneg _) zero_le_one
  calc
    _ = |(t.force x-weight n k x*f x)+(weight n k x*f x)| := by rw [sub_add_cancel]
    _ ≤ _ := (abs_add_le _ _).trans (by linarith [step_small k])

theorem forces_close {n k : ℕ} (hn : 0 < n) {f g : Field n} (a : Trial n k f) (b : Trial n k g) (x : domain n) :
    |a.force x-b.force x| ≤ dist f g + 2*step k := by
  have w := weight_bounds hn k x
  have e : |weight n k x*(f x-g x)| ≤ dist f g := by
    rw [abs_mul,abs_of_nonneg w.1]
    have hd : |f x-g x| ≤ dist f g := by simpa only [Real.dist_eq] using (ContinuousMap.dist_apply_le_dist (f := f) (g := g) x)
    simpa using mul_le_mul w.2 hd (abs_nonneg _) zero_le_one
  have a1 := abs_le.mp (a.error x)
  have b1 := abs_le.mp (b.error x)
  have c1 := abs_le.mp e
  rw [mul_sub] at c1
  exact abs_le.mpr ⟨by linarith [a1.1,b1.2,c1.1],by linarith [a1.2,b1.1,c1.2]⟩

/-- Local uniform convergence of the actual forcing, allowing arbitrary values on the faces. -/
theorem local_forcing {n : ℕ} (hn : 0 < n) (f : Field n) {S : Set Point} (hc : IsCompact S)
    (hS : S ⊆ interior (domain n)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ p ∈ S, |lift (trial hn f k).force p-lift f p| ≤ ε := by
  rcases S.eq_empty_or_nonempty with h0|hne
  · simp [h0]
  obtain ⟨y,hy,hmin⟩ := hc.exists_isMinOn hne (mode_smooth n (fun _ => 1)).continuous.continuousOn
  let m := mode n (fun _ => 1) y
  have hm : 0 < m := gate_pos hn ⟨y,interior_subset (hS hy)⟩ (hS hy)
  have hlim : Tendsto (fun k => step k*(1+‖f‖/m)) atTop (𝓝 0) := by
    simpa [step] using ((tendsto_one_div_add_atTop_nhds_zero_nat).mul_const (1+‖f‖/m))
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with k hk p hp
  let x : domain n := ⟨p,interior_subset (hS hp)⟩
  have mb : m ≤ gate n x := isMinOn_iff.mp hmin p hp
  have hw : 1-weight n k x = step k/(gate n x+step k) := by
    unfold weight
    field_simp [ne_of_gt (add_pos_of_nonneg_of_pos (gate_bounds hn x).1 (step_pos k))]
  have hwb : step k/(gate n x+step k) ≤ step k/m :=
    div_le_div_of_nonneg_left (step_pos k).le hm (by linarith [step_pos k])
  have h1 : |(1-weight n k x)*f x| ≤ (step k/m)*‖f‖ := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (weight_bounds hn k x).2),hw]
    exact mul_le_mul hwb (f.norm_coe_le_norm _) (abs_nonneg _) (div_nonneg (step_pos k).le hm.le)
  have h2 := (trial hn f k).error x
  rw [lift_mem _ x.property,lift_mem _ x.property]
  change |(trial hn f k).force x-f x| ≤ ε
  calc
    _ = |((trial hn f k).force x-weight n k x*f x) - (1-weight n k x)*f x| := by congr 1; ring
    _ ≤ _ := (abs_sub _ _).trans (by nlinarith [h1,h2,show step k/m*‖f‖=step k*(‖f‖/m) by ring])

theorem axial_bound {n k : ℕ} (hn : 0 < n) {f : Field n} (t : Trial n k f) (i : Fin 3) (x : domain n) :
    |t.val x| ≤ (‖f‖+1)*cap n i x := by
  have h := compare_abs (compact_box _) (Subset.rfl : domain n ⊆ domain n) (t.solves.1.of_le two_le_infty)
    (contDiff_const (c := (0:ℝ))) i (c := 0) (e := ‖f‖+1) (by positivity)
    (fun p hp => by simp [t.solves.2.1 p hp]) (by
      intro p hp
      simpa only [classicalLap,fderiv_const,ContinuousLinearMap.zero_apply,add_zero,neg_zero] using
        (show |-classicalLap t.val p+classicalLap (fun _ => 0) p| ≤ ‖f‖+1 from by
          rw [show classicalLap (fun _ => 0) p=0 by simp [classicalLap],add_zero,t.solves.2.2 ⟨p,interior_subset hp⟩]
          exact force_bound hn t _))
  simpa using h x x.property

end KWPoisson
