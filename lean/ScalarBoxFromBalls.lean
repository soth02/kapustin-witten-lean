import ScalarBoxWeakLimit
import Fidelity300

noncomputable section
open Set Filter KWCoordinateLaplacian KWMinimumTarget KWDataExist212 KWBarrier437 KWEJoin467 KWRLap453 KWE2499 KWEHead511
open scoped Topology ContDiff
namespace KWScalarBox

/-- A smooth positive height which agrees with y above 2δ. -/
private noncomputable def liftHeight (δ y : ℝ) : ℝ :=
  δ + (y-δ)*Real.smoothTransition ((y-δ)/δ)

private theorem liftHeight_pos {δ : ℝ} (hδ : 0 < δ) (y : ℝ) : 0 < liftHeight δ y := by
  by_cases hy : y ≤ δ
  · simp [liftHeight,Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy) hδ.le),hδ]
  · exact add_pos_of_pos_of_nonneg hδ (mul_nonneg (by linarith) (Real.smoothTransition.nonneg _))

private theorem liftHeight_eq {δ y : ℝ} (hδ : 0 < δ) (hy : 2*δ ≤ y) : liftHeight δ y = y := by
  rw [liftHeight,Real.smoothTransition.one_of_one_le ((le_div_iff₀ hδ).mpr (by linarith))]
  ring

private theorem smooth_floor_extension {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : Point → ℝ, ContDiff ℝ ∞ g ∧ ∀ p : Point, 2*δ ≤ p.2.2 → g p = scal p := by
  let T : Point → Point := fun p => (p.1,p.2.1,liftHeight δ p.2.2)
  have hy : ContDiff ℝ ∞ (fun y : ℝ => liftHeight δ y) := by
    unfold liftHeight
    exact contDiff_const.add ((contDiff_id.sub contDiff_const).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const δ)))
  have hT : ContDiff ℝ ∞ T :=
    contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk (hy.comp (contDiff_snd.comp contDiff_snd)))
  refine ⟨fun p => scal (T p),?_,?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro p
    exact (floor_contDiffOn.contDiffAt (isOpen_scalarHalfSpace.mem_nhds
      (show T p ∈ scalarHalfSpace from liftHeight_pos hδ _))).comp p hT.contDiffAt
  · rintro ⟨x,w,y⟩ hp
    change scal (x,w,liftHeight δ y) = scal _
    rw [liftHeight_eq hδ hp]

/-- Restrict the program's smooth-ball Dirichlet supplier to each test box.
The boundary datum is a globally smooth extension of the lower barrier. -/
theorem finite_boxes (hDir : KWE1Bdd300.E1BddSmooth) (n : ℕ) :
    ∃ u : Point → ℝ, TrappedOn (box (step n)) u := by
  obtain ⟨m,hm,hbox⟩ := ((eventually_ge_atTop (2:ℕ)).and
    (compact_exhaustion _ (compact_box (step n)) (box_in_half (step_pos n)))).exists
  have hmpos : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  let δ := 1 / (2*(m:ℝ))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨g,hg,heq⟩ := smooth_floor_extension hδ
  have hclose := closedBall_halfSpace m hm
  have hopen := KWS4S5.open_subset_closed (center m) (radius m)
  obtain ⟨u,hu,hpde,_,ht⟩ := hDir (center m) (radius m) (radius_pos m hm) hclose scal upper g
    ⟨scalarHalfSpace,isOpen_scalarHalfSpace,hclose,floor_contDiffOn,upper_contDiffOn⟩ hg
    (fun p hp => (upper_bounds p (hclose hp)).1)
    (fun p hp => (floor_strict_sub p (hclose (hopen hp))).le)
    (fun p hp => (ceiling_strict_super p (hclose (hopen hp))).le) (by
      intro p hp
      have hcl : p ∈ eClosedBall (center m) (radius m) := le_of_eq hp
      have hy := closedBall_height m hm p hcl
      have e : 2*δ = 1/(m:ℝ) := by dsimp [δ]; field_simp
      rw [heq p (e ▸ hy)]
      exact ⟨le_rfl,(upper_bounds p (hclose hcl)).1⟩)
  have hsub := hbox.trans hopen
  exact ⟨u,hu.1.continuousOn.mono hsub,hu.1.mono (interior_subset.trans hsub),
    fun p hp => hpde p (hbox (interior_subset hp)),fun p hp => ht p (hsub hp)⟩

theorem weak_background_of_bounded_dirichlet (hDir : KWE1Bdd300.E1BddSmooth) :
    ∃ u : Point → ℝ, ContinuousOn u scalarHalfSpace ∧ WeakEquation u ∧
      (∀ p ∈ scalarHalfSpace, scal p ≤ u p ∧ u p ≤ upper p) ∧
      S2 (withScalar u) ∧ S3 (withScalar u) :=
  weak_background_of_boxes (finite_boxes hDir)

end KWScalarBox
