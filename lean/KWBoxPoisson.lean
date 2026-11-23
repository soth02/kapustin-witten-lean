import KWBoxContinuation
import KWBoxFixedPoint

noncomputable section
open Set KWCoordinateLaplacian KWMinimumTarget KWDataExist212 KWBarrier437 KWEJoin467 KWRLap453 KWScalarBox
open scoped ContDiff
namespace KWBoxLinear

/-- The ordinary zero-boundary Poisson operator on the specified Euclidean boxes.
Only continuity on the boundary and interior derivative gains are required. -/
structure PoissonSolver (n : ℕ) where
  solve : Field n → Field n
  stable : Continuous solve
  gain : ∀ f, Reg 1 (solve f)
  classical : ∀ f, Reg 1 f → Reg 2 (solve f) ∧ ∀ p ∈ interior (domain n),
    -classicalLap (lift (solve f)) p = lift f p
  zero_boundary : ∀ f p, p ∈ domain n \ interior (domain n) → lift (solve f) p = 0

def PoissonBoxes : Prop := ∀ n : ℕ, Nonempty (PoissonSolver n)

theorem floor_lap_smooth : ContDiffOn ℝ ∞ (classicalLap scal) scalarHalfSpace := by
  have h1 := ((contDiffOn_infty_iff_fderiv_of_isOpen isOpen_scalarHalfSpace).mp floor_contDiffOn).2
  have h2 := ((contDiffOn_infty_iff_fderiv_of_isOpen isOpen_scalarHalfSpace).mp h1).2
  have dir (v : Point) := (h2.clm_apply (contDiffOn_const (c := v))).clm_apply (contDiffOn_const (c := v))
  exact ((dir (1,0,0)).add (dir (0,1,0))).add (dir (0,0,1))

noncomputable def floorLap (n : ℕ) : Field n :=
  ⟨fun x => classicalLap scal x,continuousOn_iff_continuous_restrict.mp (floor_lap_smooth.continuousOn.mono (in_half n))⟩

theorem floor_lift {n : ℕ} {f : Field n} {k : ℕ} (hf : Reg k f) :
    Reg k (floorField n + f) := by
  apply (((floor_contDiffOn.mono (interior_subset.trans (in_half n))).of_le
    (show (k : WithTop ℕ∞) ≤ ∞ by exact_mod_cast le_top)).add hf).congr
  intro p hp
  rw [lift_mem _ (interior_subset hp),lift_mem _ (interior_subset hp)]
  rfl

theorem lap_lift_eq {n : ℕ} {f : Field n} (hf : Reg 2 f) {p : Point} (hp : p ∈ interior (domain n)) :
    classicalLap (lift (floorField n + f)) p = classicalLap scal p + classicalLap (lift f) p := by
  have near : lift (floorField n + f) =ᶠ[nhds p] (fun x => scal x+lift f x) := by
    filter_upwards [isOpen_interior.mem_nhds hp] with x hx
    rw [lift_mem _ (interior_subset hx),lift_mem _ (interior_subset hx)]
    rfl
  have e1 := near.fderiv (𝕜 := ℝ)
  have e2 := e1.fderiv_eq (𝕜 := ℝ)
  have hs := (floor_contDiffOn.of_le two_le_infty).mono (interior_subset.trans (in_half n))
  have hsum := rlap isOpen_interior (hs.add hf) hp
  have hsc := rlap isOpen_interior hs hp
  have hfc := rlap isOpen_interior hf hp
  calc
    _ = classicalLap (fun x => scal x+lift f x) p := by unfold classicalLap; rw [e2]
    _ = _ := by rw [← hsum.1,laplacian_add hsc.2 hfc.2,hsc.1,hfc.1]

theorem add_boundary {n : ℕ} (P : PoissonSolver n) : Nonempty (Response n 0) := by
  let S (f : Field n) := floorField n + P.solve (f+floorLap n)
  have cont : Continuous S := continuous_const.add (P.stable.comp (continuous_id.add continuous_const))
  refine ⟨⟨S,cont,fun f => floor_lift (P.gain _),?_,?_⟩⟩
  · intro f hf
    have reg : Reg 1 (f+floorLap n) := by
      apply (hf.add ((floor_lap_smooth.mono (interior_subset.trans (in_half n))).of_le (by norm_num))).congr
      intro p hp
      rw [lift_mem _ (interior_subset hp),lift_mem _ (interior_subset hp)]
      rfl
    obtain ⟨h2,he⟩ := P.classical _ reg
    refine ⟨floor_lift h2,?_⟩
    intro p hp
    have e := he p hp
    rw [lift_mem _ (interior_subset hp)] at e
    dsimp only [S,zero_mul,zero_sub]
    rw [lap_lift_eq h2 hp,lift_mem f (interior_subset hp)]
    change -classicalLap _ p = f ⟨p,interior_subset hp⟩ + classicalLap scal p at e
    linarith
  · intro f p hp
    have e := P.zero_boundary (f+floorLap n) p hp
    rw [lift_mem _ hp.1] at e ⊢
    change scal p + P.solve _ ⟨p,hp.1⟩ = scal p
    rw [e,add_zero]

theorem linear_boxes_of_poisson (h : PoissonBoxes) : LinearBoxes := by
  intro n
  obtain ⟨P⟩ := h n
  obtain ⟨R⟩ := add_boundary P
  exact install_potential R

theorem weak_from_poisson (h : PoissonBoxes) :
    ∃ u : Point → ℝ, ContinuousOn u scalarHalfSpace ∧ WeakEquation u ∧
      (∀ p ∈ scalarHalfSpace, scal p ≤ u p ∧ u p ≤ upper p) ∧ S2 (withScalar u) ∧ S3 (withScalar u) :=
  weak_background (linear_boxes_of_poisson h)

theorem scalar_from_poisson (h : PoissonBoxes) (gain : PoissonGain) :
    ∃ u : Point → ℝ, ScalarData (withScalar u) ∧
      (∀ p ∈ scalarHalfSpace, scal p ≤ u p ∧ u p ≤ upper p) := by
  obtain ⟨u,hc,hw,hr,h2,h3⟩ := weak_from_poisson h
  have hs := smooth_of_linear_gain gain hc hw
  have hclass := hs.of_le two_le_infty
  have he := classical_of_weak hclass hw
  exact ⟨u,⟨hs,fun p hp => (residual_eq_slice u hclass p hp).symm.trans (he p hp),h2,h3⟩,hr⟩

end KWBoxLinear
