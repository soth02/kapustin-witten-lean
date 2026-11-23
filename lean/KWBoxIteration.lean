import KWBoxShift
import KWBoxMaximum
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
open Set Filter KWCoordinateLaplacian KWMinimumTarget KWDataExist212 KWBarrier437 KWEJoin467 KWRLap453 KWScalarBox
open scoped Topology ContDiff
namespace KWBoxLinear

def domain (n : ℕ) := box (step n)
instance (n : ℕ) : CompactSpace (domain n) := isCompact_iff_compactSpace.mp (compact_box _)
abbrev Field (n : ℕ) := C(domain n, ℝ)

theorem in_half (n : ℕ) : domain n ⊆ scalarHalfSpace := box_in_half (step_pos n)

noncomputable def lift {n : ℕ} (f : Field n) (p : Point) : ℝ := by
  classical
  exact if h : p ∈ domain n then f ⟨p,h⟩ else 0

@[simp] theorem lift_mem {n : ℕ} (f : Field n) {p : Point} (hp : p ∈ domain n) :
    lift f p = f ⟨p,hp⟩ := dif_pos hp

theorem lift_cont {n : ℕ} (f : Field n) : ContinuousOn (lift f) (domain n) := by
  rw [continuousOn_iff_continuous_restrict]
  change Continuous (fun x : domain n => lift f x)
  simpa only [lift_mem _ (Subtype.property _)] using f.continuous

noncomputable def floorField (n : ℕ) : Field n :=
  ⟨fun x => scal x,continuousOn_iff_continuous_restrict.mp (floor_contDiffOn.continuousOn.mono (in_half n))⟩

noncomputable def rhs {n : ℕ} (f : Field n) : Field n :=
  ⟨fun x => source x (f x),by
    have h := continuousOn_iff_continuous_restrict.mp (source_cont (in_half n) (lift_cont f))
    change Continuous (fun x : domain n => source x (lift f x)) at h
    simpa only [lift_mem _ (Subtype.property _)] using h⟩

theorem rhs_cont (n : ℕ) : Continuous (@rhs n) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have e : Continuous (fun z : Field n × domain n => z.1 z.2) := continuous_eval
  have v := continuousOn_iff_continuous_restrict.mp (potential_smooth.continuousOn.mono (in_half n))
  have q := continuousOn_iff_continuous_restrict.mp (coefficient_smooth.continuousOn.mono (in_half n))
  exact ((v.comp continuous_snd).mul e).add ((q.comp continuous_snd).mul
    (Real.continuous_exp.comp (continuous_const.mul e)))

def Reg {n : ℕ} (k : ℕ) (f : Field n) := ContDiffOn ℝ k (lift f) (interior (domain n))
def InRange {n : ℕ} (f : Field n) := ∀ x : domain n, f x ∈ Icc (scal x) (upper x)

theorem floor_reg (n : ℕ) : Reg 1 (floorField n) := by
  apply ((floor_contDiffOn.mono (interior_subset.trans (in_half n))).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)).congr
  intro p hp
  exact lift_mem _ (interior_subset hp)

theorem floor_range (n : ℕ) : InRange (floorField n) :=
  fun x => ⟨le_rfl,(upper_bounds x (in_half n x.property)).1⟩

theorem rhs_reg {n : ℕ} {f : Field n} (hf : Reg 1 f) : Reg 1 (rhs f) := by
  apply (source_reg (interior_subset.trans (in_half n)) hf).congr
  intro p hp
  rw [lift_mem _ (interior_subset hp), lift_mem _ (interior_subset hp)]
  rfl

/-- A linear Dirichlet problem in the forcing with the fixed lower-barrier boundary values.
The map is affine because the boundary values can be nonzero. Only interior regularity is used. -/
structure Solver (n : ℕ) where
  solve : Field n → Field n
  stable : Continuous solve
  initialGain : ∀ f, Reg 1 (solve f)
  classical : ∀ f, Reg 1 f → Reg 2 (solve f) ∧
    ∀ p ∈ interior (domain n), V p * lift (solve f) p-classicalLap (lift (solve f)) p = lift f p
  boundary : ∀ f p, p ∈ domain n \ interior (domain n) → lift (solve f) p = scal p

def LinearBoxes : Prop := ∀ n : ℕ, Nonempty (Solver n)

theorem lap_add_const {S : Set Point} {f : Point → ℝ} (h : ContDiffOn ℝ 2 f (interior S))
    {p : Point} (hp : p ∈ interior S) (c : ℝ) :
    classicalLap (fun x => f x + c) p = classicalLap f p := by
  have hs := rlap isOpen_interior (h.add contDiffOn_const (g := fun _ => c)) hp
  have hr := rlap isOpen_interior h hp
  have hc := rlap isOpen_interior (contDiffOn_const (c := c) : ContDiffOn ℝ 2 _ (interior S)) hp
  rw [← hs.1,KWCoordinateLaplacian.laplacian_add hr.2 hc.2,hr.1,hc.1]
  simp [classicalLap]

theorem maps_range {n : ℕ} (R : Solver n) {u : Field n} (hu : InRange u) (hs : Reg 1 u) :
    InRange (R.solve (rhs u)) := by
  let g := R.solve (rhs u)
  obtain ⟨h2,he⟩ := R.classical _ (rhs_reg hs)
  have sub := interior_subset.trans (in_half n)
  have lo := maximum (compact_box (step n)) V scal (lift g)
    (floor_contDiffOn.continuousOn.mono (in_half n)) (lift_cont g)
    ((floor_contDiffOn.of_le two_le_infty).mono sub) h2
    (fun p hp => (R.boundary _ p hp).ge) (fun p _ => potential_nonneg p) (by
      intro p hp
      rw [he p hp,lift_mem _ (interior_subset hp)]
      let x : domain n := ⟨p,interior_subset hp⟩
      have hm := (source_pair (sub hp) le_rfl (hu x).1 (hu x).2).1
      have hstrict := floor_strict_sub p (sub hp)
      change 0 ≤ source p (u x)-source p (scal p) at hm
      change _ ≤ source p (u x)
      unfold KWEJoin467.residual at hstrict
      unfold source at hm ⊢
      linarith)
  have hi := maximum (compact_box (step n)) V (lift g) upper (lift_cont g)
    (upper_contDiffOn.continuousOn.mono (in_half n)) h2
    ((upper_contDiffOn.of_le two_le_infty).mono sub)
    (fun p hp => (R.boundary _ p hp).le.trans (upper_bounds p (in_half n hp.1)).1)
    (fun p _ => potential_nonneg p) (by
      intro p hp
      rw [he p hp,lift_mem _ (interior_subset hp)]
      let x : domain n := ⟨p,interior_subset hp⟩
      have hm := (source_pair (sub hp) (hu x).1 (hu x).2 le_rfl).1
      have hstrict := ceiling_strict_super p (sub hp)
      change 0 ≤ source p (upper p)-source p (u x) at hm
      change source p (u x) ≤ _
      unfold KWEJoin467.residual at hstrict
      unfold source at hm ⊢
      linarith)
  exact fun x => by simpa only [g,lift_mem _ x.property] using And.intro (lo x x.property) (hi x x.property)

end KWBoxLinear
