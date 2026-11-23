import KWBoxIteration

noncomputable section
open Set Filter KWCoordinateLaplacian KWMinimumTarget KWDataExist212 KWBarrier437 KWEJoin467 KWRLap453 KWScalarBox
open scoped Topology
namespace KWBoxLinear

private theorem one_step {n : ℕ} (R : Solver n) (u v : Field n)
    (hu : InRange u) (hv : InRange v) (ur : Reg 1 u) (vr : Reg 1 v) (x : domain n) :
    R.solve (rhs u) x ≤ R.solve (rhs v) x + (7/16)*dist u v := by
  let C : ℝ := (7/16)*dist u v
  have hC : 0 ≤ C := mul_nonneg (by norm_num) dist_nonneg
  let U := lift (R.solve (rhs u))
  let W := lift (R.solve (rhs v))
  obtain ⟨h2u,eu⟩ := R.classical _ (rhs_reg ur)
  obtain ⟨h2v,ev⟩ := R.classical _ (rhs_reg vr)
  have upper := maximum (compact_box (step n)) V U (fun p => W p+C)
    (lift_cont _) ((lift_cont _).add continuousOn_const) h2u (h2v.add contDiffOn_const)
    (fun p hp => by
      dsimp [U,W]
      rw [R.boundary _ p hp,R.boundary _ p hp]
      linarith)
    (fun p _ => potential_nonneg p) (by
      intro p hp
      have hz := interior_subset hp
      let z : domain n := ⟨p,hz⟩
      have hdist := source_dist (in_half n hz) (hu z) (hv z)
      have he : |u z-v z| ≤ dist u v := by
        simpa only [Real.dist_eq] using (ContinuousMap.dist_apply_le_dist (f := u) (g := v) z)
      have hab := (le_abs_self _).trans (hdist.trans
        (mul_le_mul_of_nonneg_left he (mul_nonneg (by norm_num) (potential_nonneg p))))
      have e1 := eu p hp
      have e2 := ev p hp
      rw [lift_mem (rhs u) hz] at e1
      rw [lift_mem (rhs v) hz] at e2
      change V p*U p-classicalLap U p = source p (u z) at e1
      change V p*W p-classicalLap W p = source p (v z) at e2
      rw [lap_add_const h2v hp C]
      dsimp only [C]
      linarith)
  simpa only [U,W,lift_mem _ x.property] using upper x x.property

theorem contraction_step {n : ℕ} (R : Solver n) {u v : Field n}
    (hu : InRange u) (hv : InRange v) (ur : Reg 1 u) (vr : Reg 1 v) :
    dist (R.solve (rhs u)) (R.solve (rhs v)) ≤ (7/16)*dist u v := by
  apply (ContinuousMap.dist_le (mul_nonneg (by norm_num) dist_nonneg)).mpr
  intro x
  rw [Real.dist_eq,abs_le]
  have h1 := one_step R u v hu hv ur vr x
  have h2 := one_step R v u hv hu vr ur x
  rw [dist_comm v u] at h2
  constructor <;> linarith

noncomputable def iter {n : ℕ} (R : Solver n) : ℕ → Field n
  | 0 => floorField n
  | k+1 => R.solve (rhs (iter R k))

theorem iter_valid {n : ℕ} (R : Solver n) (k : ℕ) :
    InRange (iter R k) ∧ Reg 1 (iter R k) := by
  induction k with
  | zero => exact ⟨floor_range n,floor_reg n⟩
  | succ k ih => exact ⟨maps_range R ih.1 ih.2,R.initialGain _⟩

theorem increments {n : ℕ} (R : Solver n) (k : ℕ) :
    dist (iter R k) (iter R (k+1)) ≤ dist (iter R 0) (iter R 1)*(7/16)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have a := iter_valid R k
    have b := iter_valid R (k+1)
    have h := (contraction_step R a.1 b.1 a.2 b.2).trans
      (mul_le_mul_of_nonneg_left ih (by norm_num))
    rw [pow_succ]
    convert h using 1
    ring

/-- The iteration converges in the box sup norm with an explicit tail bound.
Its limit satisfies the original nonlinear equation pointwise in the interior. -/
theorem solution {n : ℕ} (R : Solver n) :
    ∃ u : Field n, TrappedOn (domain n) (lift u) ∧
      (∀ p ∈ domain n \ interior (domain n), lift u p = scal p) ∧
      Tendsto (iter R) atTop (𝓝 u) ∧
      ∀ k : ℕ, dist (iter R k) u ≤ dist (iter R 0) (iter R 1)*(7/16)^k/(1-7/16) := by
  let f := iter R
  have hq : (7/16:ℝ) < 1 := by norm_num
  have c := cauchySeq_of_le_geometric (7/16) _ hq (increments R)
  obtain ⟨u,hu⟩ := cauchySeq_tendsto_of_complete c
  have tail := dist_le_of_le_geometric_of_tendsto (7/16) _ hq (increments R) hu
  have hT := ((R.stable.comp (rhs_cont n)).continuousAt (x := u)).tendsto.comp hu
  have hu' := hu.comp (tendsto_add_atTop_nat 1)
  have eq : R.solve (rhs u) = u := tendsto_nhds_unique hT hu'
  have hu1 : Reg 1 u := eq ▸ R.initialGain (rhs u)
  obtain ⟨h2,he⟩ := R.classical (rhs u) (rhs_reg hu1)
  rw [eq] at h2 he
  have range : InRange u := by
    intro x
    have hx := (continuous_eval_const x).continuousAt.tendsto.comp hu
    exact isClosed_Icc.mem_of_tendsto hx (Eventually.of_forall fun k => (iter_valid R k).1 x)
  refine ⟨u,⟨lift_cont _,h2,?_,?_⟩,?_,hu,tail⟩
  · intro p hp
    have e := he p hp
    have hx := interior_subset hp
    rw [lift_mem (rhs u) hx] at e
    change V p*lift u p-classicalLap (lift u) p = source p (u ⟨p,hx⟩) at e
    rw [← lift_mem u hx] at e
    unfold source at e
    unfold KWEJoin467.residual
    linarith
  · intro p hp
    simpa only [lift_mem _ hp] using range ⟨p,hp⟩
  · intro p hp
    simpa only [eq] using R.boundary (rhs u) p hp

theorem finite_boxes (h : LinearBoxes) (n : ℕ) : ∃ u : Point → ℝ, TrappedOn (box (step n)) u := by
  obtain ⟨R⟩ := h n
  obtain ⟨u,ht,_⟩ := solution R
  exact ⟨lift u,ht⟩

theorem weak_background (h : LinearBoxes) :
    ∃ u : Point → ℝ, ContinuousOn u scalarHalfSpace ∧ WeakEquation u ∧
      (∀ p ∈ scalarHalfSpace, KWDataExist212.scal p ≤ u p ∧ u p ≤ upper p) ∧
      S2 (withScalar u) ∧ S3 (withScalar u) :=
  weak_background_of_boxes (finite_boxes h)

end KWBoxLinear
