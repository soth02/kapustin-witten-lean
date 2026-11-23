import Bounds437
set_option autoImplicit false
noncomputable section
namespace KWBarrier437
open KWDataExist212 KWTargetApproximation KWMinimumTarget
open scoped Topology

theorem upper_U_extend (q : BoundaryPoint) (y : ℝ) :
 U (withScalar upper) (extendPoint q y) =
 Real.log (y * (Real.sqrt (A 4 q + y^2) * Real.sqrt (A (-4) q + y^2) + y^2/3)) := rfl

/-- Continuous extension of the S3 difference to y = 0. -/
noncomputable def Gplus (y : ℝ) (q : KWTargetApproximation.BoundaryPoint) : ℝ :=
  Real.log (Real.sqrt (A 4 q + y^2) * Real.sqrt (A (-4) q + y^2) + y^2/3) -
    Real.log (Real.sqrt (A 4 q * A (-4) q))

theorem upper_S3 : KWMinimumTarget.S3 (withScalar upper) := by
  intro K hK hKsub
  have hApos : ∀ q ∈ K, 0 < A 4 q ∧ 0 < A (-4) q := by
    intro q hq
    have h' : 0 < KWTargetApproximation.boundaryModulus dstar q := hKsub hq
    rw [bm_eq, Real.sqrt_pos] at h'
    refine ⟨lt_of_le_of_ne (A_nonneg 4 q) (fun h => ?_), lt_of_le_of_ne (A_nonneg (-4) q) (fun h => ?_)⟩
    · rw [← h, zero_mul] at h'; exact lt_irrefl _ h'
    · rw [← h, mul_zero] at h'; exact lt_irrefl _ h'
  have hGplus0 : Gplus 0 = fun _ => 0 := by
    funext q
    simp only [Gplus]
    rw [Real.sqrt_mul (A_nonneg 4 q)]
    simp
  have hAc : ∀ c, Continuous (fun x : ℝ × KWTargetApproximation.BoundaryPoint => A c x.2) :=
    fun c => by unfold A; fun_prop
  have hcont : ContinuousOn (fun x : ℝ × KWTargetApproximation.BoundaryPoint => Gplus x.1 x.2)
      (Set.univ ×ˢ K) := by
    show ContinuousOn (fun x : ℝ × KWTargetApproximation.BoundaryPoint =>
      Real.log (Real.sqrt (A 4 x.2 + x.1^2) * Real.sqrt (A (-4) x.2 + x.1^2) + x.1^2/3) -
        Real.log (Real.sqrt (A 4 x.2 * A (-4) x.2))) _
    apply ContinuousOn.sub
    · apply ContinuousOn.log
      · exact (((((hAc 4).add (continuous_fst.pow 2)).sqrt).mul
          (((hAc (-4)).add (continuous_fst.pow 2)).sqrt)).add ((continuous_fst.pow 2).div_const 3)).continuousOn
      · rintro ⟨y, q⟩ ⟨-, hq⟩
        have h := hApos q hq
        exact (add_pos_of_pos_of_nonneg (mul_pos (Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg h.1 (sq_nonneg y)))
          (Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg h.2 (sq_nonneg y)))) (by positivity)).ne'
    · apply ContinuousOn.log
      · exact (((hAc 4).mul (hAc (-4))).sqrt).continuousOn
      · rintro ⟨y, q⟩ ⟨-, hq⟩
        have h := hApos q hq
        exact (Real.sqrt_pos.2 (mul_pos h.1 h.2)).ne'
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hc2 : Continuous ((fun x : ℝ × KWTargetApproximation.BoundaryPoint => Gplus x.1 x.2) ∘
      (fun x : ℝ × K => (x.1, (x.2 : KWTargetApproximation.BoundaryPoint)))) :=
    hcont.comp_continuous (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
      (fun x => ⟨trivial, x.2.2⟩)
  have hcK : ContinuousOn (Function.uncurry (fun (y : ℝ) (q : K) => Gplus y q)) (Set.univ ×ˢ Set.univ) :=
    hc2.continuousOn
  have hTK : TendstoUniformly (fun (y : ℝ) (q : K) => Gplus y q) (fun (q : K) => Gplus 0 q) (𝓝 0) :=
    ContinuousOn.tendstoUniformly (f := fun (y : ℝ) (q : K) => Gplus y q) (x := (0:ℝ))
      (U := Set.univ) Filter.univ_mem hcK
  have hT : TendstoUniformlyOn Gplus (Gplus 0) (𝓝 0) K :=
    tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr hTK
  rw [hGplus0] at hT
  have hT' : TendstoUniformlyOn Gplus (fun _ => 0) (𝓝[>] 0) K := fun u hu => nhdsWithin_le_nhds (hT u hu)
  refine hT'.congr ?_
  filter_upwards [self_mem_nhdsWithin] with y hy q hq
  have hy' : (0:ℝ) < y := hy
  have h := hApos q hq
  show Gplus y q = KWTargetApproximation.U (withScalar upper) (KWTargetApproximation.extendPoint q y) -
    Real.log (y * KWTargetApproximation.boundaryModulus dstar q)
  have h1 : 0 < Real.sqrt (A 4 q + y^2) * Real.sqrt (A (-4) q + y^2) + y^2/3 :=
    add_pos_of_pos_of_nonneg (mul_pos (Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg h.1 (sq_nonneg y)))
      (Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg h.2 (sq_nonneg y)))) (by positivity)
  have h2 : 0 < Real.sqrt (A 4 q * A (-4) q) := Real.sqrt_pos.2 (mul_pos h.1 h.2)
  rw [upper_U_extend, bm_eq, Real.log_mul hy'.ne' h1.ne', Real.log_mul hy'.ne' h2.ne']
  simp only [Gplus]
  ring


theorem S3_of_sandwich (u : KWCoordinateLaplacian.Point → ℝ)
    (hs : ∀ p, 0 < p.2.2 → scal p ≤ u p ∧ u p ≤ upper p) : S3 (withScalar u) := by
  intro K hK hKsub
  have hlo := KWDataExist212.dstar_S3 K hK hKsub
  have hhi := upper_S3 K hK hKsub
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro eps heps
  have hl := Metric.tendstoUniformlyOn_iff.mp hlo eps heps
  have hh := Metric.tendstoUniformlyOn_iff.mp hhi eps heps
  filter_upwards [hl, hh, self_mem_nhdsWithin] with y hyl hyh hy q hq
  have hypos : (0:ℝ) < y := hy
  have h := hs (q 1,q 2,y) hypos
  have h1 := hyl q hq
  have h2 := hyh q hq
  rw [Real.dist_eq, zero_sub, abs_neg] at h1 h2 ⊢
  apply abs_lt.mpr
  have hl1 := (abs_lt.mp h1).1
  have hh2 := (abs_lt.mp h2).2
  change -eps < u (q 1,q 2,y)-Real.log (y*boundaryModulus dstar q) ∧
    u (q 1,q 2,y)-Real.log (y*boundaryModulus dstar q) < eps
  change -eps < scal (q 1,q 2,y)-Real.log (y*boundaryModulus dstar q) at hl1
  change upper (q 1,q 2,y)-Real.log (y*boundaryModulus dstar q) < eps at hh2
  constructor <;> linarith

theorem scalarData_of_sandwich (u : KWCoordinateLaplacian.Point → ℝ)
    (hm : ScalarSmooth (withScalar u)) (h1 : S1 (withScalar u))
    (hs : ∀ p, 0 < p.2.2 → scal p ≤ u p ∧ u p ≤ upper p) : ScalarData (withScalar u) :=
  ⟨hm, h1, S2_of_sandwich u hs, S3_of_sandwich u hs⟩

theorem scalarData_consumer (hE : E) : ∃ d : Data, ValidData d ∧ ScalarData d := by
  rcases hE with ⟨u,hm,h1,hs⟩
  apply KWDataExist212.reduction
  exact ⟨u, hm, h1, S2_of_sandwich u hs, S3_of_sandwich u hs⟩

end KWBarrier437
