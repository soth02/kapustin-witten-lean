import Core212

/-! Job 212: S3 for d* (uniform boundary limit on compact subsets of the ordinary boundary). -/
noncomputable section
namespace KWDataExist212
open KWTargetApproximation KWMinimumTarget
open scoped Topology

/-- Squared planar distance of a boundary point to the root (c,0). -/
noncomputable def A (c : ℝ) (q : KWTargetApproximation.BoundaryPoint) : ℝ := (q 1 - c)^2 + (q 2)^2

theorem A_nonneg (c : ℝ) (q : KWTargetApproximation.BoundaryPoint) : 0 ≤ A c q := by
  unfold A; positivity

theorem bm_sq (x w : ℝ) :
    ((KWComplexRootPotential.polynomial [((4:ℝ),(0:ℝ)),((-4:ℝ),(0:ℝ))] x w).re)^2 +
      ((KWComplexRootPotential.polynomial [((4:ℝ),(0:ℝ)),((-4:ℝ),(0:ℝ))] x w).im)^2 =
      ((x-4)^2+(w-0)^2)*((x-(-4))^2+(w-0)^2) := by
  simp [KWComplexRootPotential.polynomial, KWComplexRootPotential.factor, Complex.mul_re,
    Complex.mul_im]
  ring

theorem bm_eq (q : KWTargetApproximation.BoundaryPoint) :
    KWTargetApproximation.boundaryModulus dstar q = Real.sqrt (A 4 q * A (-4) q) := by
  show Real.sqrt (((KWComplexRootPotential.polynomial [((4:ℝ),(0:ℝ)),((-4:ℝ),(0:ℝ))] (q 1) (q 2)).re)^2 +
      ((KWComplexRootPotential.polynomial [((4:ℝ),(0:ℝ)),((-4:ℝ),(0:ℝ))] (q 1) (q 2)).im)^2) = _
  rw [bm_sq]
  simp only [A, sub_zero]

theorem U_extend (q : KWTargetApproximation.BoundaryPoint) (y : ℝ) :
    KWTargetApproximation.U dstar (KWTargetApproximation.extendPoint q y) =
      Real.log (y * (Real.sqrt (A 4 q + y^2) * Real.sqrt (A (-4) q + y^2))) := rfl

/-- Continuous extension of the S3 difference to y = 0. -/
noncomputable def G (y : ℝ) (q : KWTargetApproximation.BoundaryPoint) : ℝ :=
  Real.log (Real.sqrt (A 4 q + y^2) * Real.sqrt (A (-4) q + y^2)) -
    Real.log (Real.sqrt (A 4 q * A (-4) q))

theorem dstar_S3 : KWMinimumTarget.S3 dstar := by
  intro K hK hKsub
  have hApos : ∀ q ∈ K, 0 < A 4 q ∧ 0 < A (-4) q := by
    intro q hq
    have h' : 0 < KWTargetApproximation.boundaryModulus dstar q := hKsub hq
    rw [bm_eq, Real.sqrt_pos] at h'
    refine ⟨lt_of_le_of_ne (A_nonneg 4 q) (fun h => ?_), lt_of_le_of_ne (A_nonneg (-4) q) (fun h => ?_)⟩
    · rw [← h, zero_mul] at h'; exact lt_irrefl _ h'
    · rw [← h, mul_zero] at h'; exact lt_irrefl _ h'
  have hG0 : G 0 = fun _ => 0 := by
    funext q
    simp only [G]
    rw [Real.sqrt_mul (A_nonneg 4 q)]
    simp
  have hAc : ∀ c, Continuous (fun x : ℝ × KWTargetApproximation.BoundaryPoint => A c x.2) :=
    fun c => by unfold A; fun_prop
  have hcont : ContinuousOn (fun x : ℝ × KWTargetApproximation.BoundaryPoint => G x.1 x.2)
      (Set.univ ×ˢ K) := by
    show ContinuousOn (fun x : ℝ × KWTargetApproximation.BoundaryPoint =>
      Real.log (Real.sqrt (A 4 x.2 + x.1^2) * Real.sqrt (A (-4) x.2 + x.1^2)) -
        Real.log (Real.sqrt (A 4 x.2 * A (-4) x.2))) _
    apply ContinuousOn.sub
    · apply ContinuousOn.log
      · exact ((((hAc 4).add (continuous_fst.pow 2)).sqrt).mul
          (((hAc (-4)).add (continuous_fst.pow 2)).sqrt)).continuousOn
      · rintro ⟨y, q⟩ ⟨-, hq⟩
        have h := hApos q hq
        exact (mul_pos (Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg h.1 (sq_nonneg y)))
          (Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg h.2 (sq_nonneg y)))).ne'
    · apply ContinuousOn.log
      · exact (((hAc 4).mul (hAc (-4))).sqrt).continuousOn
      · rintro ⟨y, q⟩ ⟨-, hq⟩
        have h := hApos q hq
        exact (Real.sqrt_pos.2 (mul_pos h.1 h.2)).ne'
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hc2 : Continuous ((fun x : ℝ × KWTargetApproximation.BoundaryPoint => G x.1 x.2) ∘
      (fun x : ℝ × K => (x.1, (x.2 : KWTargetApproximation.BoundaryPoint)))) :=
    hcont.comp_continuous (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
      (fun x => ⟨trivial, x.2.2⟩)
  have hcK : ContinuousOn (Function.uncurry (fun (y : ℝ) (q : K) => G y q)) (Set.univ ×ˢ Set.univ) :=
    hc2.continuousOn
  have hTK : TendstoUniformly (fun (y : ℝ) (q : K) => G y q) (fun (q : K) => G 0 q) (𝓝 0) :=
    ContinuousOn.tendstoUniformly (f := fun (y : ℝ) (q : K) => G y q) (x := (0:ℝ))
      (U := Set.univ) Filter.univ_mem hcK
  have hT : TendstoUniformlyOn G (G 0) (𝓝 0) K :=
    tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr hTK
  rw [hG0] at hT
  have hT' : TendstoUniformlyOn G (fun _ => 0) (𝓝[>] 0) K := fun u hu => nhdsWithin_le_nhds (hT u hu)
  refine hT'.congr ?_
  filter_upwards [self_mem_nhdsWithin] with y hy q hq
  have hy' : (0:ℝ) < y := hy
  have h := hApos q hq
  show G y q = KWTargetApproximation.U dstar (KWTargetApproximation.extendPoint q y) -
    Real.log (y * KWTargetApproximation.boundaryModulus dstar q)
  have h1 : 0 < Real.sqrt (A 4 q + y^2) * Real.sqrt (A (-4) q + y^2) :=
    mul_pos (Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg h.1 (sq_nonneg y)))
      (Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg h.2 (sq_nonneg y)))
  have h2 : 0 < Real.sqrt (A 4 q * A (-4) q) := Real.sqrt_pos.2 (mul_pos h.1 h.2)
  rw [U_extend, bm_eq, Real.log_mul hy'.ne' h1.ne', Real.log_mul hy'.ne' h2.ne']
  simp only [G]
  ring

/-- All four clauses at review-203 scope except S1, plus not S1. -/
theorem dstar_package : KWTargetApproximation.ValidData dstar ∧ KWMinimumTarget.ScalarSmooth dstar ∧
    KWMinimumTarget.S2 dstar ∧ KWMinimumTarget.S3 dstar ∧ ¬ KWMinimumTarget.S1 dstar :=
  ⟨dstar_valid, dstar_smooth, dstar_S2, dstar_S3, not_S1⟩

end KWDataExist212
