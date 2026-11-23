import Geometry677
set_option autoImplicit false
noncomputable section
namespace KWHBar677
open KWCoordinateLaplacian KWTargetApproximation KWMinimumTarget KWScalarEnd124
open Filter Set
open scoped Topology

theorem plane_continuous : Continuous (fun p : Point => (![0,p.1,p.2.1] : BoundaryPoint)) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  · exact continuous_const
  · exact continuous_fst
  · exact continuous_snd.fst

theorem s3_patch_limit (d : Data) (hs : S3 d) (q : Point) (hy : q.2.2 = 0)
    (hb : 0 < boundaryModulus d ![0,q.1,q.2.1]) :
    Tendsto (fun p : Point => d.scalar p -
      Real.log (p.2.2 * boundaryModulus d ![0,p.1,p.2.1]))
      (𝓝[{p : Point | 0 < p.2.2}] q) (𝓝 0) := by
  let j : Point → BoundaryPoint := fun p => ![0,p.1,p.2.1]
  have hj : Continuous j := plane_continuous
  have ho : IsOpen (KWTargetBoundary.ordinaryBoundary d) :=
    isOpen_lt continuous_const (boundaryModulus_continuous d)
  obtain ⟨K, hKc, hKq, hKo⟩ := exists_compact_subset ho hb
  have ht : Tendsto (fun p : Point => p.2.2)
      (𝓝[{p : Point | 0 < p.2.2}] q) (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [hy] using
        ((continuous_snd.snd : Continuous (fun p : Point => p.2.2)).tendsto q).mono_left nhdsWithin_le_nhds
    · exact eventually_mem_nhdsWithin
  have hk : Tendsto j (𝓝[{p : Point | 0 < p.2.2}] q) (𝓟 K) := by
    apply tendsto_principal.mpr
    exact ((hj.tendsto q).eventually (mem_interior_iff_mem_nhds.mp hKq)).filter_mono nhdsWithin_le_nhds
  have hu := (tendsto_prod_principal_iff.mpr (hs K hKc hKo)).comp (ht.prodMk hk)
  simpa [j, Function.comp_def, U, extendPoint, KWScalarCoordinateBridge.liftSpatial,
    KWScalarCoordinateBridge.spatialPoint] using hu

theorem scalar_difference_limit (d : Data) (hs : S3 d) (q : Point) (hy : q.2.2 = 0)
    (hb : 0 < boundaryModulus d ![0,q.1,q.2.1]) (ht : 0 < q.1^2+q.2.1^2) :
    Tendsto (fun p : Point => d.scalar p - u2 p.1 p.2.1 p.2.2)
      (𝓝[{p : Point | 0 < p.2.2}] q)
      (𝓝 (Real.log (boundaryModulus d ![0,q.1,q.2.1]) - Real.log (q.1^2+q.2.1^2))) := by
  let b : Point → ℝ := fun p => boundaryModulus d ![0,p.1,p.2.1]
  let c : Point → ℝ := fun p => p.1^2+p.2.1^2+4*p.2.2^2/3
  have hbcont : Continuous b := (boundaryModulus_continuous d).comp plane_continuous
  have hccont : Continuous c := by dsimp [c]; fun_prop
  have hcq : c q = q.1^2+q.2.1^2 := by simp [c, hy]
  have hbq : b q ≠ 0 := ne_of_gt hb
  have hcq0 : c q ≠ 0 := by rw [hcq]; exact ht.ne'
  have hl := (s3_patch_limit d hs q hy hb).add
    (((hbcont.continuousAt.log hbq).tendsto.sub
      (hccont.continuousAt.log hcq0).tendsto).mono_left nhdsWithin_le_nhds)
  simp only [zero_add, hcq] at hl
  apply hl.congr'
  have hbn : ∀ᶠ p in 𝓝[{p : Point | 0 < p.2.2}] q, b p ≠ 0 :=
    (hbcont.continuousAt.eventually_ne hbq).filter_mono nhdsWithin_le_nhds
  have hcn : ∀ᶠ p in 𝓝[{p : Point | 0 < p.2.2}] q, c p ≠ 0 :=
    (hccont.continuousAt.eventually_ne hcq0).filter_mono nhdsWithin_le_nhds
  filter_upwards [hbn, hcn, eventually_mem_nhdsWithin] with p hbp hcp hyp
  have hyp0 : p.2.2 ≠ 0 := ne_of_gt hyp
  have he : u2 p.1 p.2.1 p.2.2 = Real.log (p.2.2 * c p) := by
    unfold u2 c
    congr 1
    ring
  rw [he, Real.log_mul hyp0 hcp, Real.log_mul hyp0 hbp]
  dsimp [b]
  ring

end KWHBar677
