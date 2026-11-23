import A3JetWeakTesting
import A3SmoothCoreTools

noncomputable section
namespace KWA3LocalSmoothTests
open KWTargetPerturbation KWTargetEnergy KWRegularityImports
open KWA3CoreIBP KWA3SmoothCoreTools KWA3JetWeakTesting MeasureTheory Set
open scoped ContDiff Topology

/-- An interior test localizes a multiplier which need only be smooth on H.
The product is genuinely smooth on the entire ambient space because the test
vanishes on a neighborhood of every point outside its interior support. -/
theorem scalarTest_mul (b : Point → ℝ)
    (hb : ContDiffOn ℝ (∞ : WithTop ℕ∞) b halfSpace)
    (f : Point → ℝ) (hf : scalarTest f) :
    scalarTest (fun p => b p * f p) := by
  have ht : tsupport (fun p => b p * f p) ⊆ tsupport f := by
    apply closure_mono
    intro p hp hz
    exact hp (by simp [hz])
  refine ⟨?_,hf.2.1.of_isClosed_subset (isClosed_tsupport _) ht,ht.trans hf.2.2⟩
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases hp : p ∈ tsupport f
  · exact ((hb p (hf.2.2 hp)).contDiffAt (halfSpace_open.mem_nhds (hf.2.2 hp))).mul
      hf.1.contDiffAt
  · apply contDiffAt_const.congr_of_eventuallyEq
    filter_upwards [not_mem_tsupport_iff_eventuallyEq.mp hp] with q hq
    change f q = 0 at hq
    change b q * f q = 0
    rw [hq,mul_zero]

theorem D_mul_on (b : Point → ℝ)
    (hb : ContDiffOn ℝ (∞ : WithTop ℕ∞) b halfSpace)
    (f : Point → ℝ) (hf : scalarTest f) (i : Fin 4)
    (p : Point) (hp : p ∈ halfSpace) :
    D (fun q => b q * f q) i p = D b i p * f p + b p * D f i p := by
  have hbd := ((hb.differentiableOn (by simp)) p hp).differentiableAt
    (halfSpace_open.mem_nhds hp)
  have hfd := hf.1.differentiable (by simp) p
  unfold D
  rw [coordDeriv_eq_fderiv_at _ p i (hbd.mul hfd),
    coordDeriv_eq_fderiv_at _ p i hbd,coordDeriv_eq_fderiv_at _ p i hfd,
    fderiv_mul hbd hfd]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

theorem D_contDiffOn (b : Point → ℝ)
    (hb : ContDiffOn ℝ (∞ : WithTop ℕ∞) b halfSpace) (i : Fin 4) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (D b i) halfSpace := by
  apply (((contDiffOn_infty_iff_fderiv_of_isOpen halfSpace_open).mp hb).2.clm_apply
    (contDiffOn_const (c := coordinateVector i))).congr
  intro p hp
  exact (coordDeriv_eq_fderiv_at b p i
    (((hb.differentiableOn (by simp)) p hp).differentiableAt
      (halfSpace_open.mem_nhds hp)))

theorem scalarTest_derivative (f : Point → ℝ) (hf : scalarTest f) (i : Fin 4) :
    scalarTest (D f i) := by
  refine ⟨D_smooth f hf.1 i,D_compact f hf.1 hf.2.1 i,?_⟩
  have ht : tsupport (D f i) ⊆ tsupport f := by
    rw [D_eq_fderiv f hf.1 i]
    apply closure_minimal ?_ (isClosed_tsupport f)
    intro p hp
    by_contra hn
    exact hp (by simp [fderiv_of_not_mem_tsupport ℝ hn])
  exact ht.trans hf.2.2

theorem mul_test_memLp (b : Point → ℝ)
    (hb : ContDiffOn ℝ (∞ : WithTop ℕ∞) b halfSpace)
    (f : Point → ℝ) (hf : scalarTest f) :
    MemLp (fun p => b p * f p) 2 halfSpaceMeasure :=
  scalarTest_memLp _ (scalarTest_mul b hb f hf)

theorem height_mul_D_memLp (b : Point → ℝ)
    (hb : ContDiffOn ℝ (∞ : WithTop ℕ∞) b halfSpace)
    (f : Point → ℝ) (hf : scalarTest f) (i : Fin 4) :
    MemLp (fun p => p 3 * b p * D f i p) 2 halfSpaceMeasure := by
  exact mul_test_memLp (fun p => p 3 * b p)
    ((contDiff_apply ℝ ℝ 3).contDiffOn.mul hb) (D f i) (scalarTest_derivative f hf i)

theorem height_D_mul_memLp (b : Point → ℝ)
    (hb : ContDiffOn ℝ (∞ : WithTop ℕ∞) b halfSpace)
    (f : Point → ℝ) (hf : scalarTest f) (i : Fin 4) :
    MemLp (fun p => p 3 * D b i p * f p) 2 halfSpaceMeasure := by
  exact mul_test_memLp (fun p => p 3 * D b i p)
    ((contDiff_apply ℝ ℝ 3).contDiffOn.mul (D_contDiffOn b hb i)) f hf

end KWA3LocalSmoothTests
