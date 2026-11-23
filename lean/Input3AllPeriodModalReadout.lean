import Input3AllPeriodCoefficientDerivative
import Input3AllPeriodHeightDerivative
import MWLitSpModeOdeIffLphysSlabLean805

open Set MeasureTheory CubeOrthogonality1160 KWTargetPerturbation KWFmu370 KWMW268 KWGraph545
open Input3SourceModes (coord)
open Input3PhysicalKernel (pt pt_height)
open Input3OriginalProjectors (slice_cont band)
open Input3ModeCommutation (slot slot_cont)
open MWLitSpModeContract784 (cast24)
open MWLitLprimePhysicalLinearMap772
open GmOffDiagSym159 (cR)
open scoped BigOperators Matrix
set_option autoImplicit false
noncomputable section
namespace Input3AllPeriodSeparation

/-- Extract the amplitude of the positive physical wave using its conjugate character. -/
def profile (k : ℕ) (U : Point → St) (s : ℝ) (n : Label) : Fin 24 → ℂ :=
  fun l => chartCoefficient k U s l (-n)

theorem profile_height (k : ℕ) (U : Point → St) (hU : ContDiffOn ℝ 1 U KWMW272.Slab)
    {s : ℝ} (hs : s ∈ band) (n : Label) :
    HasDerivAt (fun t => profile k U t n) (profile k (slot U 3) s n) s :=
  hasDerivAt_pi.mpr fun l => height_extraction k U hU hs l (-n)

theorem profile_tangent (k : ℕ) (U : Point → St) (hU : ContDiffOn ℝ 1 U KWMW272.Slab)
    (hp : PeriodicInterior k U) {s : ℝ} (hs : s ∈ band) (n : Label) (j : Fin 3) :
    profile k (slot U j.castSucc) s n = (Complex.I*(Input3AllPeriod.frequency k n j:ℂ)) • profile k U s n := by
  ext l
  change chartCoefficient k _ _ _ _ = _ * chartCoefficient k _ _ _ _
  rw [tangent_extraction k U hU hp hs l (-n) j]
  unfold Input3AllPeriod.frequency
  simp only [Pi.neg_apply]
  push_cast
  ring

theorem coefficient_sum {ι : Type*} [Fintype ι] {a : ℝ} (f : ι → Space → ℂ)
    (hf : ∀ i, Continuous (f i)) (n : Label) :
    coefficient a (fun x => ∑ i, f i x) n = ∑ i, coefficient a (f i) n := by
  unfold coefficient
  simp_rw [Finset.mul_sum]
  rw [integral_finset_sum _ (fun i _ => integrableOn_Q_of_continuous _ ((continuous_phase a n).mul (hf i)))]
  rw [Finset.mul_sum]

theorem coefficient_mul {a : ℝ} (z : ℂ) (f : Space → ℂ) (n : Label) :
    coefficient a (fun x => z*f x) n = z*coefficient a f n := by
  unfold coefficient
  simp_rw [show ∀ x : Space, phase a n x * (z*f x) = z*(phase a n x*f x) from fun _ => by ring]
  rw [integral_const_mul]
  ring

theorem profile_matrix (k : ℕ) (B : Matrix (Fin 24) (Fin 24) ℚ) (A : St →ₗ[ℝ] St)
    (h : ∀ v, KWXprimeU0.flat (A v) = (cast24 B).mulVec (KWXprimeU0.flat v))
    (U : Point → St) (hU : ContinuousOn U KWMW272.Slab) {s : ℝ} (hs : s ∈ band) (n : Label) :
    profile k (fun p => A (U p)) s n = (cR B).mulVec (profile k U s n) := by
  funext l
  have hc (j : Fin 24) : Continuous (fun x => coord j (U (pt x s))) :=
    (coord j).continuous.comp (slice_cont U hU hs)
  have eq (x : Space) : coord l (A (U (pt x s))) = ∑ j, cR B l j*coord j (U (pt x s)) := by
    change ((KWXprimeU0.flat (A (U (pt x s))) l:ℝ):ℂ) = _
    rw [h]
    change ((∑ j, cast24 B l j * KWXprimeU0.flat _ j :ℝ):ℂ) = _
    push_cast
    rfl
  change coefficient _ _ _ = _
  simp_rw [eq]
  rw [coefficient_sum _ (fun i => continuous_const.mul (hc i))]
  simp only [coefficient_mul]
  rfl

/-- The forcing Fourier coefficients are computed from the literal differential
expression on the original chart. All four Cartesian derivative slots occur. -/
theorem profile_physical (k : ℕ) (U : Point → St) (hU : ContDiffOn ℝ 1 U KWMW272.Slab)
    {s : ℝ} (hs : s ∈ band) (n : Label) :
    profile k (lphysSlab U) s n = (∑ i, (cR (KWXprimeU0.M i)).mulVec (profile k (slot U i) s n)) +
      ((s⁻¹:ℝ):ℂ) • (cR KWXprimeU0.B1).mulVec (profile k U s n) := by
  let A (i : Fin 4) (p : Point) := Mop i (slot U i p)
  let B (p : Point) := B1op (U p)
  have ha (i : Fin 4) : ContinuousOn (A i) KWMW272.Slab :=
    (continuous_lin (Mop i)).comp_continuousOn (slot_cont U hU i)
  have hb : ContinuousOn B KWMW272.Slab := (continuous_lin B1op).comp_continuousOn hU.continuousOn
  have ae (i : Fin 4) : profile k (A i) s n = _ :=
    profile_matrix k _ _ (MWLitSpModeOdeIffLphysSlabLean805.flat_Mop i) _ (slot_cont U hU _) hs n
  have be : profile k B s n = _ :=
    profile_matrix k _ _ MWLitSpModeOdeIffLphysSlabLean805.flat_B1op U hU.continuousOn hs n
  simp_rw [← ae]
  rw [← be]
  ext l
  let f (i : Fin 4) (x : Space) := coord l (A i (pt x s))
  let g (x : Space) := coord l (B (pt x s))
  have cf (i : Fin 4) : Continuous (f i) := (coord l).continuous.comp (slice_cont _ (ha i) hs)
  have cg : Continuous g := (coord l).continuous.comp (slice_cont _ hb hs)
  have eq (x : Space) : coord l (lphysSlab U (pt x s)) = (∑ i, f i x) + ((s⁻¹:ℝ):ℂ)*g x := by
    simp only [lphysSlab,Jop_apply,pt_height,map_add,map_smul,map_sum,Complex.real_smul]
    rfl
  change coefficient (a k) _ (-n) = _
  simp_rw [eq]
  have add (v w : Space → ℂ) (cv : Continuous v) (cw : Continuous w) :
      coefficient (a k) (fun r => v r + w r) (-n) = coefficient (a k) v (-n) + coefficient (a k) w (-n) := by
    unfold coefficient
    simp_rw [mul_add]
    rw [integral_add (integrableOn_Q_of_continuous _ ((continuous_phase _ _).mul cv))
      (integrableOn_Q_of_continuous _ ((continuous_phase _ _).mul cw)),mul_add]
  rw [add _ _ (continuous_finset_sum _ (fun i _ => cf i)) (continuous_const.mul cg),
    coefficient_sum _ cf,coefficient_mul]
  simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rfl

end Input3AllPeriodSeparation
