import CoreDifferential717
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
The ordinary scalar gradient completion H0 on the open upper hemisphere S+,
its L2 space L0 and the tautological map, built over the unchanged 717 objects
(Sphere, upper, area, tangentProjection, sigma).

Construction: a test function is a globally smooth Euclidean function F whose
restriction to the sphere has topological support inside the OPEN hemisphere
(compactness of that support is automatic on the compact sphere). Its graph is
(f, d1 f, d2 f, d3 f) in L0 x L0^3, where f = F|S and di f is the derivative of F
along the tangent projection of the i-th coordinate vector. Since the projection
is orthogonal and symmetric, sum_i (di f)^2 = |P grad F|^2 = |df|^2 pointwise.
H0 is the closure in L0 x L0^3 of the span of all graphs: the graph-norm
completion of the compact-support tests (a closed subspace of a Banach space).
The tautological map is the first projection, which is f on each test.
The graph norm is max(|f|_2, max_i |di f|_2), equivalent to the H1 norm.
No analytic assertion is proved or postulated here.
-/
set_option autoImplicit false
noncomputable section
namespace KWRellichHemisphere721
open Set MeasureTheory KWKerRealSourceBindCore717
open scoped ContDiff ENNReal

/-- Compactly supported smooth scalar tests on the open hemisphere S+. -/
def IsTest (F : Space → ℝ) : Prop :=
  ContDiff ℝ ∞ F ∧ tsupport (fun p : Sphere => F p.val) ⊆ upper

abbrev Test := {F : Space → ℝ // IsTest F}

instance areaFinite721 : IsFiniteMeasure area := area_finite

/-- The restriction f = F|S as a continuous function on the sphere. -/
noncomputable def restrictC (F : Test) : C(Sphere, ℝ) :=
  ⟨fun p => F.val p.val, F.2.1.continuous.comp continuous_subtype_val⟩

/-- The i-th ambient component of the tangential gradient of f = F|S. -/
def gradC (F : Test) (i : Fin 3) : C(Sphere, ℝ) :=
  ⟨fun p => fderiv ℝ F.val p.val (tangentProjection p (sigma i)),
    (F.2.1.continuous_fderiv_apply (by simp)).comp
      (continuous_subtype_val.prodMk (tangentProjection_continuous (sigma i)))⟩

/-- The L2 space of S+ (the measure is area = round measure restricted to upper). -/
abbrev L0 : Type := Lp ℝ 2 area

/-- Ambient graph space L0 x L0^3. -/
abbrev GraphSpace : Type := L0 × (Fin 3 → L0)

/-- The graph (f, df) of a test, as an element of L0 x L0^3. -/
def graph (F : Test) : GraphSpace :=
  (ContinuousMap.toLp 2 area ℝ (restrictC F),
    fun i => ContinuousMap.toLp 2 area ℝ (gradC F i))

/-- The completion: closure of the span of all test graphs. -/
def H0sub : Submodule ℝ GraphSpace :=
  (Submodule.span ℝ (Set.range graph)).topologicalClosure

abbrev H0 : Type := ↥H0sub

instance H0_complete : CompleteSpace H0 :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- Every test lies in H0 through its graph. -/
def embed (F : Test) : H0 :=
  ⟨graph F, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨F, rfl⟩)⟩

/-- The tautological map H0 → L0 (first projection). -/
def inclusion (x : H0) : L0 := x.val.1

theorem inclusion_embed (F : Test) :
    inclusion (embed F) = ContinuousMap.toLp 2 area ℝ (restrictC F) := rfl

theorem inclusion_continuous : Continuous inclusion :=
  continuous_fst.comp continuous_subtype_val

theorem norm_inclusion_le (x : H0) : ‖inclusion x‖ ≤ ‖x‖ := by
  show ‖x.val.1‖ ≤ ‖x.val‖
  exact norm_fst_le x.val

/-- The H0 norm of a test bounds the L2 norm of every gradient component. -/
theorem norm_grad_le (F : Test) (i : Fin 3) :
    ‖ContinuousMap.toLp 2 area ℝ (gradC F i)‖ ≤ ‖embed F‖ := by
  show ‖(graph F).2 i‖ ≤ ‖graph F‖
  exact (norm_le_pi_norm (graph F).2 i).trans (norm_snd_le (graph F))

/-! Member and non-member of the test class (boundary face: the equator). -/

/-- Member: F q = poleBump (q 2); on the sphere this is poleBump (tau p). -/
def witnessFun (q : Space) : ℝ := poleBump (q 2)

theorem witness_isTest : IsTest witnessFun := by
  refine ⟨?_, ?_⟩
  · have hb : ContDiff ℝ ∞ (fun t : ℝ => poleBump t) := poleBump.contDiff
    have hc : ContDiff ℝ ∞ (fun q : Space => q 2) :=
      (show Space →L[ℝ] ℝ from EuclideanSpace.proj (2 : Fin 3)).contDiff
    exact hb.comp hc
  · refine (closure_mono ?_).trans coreWitness_isCore.2.2
    intro p hp
    show poleBump (tau p) • fibreWitness ≠ 0
    exact smul_ne_zero hp fibreWitness_ne

def witness : Test := ⟨witnessFun, witness_isTest⟩

/-- Non-member: the constant 1 is smooth but its support meets the equator. -/
theorem one_not_isTest : ¬ IsTest (fun _ : Space => (1 : ℝ)) := by
  intro h
  have he : equator ∈ Function.support (fun p : Sphere => (fun _ : Space => (1 : ℝ)) p.val) := by
    simp
  exact equator_not_mem (h.2 (subset_closure he))

/-- The witness restricted to the sphere is the scalar profile of the 717 coreWitness. -/
theorem witness_smul (p : Sphere) :
    restrictC witness p • fibreWitness = coreWitness.val p := rfl

/-- The witness has nonzero image in L0: it is not a.e. zero on S+. -/
theorem inclusion_embed_witness_ne : inclusion (embed witness) ≠ 0 := by
  intro h
  rw [inclusion_embed] at h
  have hae : (restrictC witness : Sphere → ℝ) =ᵐ[area] 0 := by
    have h1 := ContinuousMap.coeFn_toLp (p := 2) (μ := area) (𝕜 := ℝ) (restrictC witness)
    rw [h] at h1
    exact h1.symm.trans (Lp.coeFn_zero ℝ 2 area)
  have hpos := integral_sq_pos_of_nonzero_at_north (core_continuous coreWitness)
    (by rw [coreWitness_at_north]; exact fibreWitness_ne)
  have hzero : ∫ p : Sphere, ‖coreWitness.val p‖^2 ∂area = 0 := by
    rw [integral_eq_zero_of_ae]
    filter_upwards [hae] with p hp
    rw [← witness_smul, hp]
    simp
  linarith

theorem embed_witness_ne : embed witness ≠ 0 := by
  intro h
  apply inclusion_embed_witness_ne
  rw [h]
  rfl

end KWRellichHemisphere721
