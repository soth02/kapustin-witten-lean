import TwoStrandApproximation
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Matrix

/-! Minimum-target boundary specification. These predicates do not prove any
boundary regularity or monodromy. All fields are physical Cartesian fields.
Orthonormal reads and coordinate pullbacks are deliberately different maps. -/
noncomputable section
namespace KWTargetBoundary
open KWTargetPerturbation KWTargetApproximation
open Filter Set
open scoped Topology BigOperators

abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℂ

local instance : NormedAddCommGroup Mat2 := Matrix.normedAddCommGroup
local instance : NormedSpace ℝ Mat2 := Matrix.normedSpace

def ordinaryBoundary (d : Data) : Set BoundaryPoint :=
  {q | 0 < boundaryModulus d q}

/-- A physical covector read in the explicitly given orthonormal frame. -/
def frameRead (Q : Matrix (Fin 4) (Fin 4) ℝ) (A : Field) (p : Point) :
    KWStaticKWAlgebra.Fields := fun a k => ∑ i, Q i a * A p i k

def ordinaryRead (d : Data) (s : Amplitude) (A : Field) (q : BoundaryPoint) (y : ℝ) :=
  frameRead (frameMatrix4 d s (extendPoint q y)) A (collarMap d s (extendPoint q y))

/-- Components of the prescribed tau in its own orthonormal coframe. -/
def ordinaryTauFrame (d : Data) (q : BoundaryPoint) : KWStaticKWAlgebra.Fields :=
  ![T,boundaryT1 d q,boundaryT2 d q,0]

/-- Tangential chart pullback: this includes the Jacobian, not just rotation. -/
def tangentialRead (d : Data) (s : Amplitude) (A : Field) (q : BoundaryPoint) (y : ℝ) :
    Fin 3 → KWSU2Coordinates.Vec :=
  fun i => oneFormPullback (collarMap d s) A (extendPoint q y) i.castSucc

def O1 (d : Data) (s : Amplitude) (field : Correction) : Prop :=
  ∀ K : Set BoundaryPoint, IsCompact K → K ⊆ ordinaryBoundary d →
    TendstoUniformlyOn (fun y q => y • ordinaryRead d s field.2 q y)
      (ordinaryTauFrame d) (𝓝[>] 0) K ∧
    TendstoUniformlyOn (fun y q => y • ordinaryRead d s field.1 q y)
      (fun _ => 0) (𝓝[>] 0) K

def O2 (d : Data) (s : Amplitude) (field : Correction) : Prop :=
  ∀ K : Set BoundaryPoint, IsCompact K → K ⊆ ordinaryBoundary d →
    TendstoUniformlyOn (fun y q => tangentialRead d s field.1 q y)
      (ordinaryB d s) (𝓝[>] 0) K

/-- Independent Fermi frame: physical coordinate rows, frame columns.
The normal-coordinate Jacobian has an additional curvature factor. -/
def fermiFrame (d : Data) (s : Amplitude) (j : Fin 2) (t : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  let h := s j * deriv (d.profile j) t
  let a := alpha d s j t
  !![a⁻¹,0,-h/a,0; 0,1,0,0; h/a,0,a⁻¹,0; 0,0,0,1]

def fermiExtension (d : Data) (s : Amplitude) (j : Fin 2) (p : Point) : Point :=
  extendPoint (fermiMap d s j (boundaryPoint p)) (p 3)

def knotScalar (d : Data) (j : Fin 2) (p : Point) : ℝ :=
  Real.log (|2*center d j| * p 3 * distance d j p)

def knotReal (d : Data) (j : Fin 2) (p : Point) : ℝ := 2*center d j*(p 1-center d j)
def knotImag (d : Data) (j : Fin 2) (p : Point) : ℝ := 2*center d j*p 2

/-- Charge-one model coefficients in the Fermi orthonormal coframe;
the negative root retains the negative real polynomial factor. -/
def knotModel (d : Data) (j : Fin 2) : Correction :=
  (KWStaticKWReconstruction.connection (knotScalar d j),
   KWStaticKWReconstruction.higgs (knotScalar d j) (knotReal d j) (knotImag d j))

def knotRead (d : Data) (s : Amplitude) (j : Fin 2) (field : Correction) (p : Point) :=
  (frameRead (fermiFrame d s j (p 0)) field.1 (fermiExtension d s j p),
   frameRead (fermiFrame d s j (p 0)) field.2 (fermiExtension d s j p))

def hemisphere : Set (Fin 3 → ℝ) :=
  {w | w 0^2+w 1^2+w 2^2=1 ∧ 0<w 2}

def knotPoint (d : Data) (j : Fin 2) (r : ℝ) (q : ℝ × (Fin 3 → ℝ)) : Point :=
  ![q.1,center d j+r*q.2 0,r*q.2 1,r*q.2 2]

def K1 (d : Data) (s : Amplitude) (field : Correction) : Prop :=
  ∀ j : Fin 2, ∀ l u : ℝ, l ≤ u →
    TendstoUniformlyOn (fun r q => (r*q.2 2) •
      (knotRead d s j field (knotPoint d j r q) -
        correctionValue (knotModel d j) (knotPoint d j r q)))
      (fun _ => 0) (𝓝[>] 0) (Icc l u ×ˢ hemisphere)

def radius (p : Point) : ℝ := Real.sqrt (∑ i : Fin 4, p i^2)
def fieldSize (v : Correction) (p : Point) : ℝ :=
  Real.sqrt (∑ i : Fin 4, ∑ k : Fin 3, ((v.1 p i k)^2+(v.2 p i k)^2))

/-- Uniform physical escape; no supremum of an unbounded set is totalized. -/
def E1 (d : Data) (field : Correction) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ D : ℝ in atTop,
    ∀ p ∈ halfSpace, D < radius p →
      p 3 * fieldSize (subtractCorrection field (staticBackground d)) p < δ

/-- Every finite piecewise-C1 loop is represented by finitely many C1
segments. Values of `segment` after `count` have no meaning. No phase lift
is supplied as part of a loop. -/
structure OrdinaryLoop (d : Data) where
  count : ℕ
  count_pos : 0 < count
  segment : ℕ → ℝ → BoundaryPoint
  regular : ∀ j < count, ContDiffOn ℝ 1 (segment j) (Icc 0 1)
  joins : ∀ j, j+1 < count → segment j 1 = segment (j+1) 0
  closed : segment (count-1) 1 = segment 0 0
  avoids : ∀ j < count, ∀ t ∈ Icc (0:ℝ) 1, segment j t ∈ ordinaryBoundary d

def loopConnection (d : Data) (s : Amplitude) (γ : OrdinaryLoop d) (j : ℕ) (t : ℝ) : Mat2 :=
  ∑ i : Fin 3, ((derivWithin (γ.segment j) (Icc (0:ℝ) 1) t) i) •
    KWSU2Coordinates.matrix (ordinaryB d s (γ.segment j t) i)

/-- Integral of Im(dP/P), in reference coordinates and with frozen orientation. -/
def loopPhaseIntegral (d : Data) (γ : OrdinaryLoop d) : ℝ :=
  ∑ j ∈ Finset.range γ.count, ∫ t in (0:ℝ)..1,
    ∑ i : Fin 3, phaseDifferential d (γ.segment j t) i *
      (derivWithin (γ.segment j) (Icc (0:ℝ) 1) t) i

/-- Concrete matrix-path characterization; no general ODE existence theorem
or opaque holonomy object is assumed. The eventual static proof must exhibit
the phase path and prove its differential equation against `ordinaryB`. -/
def ParallelLift (d : Data) (s : Amplitude) (γ : OrdinaryLoop d)
    (g : ℕ → ℝ → Mat2) : Prop :=
  g 0 0 = 1 ∧
  (∀ j, j+1 < γ.count → g j 1 = g (j+1) 0) ∧
  ∀ j < γ.count, ContDiffOn ℝ 1 (g j) (Icc 0 1) ∧
    ∀ t ∈ Icc (0:ℝ) 1,
      (g j t).conjTranspose * g j t = 1 ∧ Matrix.det (g j t) = 1 ∧
      HasDerivWithinAt (g j) (-loopConnection d s γ j t * g j t) (Icc 0 1) t

def PrescribedMonodromy (d : Data) (s : Amplitude) (γ : OrdinaryLoop d) : Prop :=
  ∃ g : ℕ → ℝ → Mat2, ParallelLift d s γ g ∧
    ∃ n : ℤ, loopPhaseIntegral d γ = 2*Real.pi*(n:ℝ) ∧
      g (γ.count-1) 1 = ((-1:ℂ)^n) • (1:Mat2)

/-- The loop is fixed before the height filter. This asks for the limiting
connection's explicitly characterized monodromy, as approved in stage0. -/
def H1 (d : Data) (s : Amplitude) (field : Correction) : Prop :=
  ∀ γ : OrdinaryLoop d,
    (∀ j < γ.count,
      TendstoUniformlyOn (fun y t => tangentialRead d s field.1 (γ.segment j t) y)
        (fun t => ordinaryB d s (γ.segment j t)) (𝓝[>] 0) (Icc 0 1)) ∧
    PrescribedMonodromy d s γ

theorem frameRead_id (A : Field) (p : Point) : frameRead 1 A p = A p := by
  funext a k
  simp [frameRead,Matrix.one_apply]

theorem ordinaryRead_zero (d : Data) (A : Field) (q : BoundaryPoint) (y : ℝ) :
    ordinaryRead d 0 A q y = A (extendPoint q y) := by
  simp [ordinaryRead,frameMatrix4_zero,collarMap_zero,frameRead_id]

theorem fermiFrame_orthogonal (d : Data) (s : Amplitude) (j : Fin 2) (t : ℝ) :
    (fermiFrame d s j t).transpose * fermiFrame d s j t = 1 := by
  have ha : 0 < alpha d s j t := by unfold alpha; positivity
  have hs : (alpha d s j t)^2 = 1+(s j * deriv (d.profile j) t)^2 := by
    unfold alpha
    apply Real.sq_sqrt
    positivity
  have hu : (alpha d s j t)⁻¹ ^ 2 +
      (s j * deriv (d.profile j) t / alpha d s j t)^2 = 1 := by
    field_simp
    nlinarith
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [fermiFrame,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_succ,neg_div] <;>
    nlinarith [hu]

theorem fermiFrame_zero (d : Data) (j : Fin 2) (t : ℝ) : fermiFrame d 0 j t = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [fermiFrame,alpha]

theorem E1_static (d : Data) : E1 d (staticBackground d) := by
  intro δ hδ
  apply Filter.Eventually.of_forall
  intro D p hp hD
  simpa [subtractCorrection,fieldSize] using hδ

end KWTargetBoundary
