import OrdinaryGeometryBounds
import ActualRemainderJets
import Mathlib.Analysis.Calculus.MeanValue

/-! Finite geometry-polynomial estimates for the connection. Fixed scalar
data are held fixed when geometry varies; concrete data identities and bounds
are discharged separately by the actual connection consumer. -/
noncomputable section
namespace KWConnectionGeometryPolynomial
open KWTargetApproximation KWTargetPerturbation KWStaticKWAlgebra
open Set
open scoped ContDiff

private theorem compact_partial_package {G S V : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [ProperSpace G]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [ProperSpace S]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : G×S→V) (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (R M : ℝ) :
    ∃C:ℝ, 0≤C ∧ ∀g:S, ‖g‖≤M → ∀x:G, ‖x‖≤R →
      ‖f (x,g)‖≤C ∧ ∀z:G, ‖z‖≤R → ‖f (x,g)-f (z,g)‖≤C*‖x-z‖ := by
  let D : G×S → G→L[ℝ]V := fun p=>fderiv ℝ (fun x=>f (x,p.2)) p.1
  have hD : Continuous D := by
    have hh : ContDiff ℝ (∞ : WithTop ℕ∞)
        (fun p : (G×S)×G => f (p.2,p.1.2)) :=
      hf.comp (contDiff_snd.prodMk contDiff_fst.snd)
    exact Continuous.fderiv hh continuous_fst (by simp)
  have hc : Continuous (fun p:G×S=>(f p,D p)) := hf.continuous.prodMk hD
  obtain ⟨B,hB⟩ := ((isCompact_closedBall (0:G) R).prod
    (isCompact_closedBall (0:S) M)).exists_bound_of_continuousOn hc.continuousOn
  have hbnd (x:G) (hx:‖x‖≤R) (g:S) (hg:‖g‖≤M) :
      ‖f (x,g)‖≤max B 0 ∧ ‖D (x,g)‖≤max B 0 := by
    have hp : (x,g)∈Metric.closedBall (0:G) R ×ˢ Metric.closedBall (0:S) M := by
      constructor <;> simpa [Metric.mem_closedBall,dist_zero_right]
    exact norm_prod_le_iff.mp ((hB (x,g) hp).trans (le_max_left _ _))
  refine ⟨max B 0,le_max_right _ _,?_⟩
  intro g hg x hx
  refine ⟨(hbnd x hx g hg).1,?_⟩
  intro z hz
  have hdiff (a:G) (_ha:a∈Metric.closedBall (0:G) R) :
      DifferentiableAt ℝ (fun x=>f (x,g)) a :=
    (hf.comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num) a
  have hder (a:G) (ha:a∈Metric.closedBall (0:G) R) :
      ‖fderiv ℝ (fun x=>f (x,g)) a‖≤max B 0 :=
    (hbnd a (by simpa [Metric.mem_closedBall,dist_zero_right] using ha) g hg).2
  exact (convex_closedBall (0:G) R).norm_image_sub_le_of_norm_fderiv_le hdiff hder
    (by simpa [Metric.mem_closedBall,dist_zero_right] using hz)
    (by simpa [Metric.mem_closedBall,dist_zero_right] using hx)

abbrev Coefficients := (Fin 3→Fin 3→ℝ) × (Fin 3→Fin 3→Fin 3→ℝ)
abbrev Geometry := Coefficients × (Point→L[ℝ]Coefficients)

/-- Fixed scalar values, regularizer values, their coordinate derivatives,
and the scalar multiplier of the spin term. The product norm is the maximum
of the component norms. -/
abbrev FixedData := (Fin 2→ℝ) × (Fin 2→Vec) ×
  (Fin 4→Fin 2→ℝ) × (Fin 4→Fin 2→Vec) × ℝ

def mkData (g:Fin 2→ℝ) (J:Fin 2→Vec) (dg:Fin 4→Fin 2→ℝ)
    (dJ:Fin 4→Fin 2→Vec) (z:ℝ) : FixedData := (g,J,dg,dJ,z)

def direction (G : Geometry) : Fin 4→Point :=
  ![extendPoint (G.1.1 0) 0,extendPoint (G.1.1 1) 0,
    extendPoint (G.1.1 2) 0,coordinateVector 3]
def spin (G : Geometry) (a b : Fin 3) : Fin 4→ℝ :=
  ![G.1.2 a b 0,G.1.2 a b 1,G.1.2 a b 2,0]
def directionJet (G : Geometry) (axis:Fin 4) : Fin 4→Point :=
  ![extendPoint ((G.2 (coordinateVector axis)).1 0) 0,
    extendPoint ((G.2 (coordinateVector axis)).1 1) 0,
    extendPoint ((G.2 (coordinateVector axis)).1 2) 0,0]
def spinJet (G : Geometry) (axis:Fin 4) (a b : Fin 3) : Fin 4→ℝ :=
  ![(G.2 (coordinateVector axis)).2 a b 0,
    (G.2 (coordinateVector axis)).2 a b 1,
    (G.2 (coordinateVector axis)).2 a b 2,0]

def evalA (G : Geometry) (S : FixedData) (i : Fin 4) : Vec :=
  (direction G i 1*S.1 1-direction G i 2*S.1 0) • T+
    spin G 1 0 i • S.2.1 1+(spin G 2 1 i*S.2.2.2.2) • T+
    spin G 0 2 i • S.2.1 0

def evalJet (G : Geometry) (S : FixedData) (axis i : Fin 4) : Vec :=
  ((directionJet G axis i 1*S.1 1+direction G i 1*S.2.2.1 axis 1)-
   (directionJet G axis i 2*S.1 0+direction G i 2*S.2.2.1 axis 0)) • T+
    spinJet G axis 1 0 i • S.2.1 1+spin G 1 0 i • S.2.2.2.1 axis 1+
    (spinJet G axis 2 1 i*S.2.2.2.2) • T+
    spinJet G axis 0 2 i • S.2.1 0+spin G 0 2 i • S.2.2.2.1 axis 0

def evalDirectionalJet (G : Geometry) (S : FixedData) (a i : Fin 4) : Vec :=
  ∑axis:Fin 4,direction G a axis • evalJet G S axis i

private theorem direction_smooth (i a:Fin 4) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun G:Geometry=>direction G i a) := by
  have hh : ContDiff ℝ (∞ : WithTop ℕ∞) (fun G:Geometry=>G.1.1) := contDiff_fst.fst
  have he (j k:Fin 3) := contDiff_pi.mp (contDiff_pi.mp hh j) k
  fin_cases i <;> fin_cases a <;> simp only [direction,extendPoint,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,
    Matrix.cons_val_succ] <;> first | exact he _ _ | exact contDiff_const
private theorem spin_smooth (a b:Fin 3) (i:Fin 4) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun G:Geometry=>spin G a b i) := by
  have hh : ContDiff ℝ (∞ : WithTop ℕ∞) (fun G:Geometry=>G.1.2) := contDiff_fst.snd
  have he (j:Fin 3) := contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp hh a) b) j
  fin_cases i <;> simp [spin] <;> first | exact he _ | exact contDiff_const
private theorem direction_jet_smooth (axis i a:Fin 4) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun G:Geometry=>directionJet G axis i a) := by
  have hh : ContDiff ℝ (∞ : WithTop ℕ∞) (fun G:Geometry=>(G.2 (coordinateVector axis)).1) :=
    (contDiff_snd.clm_apply contDiff_const).fst
  have he (j k:Fin 3) := contDiff_pi.mp (contDiff_pi.mp hh j) k
  fin_cases i <;> fin_cases a <;> simp [directionJet,extendPoint] <;>
    first | exact he _ _ | exact contDiff_const
private theorem spin_jet_smooth (axis:Fin 4) (a b:Fin 3) (i:Fin 4) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun G:Geometry=>spinJet G axis a b i) := by
  have hh : ContDiff ℝ (∞ : WithTop ℕ∞) (fun G:Geometry=>(G.2 (coordinateVector axis)).2) :=
    (contDiff_snd.clm_apply contDiff_const).snd
  have he (j:Fin 3) := contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp hh a) b) j
  fin_cases i <;> simp [spinJet] <;> first | exact he _ | exact contDiff_const

private theorem evalA_smooth :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun p:Geometry×FixedData=>evalA p.1 p.2) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro k
  have hd (a:Fin 4) : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p:Geometry×FixedData=>direction p.1 i a) :=
    (direction_smooth i a).comp contDiff_fst
  have hw (a b:Fin 3) : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p:Geometry×FixedData=>spin p.1 a b i) :=
    (spin_smooth a b i).comp contDiff_fst
  have hg (a:Fin 2) : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p:Geometry×FixedData=>p.2.1 a) :=
    contDiff_pi.mp contDiff_snd.fst a
  have hJ (a:Fin 2) : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p:Geometry×FixedData=>p.2.2.1 a k) :=
    contDiff_pi.mp (contDiff_pi.mp contDiff_snd.snd.fst a) k
  have hz : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p:Geometry×FixedData=>p.2.2.2.2.2) :=
    contDiff_snd.snd.snd.snd.snd
  simp only [evalA,Pi.smul_apply,smul_eq_mul,Pi.add_apply]
  repeat' (first | exact hd _ | exact hw _ _ | exact hg _ | exact hJ _ | exact hz | exact contDiff_const | apply ContDiff.add | apply ContDiff.sub | apply ContDiff.mul | apply ContDiff.neg)

private theorem evalJet_smooth (axis:Fin 4) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun p:Geometry×FixedData=>evalJet p.1 p.2 axis) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro k
  have hd (a:Fin 4) : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p:Geometry×FixedData=>direction p.1 i a) :=
    (direction_smooth i a).comp contDiff_fst
  have hw (a b:Fin 3) : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p:Geometry×FixedData=>spin p.1 a b i) :=
    (spin_smooth a b i).comp contDiff_fst
  have hdd (a:Fin 4) : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p:Geometry×FixedData=>directionJet p.1 axis i a) :=
    (direction_jet_smooth axis i a).comp contDiff_fst
  have hdw (a b:Fin 3) : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p:Geometry×FixedData=>spinJet p.1 axis a b i) :=
    (spin_jet_smooth axis a b i).comp contDiff_fst
  have hg (a:Fin 2) : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p:Geometry×FixedData=>p.2.1 a) :=
    contDiff_pi.mp contDiff_snd.fst a
  have hJ (a:Fin 2) : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p:Geometry×FixedData=>p.2.2.1 a k) :=
    contDiff_pi.mp (contDiff_pi.mp contDiff_snd.snd.fst a) k
  have hdg (a:Fin 2) : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p:Geometry×FixedData=>p.2.2.2.1 axis a) :=
    contDiff_pi.mp (contDiff_pi.mp contDiff_snd.snd.snd.fst axis) a
  have hdJ (a:Fin 2) : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p:Geometry×FixedData=>p.2.2.2.2.1 axis a k) :=
    contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp contDiff_snd.snd.snd.snd.fst axis) a) k
  have hz : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p:Geometry×FixedData=>p.2.2.2.2.2) :=
    contDiff_snd.snd.snd.snd.snd
  simp only [evalJet,Pi.smul_apply,smul_eq_mul,Pi.add_apply]
  repeat' (first | exact hd _ | exact hw _ _ | exact hdd _ | exact hdw _ _ | exact hg _ | exact hJ _ | exact hdg _ | exact hdJ _ | exact hz | exact contDiff_const | apply ContDiff.add | apply ContDiff.sub | apply ContDiff.mul | apply ContDiff.neg)

private theorem directional_jet_smooth :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun p:Geometry×FixedData=>evalDirectionalJet p.1 p.2) := by
  apply contDiff_pi.mpr
  intro a
  change ContDiff ℝ (∞ : WithTop ℕ∞)
    (fun p:Geometry×FixedData=>∑axis:Fin 4,direction p.1 a axis • evalJet p.1 p.2 axis)
  apply ContDiff.sum
  intro axis _
  have hd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p:Geometry×FixedData=>direction p.1 a axis) :=
    (direction_smooth a axis).comp contDiff_fst
  exact hd.smul (evalJet_smooth axis)

set_option synthInstance.maxHeartbeats 200000 in
/-- Uniform polynomial bounds and geometry differences, with the fixed
scalar data unchanged on both sides. The actual consumer substitutes the
geometry jet and proves bounds on each concrete fixed-data package. -/
theorem polynomial_package (R M : ℝ) :
    ∃C:ℝ, 0≤C ∧ ∀S:FixedData, ‖S‖≤M → ∀G:Geometry, ‖G‖≤R →
      ‖evalA G S‖≤C ∧ ‖evalDirectionalJet G S‖≤C ∧
      ∀H:Geometry, ‖H‖≤R →
        ‖evalA G S-evalA H S‖≤C*‖G-H‖ ∧
        ‖evalDirectionalJet G S-evalDirectionalJet H S‖≤C*‖G-H‖ := by
  letI : FiniteDimensional ℝ (Point→L[ℝ]Coefficients) :=
    FiniteDimensional.of_injective (ContinuousLinearMap.coeLM ℝ)
      (by intro A B h; apply ContinuousLinearMap.ext; intro p
          exact congrArg (fun L:Point→ₗ[ℝ]Coefficients=>L p) h)
  obtain ⟨C,hC,h⟩ := compact_partial_package
    (fun p:Geometry×FixedData=>(evalA p.1 p.2,evalDirectionalJet p.1 p.2))
    (evalA_smooth.prodMk directional_jet_smooth) R M
  refine ⟨C,hC,?_⟩
  intro S hS G hG
  have hv := norm_prod_le_iff.mp (h S hS G hG).1
  refine ⟨hv.1,hv.2,?_⟩
  intro H hH
  exact norm_prod_le_iff.mp ((h S hS G hG).2 H hH)

/-- Exact identification with the actual inverse-derived frame directions. -/
theorem direction_actual (d : Data) (s : Amplitude) (hg : ValidGeometry d s) (p : Point) :
    direction (KWOrdinaryGeometryBounds.geometryJet d s p)=
      KWOrdinaryFrameFields.frameDirection d s p := by
  have he (a:Fin 3) : extendPoint (KWOrdinaryDirections.direction d s p a) 0=
      KWOrdinaryDirections.direction4 d s p a := by
    ext axis
    fin_cases axis
    · rfl
    · rfl
    · rfl
    · exact (KWOrdinaryDirections.direction_height_zero d s hg p a).symm
  funext i
  fin_cases i
  · exact he 0
  · exact he 1
  · exact he 2
  · rfl

/-- The spin entries are the actual directional frame connection. -/
theorem spin_actual (d : Data) (s : Amplitude) (p : Point) (a b:Fin 3) :
    spin (KWOrdinaryGeometryBounds.geometryJet d s p) a b=
      KWOrdinaryFrameFields.frameOmega d s p a b := rfl

/-- All fixed-data slots, including the spin multiplier, scale together. -/
theorem evalA_smul (G : Geometry) (S : FixedData) (t : ℝ) :
    evalA G (t • S)=t • evalA G S := by
  ext i k
  simp [evalA,Pi.smul_apply,smul_eq_mul,Pi.add_apply]
  ring

private theorem evalJet_smul (G : Geometry) (S : FixedData) (t : ℝ) (axis:Fin 4) :
    evalJet G (t • S) axis=t • evalJet G S axis := by
  ext i k
  simp [evalJet,Pi.smul_apply,smul_eq_mul,Pi.add_apply]
  ring

/-- Scaling the whole fixed-data package gives precisely the scaled
directional derivative, retaining the constant-spin derivative term. -/
theorem evalDirectionalJet_smul (G : Geometry) (S : FixedData) (t : ℝ) :
    evalDirectionalJet G (t • S)=t • evalDirectionalJet G S := by
  ext a i k
  simp only [evalDirectionalJet,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro axis _
  rw [evalJet_smul]
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

end KWConnectionGeometryPolynomial
