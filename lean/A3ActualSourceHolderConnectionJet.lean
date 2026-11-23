import A3ActualSourceHolderPolynomial
import ActualConnectionBounds

noncomputable section
namespace KWA3ActualSourceHolderConnectionJet
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary KWMinimumTarget
open KWA3HolderSpace KWA3ActualSourceHolderPolynomial KWConnectionGeometryPolynomial
open KWActualConnectionBounds KWOrdinaryGeometryBounds KWOrdinaryGeometryRegularity Set
open KWStaticKWAlgebra KWActualFrameDerivative KWOrdinaryFrameFields KWActualSourceTransport
open scoped ContDiff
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

/-- Joint polynomial dependence, including varying scalar jet data. The old
geometry-difference estimate kept those data fixed and was insufficient for
spatial Holder regularity. -/
theorem directional_jet_holder {Ω : Set Point} (hΩ : HeightPatch Ω) (gamma : ℝ)
    (G : Point → Geometry) (S : Point → FixedData)
    (hG : WeightedHolderOn Ω 0 gamma G) (hS : WeightedHolderOn Ω 0 gamma S) :
    WeightedHolderOn Ω 0 gamma (fun p=>evalDirectionalJet (G p) (S p)) := by
  letI : FiniteDimensional ℝ (Point→L[ℝ]Coefficients) :=
    FiniteDimensional.of_injective (ContinuousLinearMap.coeLM ℝ)
      (by intro A B h; apply ContinuousLinearMap.ext; intro p
          exact congrArg (fun L:Point→ₗ[ℝ]Coefficients=>L p) h)
  exact holder_comp_of_contDiff hΩ (weightedHolder_prod hG hS)
    (fun x:Geometry×FixedData=>evalDirectionalJet x.1 x.2)
    (directional_jet_smooth.of_le (by norm_num))

/-- The actual normalized connection directional jet is Holder once its
concrete geometry jet and normalized scalar/regularizer data are Holder.
Canonical derivatives are identified by the previously proved literal
connection-jet polynomial; no derivative array is chosen by construction. -/
theorem actual_connection_jet_holder (d : Data) (hd : ValidData d)
    (hs : ScalarSmooth d) (beta gamma : ℝ) (s : Amplitude)
    (hg : ValidGeometry d s) (Ω : Set Point) (hΩ : HeightPatch Ω)
    (hgeom : ∀p∈Ω,DifferentiableAt ℝ (coefficients d s) p)
    (hG : WeightedHolderOn Ω 0 gamma (geometryJet d s))
    (hS : WeightedHolderOn Ω 0 gamma
      (fun p=>KWActualNormalizedSource.heightWeight beta (p 3) • fixedData d p)) :
    WeightedHolderOn Ω 0 gamma (fun p=>KWActualNormalizedSource.heightWeight beta (p 3) •
      directionalJets d s (connectionCoefficients d s) p) := by
  have hh := directional_jet_holder hΩ gamma (geometryJet d s)
    (fun p=>KWActualNormalizedSource.heightWeight beta (p 3) • fixedData d p) hG hS
  apply weightedHolder_congr _ hh
  intro p hp
  change evalDirectionalJet (geometryJet d s p)
    (KWActualNormalizedSource.heightWeight beta (p 3) • fixedData d p) = _
  rw [evalDirectionalJet_smul,actual_connection_jet_polynomial d hd hs s hg p (hΩ p hp).1 (hgeom p hp)]

end KWA3ActualSourceHolderConnectionJet



