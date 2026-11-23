/-
Packet 103 -- Lane A.  Transport of the ACCEPTED integrated Picone identity
`KWPicone007.actual_picone_total007` into the frozen 103 coordinates
(`KWReduced103.derivative103`, `KWReduced103.square103`) and the accepted
`KWPotentialIntegral101.mass101`.

Nothing is reproved here: the whole content is three pointwise coordinate
identities (`Fintype.sum_bool` + the two `rfl` Bool branches of `profile004` /
`profileDeriv004` + `Finset.mul_sum` / `Finset.sum_add_distrib`) rewritten into
the accepted statement.  No Gram weighting, no extra hypothesis.
-/
import ReducedData103

set_option autoImplicit false
set_option maxHeartbeats 1000000

open MeasureTheory

noncomputable section

namespace KWPiconeCoord103

open KWInteger084
open KWData086
open KWIntegrability004
open KWPotentialIntegral101

/-- `derivative103` IS the literal `Bool × Fin 24` weighted derivative energy of
`actual_picone_total007` (`p096 h = 1 - h^2` definitionally). -/
theorem deriv_coord103 (q : Pair084) (r : ℝ) :
    KWReduced103.derivative103 q r
      = fun h : ℝ => ∑ b : Bool, ∑ i : Fin 24,
          (1 - h ^ 2) * (profileDeriv004 b q r h i) ^ 2 := by
  funext h
  have e1 : ∀ i : Fin 24, profileDeriv004 false q r h i = du086 q r h i := fun _ => rfl
  have e2 : ∀ i : Fin 24, profileDeriv004 true q r h i = dv086 q r h i := fun _ => rfl
  have hp : KWPhysK2096.p096 h = 1 - h ^ 2 := rfl
  have hsum : (∑ b : Bool, ∑ i : Fin 24, (1 - h ^ 2) * (profileDeriv004 b q r h i) ^ 2)
      = (1 - h ^ 2) * ((∑ i : Fin 24, (du086 q r h i) ^ 2)
          + ∑ i : Fin 24, (dv086 q r h i) ^ 2) := by
    rw [Fintype.sum_bool]
    simp only [e1, e2]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    ring
  rw [hsum]
  unfold KWReduced103.derivative103
  rw [hp]

/-- `square103` IS the literal `Bool × Fin 24` weighted shifted square. -/
theorem square_coord103 (q : Pair084) (r : ℝ) :
    KWReduced103.square103 q r
      = fun h : ℝ => ∑ b : Bool, ∑ i : Fin 24,
          (1 - h ^ 2) * (profileDeriv004 b q r h i - profile004 b q r h i / h) ^ 2 := by
  funext h
  have e1 : ∀ i : Fin 24, profileDeriv004 false q r h i = du086 q r h i := fun _ => rfl
  have e2 : ∀ i : Fin 24, profileDeriv004 true q r h i = dv086 q r h i := fun _ => rfl
  have f1 : ∀ i : Fin 24, profile004 false q r h i = uMer086 q r h i := fun _ => rfl
  have f2 : ∀ i : Fin 24, profile004 true q r h i = vMer086 q r h i := fun _ => rfl
  have hp : KWPhysK2096.p096 h = 1 - h ^ 2 := rfl
  have hsum : (∑ b : Bool, ∑ i : Fin 24,
        (1 - h ^ 2) * (profileDeriv004 b q r h i - profile004 b q r h i / h) ^ 2)
      = (1 - h ^ 2) * ((∑ i : Fin 24, (du086 q r h i - uMer086 q r h i / h) ^ 2)
          + ∑ i : Fin 24, (dv086 q r h i - vMer086 q r h i / h) ^ 2) := by
    rw [Fintype.sum_bool]
    simp only [e1, e2, f1, f2]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    ring
  rw [hsum]
  unfold KWReduced103.square103
  rw [hp]

/-- `mass101` IS the literal `Bool × Fin 24` value mass. -/
theorem mass_coord103 (q : Pair084) (r : ℝ) :
    mass101 q r
      = fun h : ℝ => ∑ b : Bool, ∑ i : Fin 24, (profile004 b q r h i) ^ 2 := by
  rw [mass101_expand101 q r]
  funext h
  have f1 : ∀ i : Fin 24, profile004 false q r h i = uMer086 q r h i := fun _ => rfl
  have f2 : ∀ i : Fin 24, profile004 true q r h i = vMer086 q r h i := fun _ => rfl
  rw [Fintype.sum_bool]
  simp only [f1, f2]
  rw [Finset.sum_add_distrib]
  ring

/-- **Lane A target.**  The frozen 103 derivative energy and Picone square are
integrable on `I101`, and the integrated Picone identity holds in the frozen
coordinates with the accepted `mass101`.  Hypothesis block is exactly the
common one; nothing else survives. -/
theorem picone_coordinates103 (n : ℤ) (q : Pair084) (hq : PairCore084 q) (r : ℝ)
    (hr : 0 < r) (hn : 2 ≤ n) (hm : Mode084 n q r) :
    MeasureTheory.IntegrableOn (KWReduced103.derivative103 q r) KWPotentialIntegral101.I101
    ∧ MeasureTheory.IntegrableOn (KWReduced103.square103 q r) KWPotentialIntegral101.I101
    ∧ (∫ h in KWPotentialIntegral101.I101, KWReduced103.derivative103 q r h)
        = (∫ h in KWPotentialIntegral101.I101, KWReduced103.square103 q r h)
          + 2 * ∫ h in KWPotentialIntegral101.I101, KWPotentialIntegral101.mass101 q r h := by
  have hI : KWPotentialIntegral101.I101 = Set.Ioo (0:ℝ) 1 := rfl
  obtain ⟨hsqint, hid⟩ := KWPicone007.actual_picone_total007 n q hq r hr hn hm
  have hdI : ∀ (b : Bool) (i : Fin 24),
      IntegrableOn (fun h : ℝ => (1 - h ^ 2) * (profileDeriv004 b q r h i) ^ 2)
        (Set.Ioo (0:ℝ) 1) volume :=
    fun b i => KWPicone007.sq_deriv_integrable007 n q hq r hr hn hm b i
  have hderivint : IntegrableOn
      (fun h : ℝ => ∑ b : Bool, ∑ i : Fin 24, (1 - h ^ 2) * (profileDeriv004 b q r h i) ^ 2)
      (Set.Ioo (0:ℝ) 1) volume :=
    MeasureTheory.integrable_finset_sum Finset.univ
      (fun b _ => MeasureTheory.integrable_finset_sum Finset.univ (fun i _ => hdI b i))
  rw [hI]
  refine ⟨?_, ?_, ?_⟩
  · simp only [deriv_coord103]
    exact hderivint
  · simp only [square_coord103]
    exact hsqint
  · simp only [deriv_coord103, square_coord103, mass_coord103]
    exact hid

end KWPiconeCoord103

end

#check @KWPiconeCoord103.deriv_coord103
#check @KWPiconeCoord103.square_coord103
#check @KWPiconeCoord103.mass_coord103
#check @KWPiconeCoord103.picone_coordinates103
#print axioms KWPiconeCoord103.picone_coordinates103
