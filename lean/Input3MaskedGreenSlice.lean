import Input3PhysicalGreenRepresentation
import Input3SourceCharacter
import Input3WindowPairs
open MeasureTheory Set CubeOrthogonality1160 Input3AllPeriodSeparation
open GmOffDiagSym159 GmOffDiagOverlap159 Input3SeparatedKernel
open Input3PhysicalKernel (pt)
open Input3SourceModes (coord)
open KWTargetPerturbation KWFmu370 KWMW272
open scoped Matrix BigOperators
set_option autoImplicit false
noncomputable section
namespace Input3MaskedGreen

abbrev Vector := Fin 24→ℂ

def symbolMatrix (S : Finset Label) (m : Label→ℂ) (A : Label→M24) (d : Space) : M24 :=
  fun i j => ∑ n∈S, m n*((1/216:ℂ)*(ephase d n*A n i j))

def matrix (S : Finset Label) (m : Label→ℂ) (y s : ℝ) := symbolMatrix S m (coeff 0 y s)

def packed (v : St) : Vector := (cR (KWXprimeU0.M 3).transpose).mulVec (fun l => coord l v)

def slice (G : Point→St) (s : ℝ) (i : Fin 24) (z : Space) : ℂ := coord i (G (pt z s))

def innerSymbol (S : Finset Label) (m : Label→ℂ) (A : Label→M24) (G : Point→St) (s : ℝ) (x : Space) (i : Fin 24) :=
  ∫ z in Q 3, (symbolMatrix S m A (x-z)).mulVec (packed (G (pt z s))) i

def inner (S : Finset Label) (m : Label→ℂ) (G : Point→St) (y s : ℝ) (x : Space) (i : Fin 24) :=
  innerSymbol S m (coeff 0 y s) G s x i

theorem source_coefficient {G : Point→St} (hG : ContinuousOn G Slab) {s : ℝ}
    (hs : s∈Input3OriginalProjectors.band) (n : Label) (j : Fin 24) :
    coefficient 3 (fun z => packed (G (pt z s)) j) (-n)=Input3ForcedFlux.forcingModes 0 n G s j := by
  let A := cR (KWXprimeU0.M 3).transpose
  have hc (l : Fin 24) : Continuous (slice G s l) :=
    (coord l).continuous.comp (Input3OriginalProjectors.slice_cont G hG hs)
  have h (l : Fin 24) : coefficient 3 (fun z => A j l*slice G s l z) (-n)=
      A j l*profile 0 G s n l := by
    rw [coefficient_mul]
    simp only [profile,chartCoefficient,show KWMW268.a 0=3 by norm_num [KWMW268.a]]
    rfl
  change coefficient 3 (fun z => ∑ l, A j l*slice G s l z) (-n)=∑ l, A j l*profile 0 G s n l
  rw [coefficient_sum (fun l z => A j l*slice G s l z) (fun l => continuous_const.mul (hc l))]
  simp_rw [h]

theorem packed_cont {G : Point→St} (hG : ContinuousOn G Slab) {s : ℝ}
    (hs : s∈Input3OriginalProjectors.band) (j : Fin 24) :
    Continuous (fun z => packed (G (pt z s)) j) := by
  unfold packed Matrix.mulVec dotProduct
  exact continuous_finset_sum _ fun l _ => continuous_const.mul ((coord l).continuous.comp
    (Input3OriginalProjectors.slice_cont G hG hs))

theorem wave_integral (n : Label) (x : Space) (c : ℂ) (f : Space→ℂ) :
    (∫ z in Q 3, c*((1/216:ℂ)*ephase (x-z) n)*f z) =
      c*phase 3 n x*coefficient 3 f (-n) := by
  have he (z : Space) : c*((1/216:ℂ)*ephase (x-z) n)*f z =
      (c*phase 3 n x*(1/216:ℂ))*(phase 3 (-n) z*f z) := by
    rw [phase_eq,Input3SourceModes.phase_sub,Input3LocalFourierL2.phase_neg];ring
  simp_rw [he,integral_const_mul]
  unfold coefficient
  norm_num
  ring

theorem slice_formula (S : Finset Label) (m : Label→ℂ) (A : Label→M24) {G : Point→St} (hc : ContinuousOn G Slab)
    {s : ℝ} (hs : s∈Input3OriginalProjectors.band) (x : Space) (i : Fin 24) :
    innerSymbol S m A G s x i = ∑ n∈S, (m n*phase 3 n x)*
      (A n).mulVec (Input3ForcedFlux.forcingModes 0 n G s) i := by
  let f := fun j z => packed (G (pt z s)) j
  let b := fun n j => m n*A n i j
  let term := fun n j z => b n j*((1/216:ℂ)*ephase (x-z) n)*f j z
  have ht (n : Label) (j : Fin 24) : IntegrableOn (term n j) (Q 3) := by
    apply integrableOn_Q_of_continuous
    dsimp only [term]
    simp_rw [phase_eq]
    exact (continuous_const.mul (continuous_const.mul ((continuous_phase 3 n).comp (continuous_const.sub continuous_id)))).mul (packed_cont hc hs j)
  have he (z : Space) : (symbolMatrix S m A (x-z)).mulVec (packed (G (pt z s))) i =
      ∑ n∈S, ∑ j, term n j z := by
    unfold symbolMatrix Matrix.mulVec dotProduct
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun j _ => by dsimp [term,b,f];ring
  have hterm (n : Label) (j : Fin 24) : (∫ z in Q 3, term n j z)=
      (m n*phase 3 n x)*(A n i j*Input3ForcedFlux.forcingModes 0 n G s j) := by
    rw [show (∫ z in Q 3, term n j z)=_ from wave_integral n x (b n j) (f j),
      source_coefficient hc hs]
    dsimp only [b]
    ring
  unfold innerSymbol
  simp_rw [he]
  rw [integral_finset_sum S (fun n _ => integrable_finset_sum Finset.univ (fun j _ => ht n j))]
  apply Finset.sum_congr rfl
  intro n _
  rw [integral_finset_sum Finset.univ (fun j _ => ht n j)]
  simp only [hterm,Matrix.mulVec,dotProduct,Finset.mul_sum]

end Input3MaskedGreen
