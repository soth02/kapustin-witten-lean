import A3ActualSourceHolderPolynomial
import A3HolderWeight
noncomputable section
namespace KWA3ActualBackgroundHolderAlgebra
open KWTargetPerturbation KWTargetApproximation KWA3HolderSpace
open KWA3ActualSourceHolderPolynomial Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem weightedHolder_pi {ι : Type*} [Fintype ι] {Ω : Set Point} {a gamma : ℝ}
    (hΩ : HeightPatch Ω) {f : Point→ι→E} (hf : ∀i,WeightedHolderOn Ω a gamma (fun p=>f p i)) :
    WeightedHolderOn Ω a gamma f := by
  classical
  choose C hC hval hdiff using hf
  have hs : 0≤∑i,C i := Finset.sum_nonneg (fun i _=>hC i)
  have hCi (i : ι) : C i≤∑j,C j := Finset.single_le_sum (fun j _=>hC j) (Finset.mem_univ i)
  refine ⟨∑i,C i,hs,?_,?_⟩
  · intro p hp
    apply (pi_norm_le_iff_of_nonneg hs).mpr
    intro i
    exact (hval i p hp).trans (hCi i)
  · intro p hp q hq hpq
    have hr' : 0≤(dist p q/p 3)^gamma :=
      Real.rpow_nonneg (div_nonneg dist_nonneg (hΩ p hp).1.le) _
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hs hr')).mpr
    intro i
    exact (hdiff i p hp q hq hpq).trans (mul_le_mul_of_nonneg_right (hCi i) hr')

theorem weightedHolder_sum {ι : Type*} {Ω : Set Point} {a gamma : ℝ}
    (S : Finset ι) (f : ι→Point→E)
    (hf : ∀i∈S,WeightedHolderOn Ω a gamma (f i)) :
    WeightedHolderOn Ω a gamma (fun p=>∑i∈S,f i p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using weightedHolder_zero Ω a gamma
  | @insert i S hi ih =>
    simpa [Finset.sum_insert hi] using weightedHolder_add (hf i (by simp))
      (ih (fun j hj=>hf j (Finset.mem_insert_of_mem hj)))

theorem weightedHolder_smul {Ω : Set Point} {a b gamma : ℝ}
    (hΩ : HeightPatch Ω) {f : Point→ℝ} {g : Point→E}
    (hf : WeightedHolderOn Ω a gamma f) (hg : WeightedHolderOn Ω b gamma g) :
    WeightedHolderOn Ω (a+b) gamma (fun p=>f p • g p) :=
  weightedHolder_bilinear hΩ (ContinuousLinearMap.lsmul ℝ ℝ) hf hg

theorem weightedHolder_height_shift {Ω : Set Point} {a gamma : ℝ}
    (hΩ : HeightPatch Ω) (b : ℝ) {f : Point→E} (hf : WeightedHolderOn Ω a gamma f) :
    WeightedHolderOn Ω (a+b) gamma (fun p=>(p 3)^b • f p) := by
  obtain ⟨C,hC,hval,hdiff⟩ := hf
  have he (p : Point) (hp : p∈Ω) :
      normalizedField (a+b) (fun p=>(p 3)^b • f p) p=normalizedField a f p := by
    rw [normalizedField,smul_smul,←Real.rpow_add (hΩ p hp).1]
    congr 2
    ring
  refine ⟨C,hC,?_,?_⟩
  · intro p hp; rw [he p hp]; exact hval p hp
  · intro p hp q hq hpq; rw [he p hp,he q hq]; exact hdiff p hp q hq hpq

end KWA3ActualBackgroundHolderAlgebra
