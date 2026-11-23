import KerRealGreenDifferential954
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

set_option autoImplicit false
open MeasureTheory
open scoped ContDiff
noncomputable section
namespace KerRealRectangularGreen956
abbrev Z := KerRealE1SymbolBridge924.Z

/-- First geometric test: a closed box that excludes the origin has no zero point. -/
theorem ne_zero_of_mem_box {a b q : Z} (hzero : (0 : Z) ∉ Set.Icc a b)
    (hq : q ∈ Set.Icc a b) : q ≠ 0 := by
  rintro rfl
  exact hzero hq

/-- Second geometric test: each face embedding maps its face box into the closed box. -/
theorem insertNth_mapsTo_box (a b : Z) (j : Fin 3) {c : ℝ} (hc : c ∈ Set.Icc (a j) (b j)) :
    Set.MapsTo (fun x : Fin 2 → ℝ => (Fin.insertNth j c x : Z))
      (Set.Icc (a ∘ j.succAbove) (b ∘ j.succAbove)) (Set.Icc a b) :=
  fun _ hx => Fin.insertNth_mem_Icc.2 ⟨hc, hx⟩

theorem scalarLaplacian_continuous (phi : Z → ℝ)
    (hphi : ContDiff ℝ (∞ : WithTop ℕ∞) phi) :
    Continuous (KerRealNewtonianTestIntegrability944.scalarLaplacian phi) := by
  have h : ∀ j : Fin 3, Continuous (fun q => KerRealE1SymbolBridge924.coordDeriv
      (fun p => KerRealE1SymbolBridge924.coordDeriv phi p j) q j) := fun j =>
    (KerRealNewtonianTestIntegrability944.contDiff_coordDeriv
      (KerRealNewtonianTestIntegrability944.contDiff_coordDeriv hphi j) j).continuous
  show Continuous (fun q => KerRealNewtonianTestIntegrability944.scalarLaplacian phi q)
  simp only [KerRealNewtonianTestIntegrability944.scalarLaplacian, Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)

theorem greenField_continuousOn_box (phi : Z → ℝ)
    (hphi : ContDiff ℝ (∞ : WithTop ℕ∞) phi) (a b : Z)
    (hzero : (0 : Z) ∉ Set.Icc a b) :
    ContinuousOn (KerRealGreenDifferential954.greenField phi) (Set.Icc a b) :=
  fun q hq => (KerRealGreenDifferential954.green_differential phi hphi q
    (ne_zero_of_mem_box hzero hq)).1.continuousAt.continuousWithinAt

theorem face_integrableOn (phi : Z → ℝ)
    (hphi : ContDiff ℝ (∞ : WithTop ℕ∞) phi) (a b : Z)
    (hzero : (0 : Z) ∉ Set.Icc a b) (j : Fin 3) {c : ℝ} (hc : c ∈ Set.Icc (a j) (b j)) :
    IntegrableOn (fun x : Fin 2 → ℝ =>
      KerRealGreenDifferential954.greenField phi (Fin.insertNth j c x) j)
      (Set.Icc (a ∘ j.succAbove) (b ∘ j.succAbove)) volume := by
  have hins : Continuous (fun x : Fin 2 → ℝ => (Fin.insertNth j c x : Z)) :=
    Continuous.finInsertNth j continuous_const continuous_id
  have hon := (continuous_apply j).comp_continuousOn
    ((greenField_continuousOn_box phi hphi a b hzero).comp hins.continuousOn
      (insertNth_mapsTo_box a b j hc))
  exact ContinuousOn.integrableOn_Icc hon

theorem bulk_integrableOn (phi : Z → ℝ)
    (hphi : ContDiff ℝ (∞ : WithTop ℕ∞) phi) (a b : Z)
    (hzero : (0 : Z) ∉ Set.Icc a b) :
    IntegrableOn (fun q => KerRealPuncturedKernel933.newtonian q *
      KerRealNewtonianTestIntegrability944.scalarLaplacian phi q)
      (Set.Icc a b) (volume : Measure Z) := by
  have hL := scalarLaplacian_continuous phi hphi
  exact ContinuousOn.integrableOn_Icc (fun q hq =>
    ((KerRealGreenDifferential954.newtonian_differentiableAt
      (ne_zero_of_mem_box hzero hq)).continuousAt.mul hL.continuousAt).continuousWithinAt)

theorem divergence_eqOn_box (phi : Z → ℝ)
    (hphi : ContDiff ℝ (∞ : WithTop ℕ∞) phi) (a b : Z)
    (hzero : (0 : Z) ∉ Set.Icc a b) :
    Set.EqOn (fun q => ∑ i : Fin 3,
        (fderiv ℝ (KerRealGreenDifferential954.greenField phi) q) (Pi.single i 1) i)
      (fun q => KerRealPuncturedKernel933.newtonian q *
        KerRealNewtonianTestIntegrability944.scalarLaplacian phi q) (Set.Icc a b) :=
  fun q hq => (KerRealGreenDifferential954.green_differential phi hphi q
    (ne_zero_of_mem_box hzero hq)).2

theorem rectangular_green
    (phi : Z → ℝ) (hphi : ContDiff ℝ (∞ : WithTop ℕ∞) phi)
    (a b : Z) (hab : ∀ j : Fin 3, a j < b j)
    (hzero : (0 : Z) ∉ Set.Icc a b) :
    IntegrableOn (fun q => KerRealPuncturedKernel933.newtonian q *
      KerRealNewtonianTestIntegrability944.scalarLaplacian phi q)
      (Set.Icc a b) (volume : Measure Z) ∧
    (∀ j : Fin 3,
      IntegrableOn (fun x : Fin 2 → ℝ =>
        KerRealGreenDifferential954.greenField phi (Fin.insertNth j (b j) x) j)
        (Set.Icc (a ∘ j.succAbove) (b ∘ j.succAbove)) volume ∧
      IntegrableOn (fun x : Fin 2 → ℝ =>
        KerRealGreenDifferential954.greenField phi (Fin.insertNth j (a j) x) j)
        (Set.Icc (a ∘ j.succAbove) (b ∘ j.succAbove)) volume) ∧
    (∫ q in Set.Icc a b, KerRealPuncturedKernel933.newtonian q *
      KerRealNewtonianTestIntegrability944.scalarLaplacian phi q) =
      ∑ j : Fin 3,
        ((∫ x in Set.Icc (a ∘ j.succAbove) (b ∘ j.succAbove),
            KerRealGreenDifferential954.greenField phi (Fin.insertNth j (b j) x) j) -
         ∫ x in Set.Icc (a ∘ j.succAbove) (b ∘ j.succAbove),
            KerRealGreenDifferential954.greenField phi (Fin.insertNth j (a j) x) j) := by
  have hbulk := bulk_integrableOn phi hphi a b hzero
  have heq := divergence_eqOn_box phi hphi a b hzero
  have Hc := greenField_continuousOn_box phi hphi a b hzero
  have Hd : ∀ x ∈ (Set.pi Set.univ fun i => Set.Ioo (a i) (b i)) \ (∅ : Set Z),
      HasFDerivAt (KerRealGreenDifferential954.greenField phi)
        (fderiv ℝ (KerRealGreenDifferential954.greenField phi) x) x := by
    intro x hx
    have hmem : x ∈ Set.Icc a b :=
      ⟨fun i => (hx.1 i (Set.mem_univ i)).1.le, fun i => (hx.1 i (Set.mem_univ i)).2.le⟩
    exact KerRealGreenDifferential954.green_hasFDerivAt phi hphi x
      (ne_zero_of_mem_box hzero hmem)
  have Hi : IntegrableOn (fun q => ∑ i : Fin 3,
      (fderiv ℝ (KerRealGreenDifferential954.greenField phi) q) (Pi.single i 1) i)
      (Set.Icc a b) (volume : Measure Z) :=
    hbulk.congr_fun heq.symm measurableSet_Icc
  have hdiv := integral_divergence_of_hasFDerivWithinAt_off_countable (n := 2) (E := ℝ)
    (a := a) (b := b) (hle := fun i => (hab i).le)
    (f := KerRealGreenDifferential954.greenField phi)
    (f' := fun x => fderiv ℝ (KerRealGreenDifferential954.greenField phi) x)
    (s := ∅) (hs := Set.countable_empty) (Hc := Hc) (Hd := Hd) (Hi := Hi)
  refine ⟨hbulk, fun j => ⟨face_integrableOn phi hphi a b hzero j ⟨(hab j).le, le_rfl⟩,
    face_integrableOn phi hphi a b hzero j ⟨le_rfl, (hab j).le⟩⟩, ?_⟩
  exact (setIntegral_congr_fun measurableSet_Icc heq.symm).trans hdiv

end KerRealRectangularGreen956
