import Input3MaskedGreenHeight
open Set Filter MeasureTheory CubeOrthogonality1160 Input3AllPeriodSeparation
open GmOffDiagSym159 GmOffDiagOverlap159 Input3SeparatedKernel KWTargetPerturbation KWMW268 KWMW272 KWFmu370
open Input3ForcedFlux (forcingModes)
open Input3AllPeriod (branch)
open Input3ContinuousWindow (waveSum regularized smoothReadout box window)
open scoped Matrix Interval Topology
set_option autoImplicit false
noncomputable section
namespace Input3MaskedGreen

def rowSymbol (h : Fin 5) (y : ℝ) (n : Label) : M24 := mult h 1 n y

theorem row_product (h : Fin 5) (y s : ℝ) (n : Label) :
    rowSymbol h y n*coeff 0 y s n=coeff h y s n := by
  fin_cases h <;> simp [rowSymbol,coeff,mult,Matrix.smul_mul]

def rowInner (h : Fin 5) (S : Finset Label) (m : Label→ℂ) (G : Point→St)
    (y s : ℝ) (x : Space) (i : Fin 24) := innerSymbol S m (coeff h y s) G s x i

theorem five_rows (S : Finset Label) (m : Label→ℂ) (V G : Point→St)
    (hc : ContinuousOn G Slab) (hi : IntegrableOn G (Q0box 0))
    {y b : ℝ} (hy : 0<y) (hyb : y≤b) (hb : b<4)
    (hmode : ∀ n i, profile 0 V y n i =
      (∫ s in (0:ℝ)..y, (branch true 0 n y s).mulVec (forcingModes 0 n G s) i) +
      (∫ s in y..b, (branch false 0 n y s).mulVec (forcingModes 0 n G s) i))
    (h : Fin 5) (x : Space) (i : Fin 24) :
    IntervalIntegrable (fun s => rowInner h S m G y s x i) volume 0 b ∧
    (∑ n∈S, (m n*phase 3 n x)*(rowSymbol h y n).mulVec (profile 0 V y n) i) =
      ∫ s in (0:ℝ)..b, rowInner h S m G y s x i := by
  simpa only [leftInner,row_product,rowInner] using left_finite S m (rowSymbol h y) V G hc hi hy hyb hb hmode x i

theorem smooth_readout (V G : Point→St) (hc : ContinuousOn G Slab) (hi : IntegrableOn G (Q0box 0))
    {y : ℝ} (hy : 0<y) (hy3 : y≤3)
    (hmode : ∀ n i, profile 0 V y n i =
      (∫ s in (0:ℝ)..y, (branch true 0 n y s).mulVec (forcingModes 0 n G s) i) +
      (∫ s in y..3, (branch false 0 n y s).mulVec (forcingModes 0 n G s) i))
    (T : ℕ) (x : Space) (i : Fin 24) :
    IntervalIntegrable (fun s => inner (box T) (fun n => (window T n:ℂ)) G y s x i) volume 0 3 ∧
    smoothReadout T (slice V y i) x =
      ∫ s in (0:ℝ)..3, inner (box T) (fun n => (window T n:ℂ)) G y s x i := by
  have h := five_rows (box T) (fun n => (window T n:ℂ)) V G hc hi hy hy3 (by norm_num) hmode 0 x i
  refine ⟨h.1,Eq.trans ?_ h.2⟩
  apply Finset.sum_congr rfl
  intro n _
  have he : coefficient 3 (slice V y i) (-n)=profile 0 V y n i := by
    simp only [profile,chartCoefficient,(show a 0=3 by norm_num [a])]
    rfl
  simp only [rowSymbol,mult,if_pos rfl,if_true,Matrix.one_mulVec]
  rw [he]
  ring

end Input3MaskedGreen
