import Input3PhysicalMaskedJets
import Input3HeightLipschitz
open Set Filter KWTargetPerturbation KWMW268 KWMW272 KWGraph545 KWFmu370 GmOffDiagSym159
open Input3AllPeriodSeparation (profile Label Space)
open Input3OriginalProjectors (band)
open Input3AllPeriod (horizontal)
open Input3PhysicalKernel (pt pt_height)
open Input3ContinuousWindow (box window smoothReadout regularized waveSum)
open Input3SourceModes (coord)
open MWLitLprimePhysicalLinearMap772 (lphysSlab)
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Input3MaskedJets

def masked (T : ℕ) (U : Point→St) (l : Fin 24) := read (box T) (fun n => (window T n:ℂ)) U l

theorem readout (T : ℕ) (U : Point→St) (l : Fin 24) (x : Space) (y : ℝ) :
    masked T U l (pt x y) = smoothReadout T (fun z => coord l (U (pt z y))) x := by
  simp only [masked,read,term,phi,Input3EnergyDivergence.horizontal_pt,pt_height,profile,
    Input3AllPeriodSeparation.chartCoefficient,show a 0=3 by norm_num [a],smoothReadout,regularized,waveSum]
  apply Finset.sum_congr rfl
  intro n _
  ring

theorem value_row (S : Finset Label) (m : Label→ℂ) (U : Point→St) (l : Fin 24) (p : Point) :
    read S m U l p=row S m U l 0 p := by simp only [read,term,row,mult,if_pos rfl,if_true,Matrix.one_mulVec,mul_assoc]

theorem read_diff {U F : Point→St} (hD : DifferentiableOn ℝ U Slab) (hp : PeriodicInterior 0 U)
    (hc : ContinuousOn F Slab) (he : EqOn (lphysSlab U) F (Q0box 0))
    (S : Finset Label) (m : Label→ℂ) (l : Fin 24) {p : Point} (hS : p∈Slab) :
    DifferentiableAt ℝ (read S m U l) p := by
  apply DifferentiableAt.sum
  intro n _
  exact (differentiableAt_const (c:=m n)).mul (term_diff (Input3ForcedFlux.physical_ode 0 n hD hp hc he hS) n l)

theorem axis_bound (D : Point→L[ℝ]ℂ) {B : ℝ} (hB : 0≤B) (h : ∀ i : Fin 4, ‖D (Pi.single i 1)‖≤B) :
    ‖D‖≤4*B := by
  apply D.opNorm_le_bound (by positivity)
  intro v
  calc ‖D v‖=‖∑ i : Fin 4, v i • D (Pi.single i 1)‖ := by
          conv_lhs => rw [←Input3Localization.unit_sum v,map_sum]
          simp only [map_smul]
    _ ≤ ∑ i : Fin 4, ‖v i • D (Pi.single i 1)‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin 4, ‖v‖*B := Finset.sum_le_sum (fun i _ => by
          rw [norm_smul];exact mul_le_mul (norm_le_pi_norm v i) (h i) (norm_nonneg _) (norm_nonneg _))
    _ = _ := by simp;ring

theorem jet_bounds {U F : Point→St} (hD : DifferentiableOn ℝ U Slab) (hp : PeriodicInterior 0 U)
    (hc : ContinuousOn F Slab) (he : EqOn (lphysSlab U) F (Q0box 0))
    (S : Finset Label) (m : Label→ℂ) (l : Fin 24) {p : Point} (hS : p∈Slab) {B : ℝ}
    (hB : 0≤B) (hr : ∀ i : Fin 5, ‖row S m U l i p‖≤B*p 3) (hs : ‖source S m F l p‖≤1) :
    ‖read S m U l p‖≤B*p 3 ∧ ‖fderiv ℝ (read S m U l) p‖≤4*(B+1) := by
  refine ⟨(value_row S m U l p) ▸ hr 0,axis_bound _ (by linarith) (fun i => ?_)⟩
  have e := congrArg norm (read_slot hD hp hc he S m l hS i)
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hS.1] at e
  apply le_of_mul_le_mul_left (a:=p 3) _ hS.1
  rw [e]
  apply (norm_add_le _ _).trans
  apply (add_le_add (hr i.succ) (show ‖(if i=3 then (p 3:ℂ)*source S m F l p else 0)‖≤p 3 from ?_)).trans_eq (by ring)
  split
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hS.1]
    exact mul_le_of_le_one_right hS.1.le hs
  · simpa only [norm_zero] using hS.1.le

/-- Frequency thresholds may depend on any fixed positive height floor. The single
height-growth constant is uniform as that floor tends to zero. -/
def LocalRows (U F : Point→St) (Γ : Set Point) : Prop := ∃ d B : ℝ, 0<d ∧ 0≤B ∧
  ∀ p∈Γ, ∀ a : ℝ, 0<a → ∀ᶠ T : ℕ in atTop, ∀ q∈Slab, dist q p<d → a≤q 3 → q 3≤2 → ∀ l : Fin 24,
    (∀ i : Fin 5, ‖row (box T) (fun n => (window T n:ℂ)) U l i q‖≤B*q 3) ∧
      ‖source (box T) (fun n => (window T n:ℂ)) F l q‖≤1

end Input3MaskedJets
