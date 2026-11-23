import MWLitSpModeContract784
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntegrableOn
set_option autoImplicit false
open Set MeasureTheory
namespace MWLitOriginalXprimeSliceIntegrability910

/-! Job mwlit-slicel1-910-9157ee (MW-LIT-D23-INV-SP-L8-ORIGINAL-XPRIME-SLICE-L1-910-Lean).
Lean port of accepted 907 Lemma S (PROOF 53-75): the original XPred witness is C1 on the open
slab, hence continuous along the whole fixed-height tangential slice; it is integrable on the
compact closed cube, hence on the open cube, where it agrees with the canonical chart `Tq`. -/

/-- Height coordinate of the fixed-height sample point. -/
theorem cellPoint_height (s : Fin 3 → ℝ) (y : ℝ) :
    MWLitSpModeContract784.cellPoint s y 3 = y := by
  simp only [MWLitSpModeContract784.cellPoint]
  exact dif_neg (by decide)

/-- Tangential coordinates of the fixed-height sample point. -/
theorem cellPoint_castSucc (s : Fin 3 → ℝ) (y : ℝ) (j : Fin 3) :
    MWLitSpModeContract784.cellPoint s y (Fin.castSucc j) = s j := by
  simp [MWLitSpModeContract784.cellPoint, j.isLt]

theorem continuous_cellPoint (y : ℝ) :
    Continuous (fun s : Fin 3 → ℝ => MWLitSpModeContract784.cellPoint s y) := by
  apply continuous_pi
  intro i
  by_cases h : (i : ℕ) < 3
  · simp only [MWLitSpModeContract784.cellPoint, h, dite_true]
    exact continuous_apply _
  · simp only [MWLitSpModeContract784.cellPoint, h, dite_false]
    exact continuous_const

/-- Every tangential point over an interior height lies in the open slab (uses only `hy`). -/
theorem cellPoint_mem_Slab (s : Fin 3 → ℝ) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 4) :
    MWLitSpModeContract784.cellPoint s y ∈ KWMW272.Slab := by
  show 0 < MWLitSpModeContract784.cellPoint s y 3 ∧ MWLitSpModeContract784.cellPoint s y 3 < 4
  rw [cellPoint_height]
  exact hy

/-- Open-cube tangential points over an interior height lie in the chart box `Q0box 0`. -/
theorem cellPoint_mem_Q0box {s : Fin 3 → ℝ}
    (hs : s ∈ Set.pi Set.univ (fun _ : Fin 3 => Ioo (-3 : ℝ) 3))
    {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 4) :
    MWLitSpModeContract784.cellPoint s y ∈ KWMW268.Q0box 0 := by
  have ha : KWMW268.a 0 = 3 := by norm_num [KWMW268.a]
  refine ⟨fun j => ?_, ?_, ?_⟩
  · rw [cellPoint_castSucc, ha]
    exact hs j (mem_univ j)
  · rw [cellPoint_height]
    exact hy.1
  · rw [cellPoint_height]
    exact hy.2

theorem original_xprime_slice_integrable
    (u : KWXprimeU1.Xprime) (y : ℝ) (hy : y ∈ Set.Ioo (0 : ℝ) 4) :
    IntegrableOn (fun s : Fin 3 → ℝ =>
      KWHmu396.Tq 0 0 u.val (MWLitSpModeContract784.cellPoint s y))
      (Set.pi Set.univ (fun _ : Fin 3 => Set.Ioo (-3 : ℝ) 3)) := by
  obtain ⟨w, hw, _hper, hEq, _hbd, _htr⟩ := u.property
  have hcont : Continuous (fun s : Fin 3 → ℝ => w (MWLitSpModeContract784.cellPoint s y)) :=
    hw.continuousOn.comp_continuous (continuous_cellPoint y) (fun s => cellPoint_mem_Slab s hy)
  have hIcc : IntegrableOn (fun s : Fin 3 → ℝ => w (MWLitSpModeContract784.cellPoint s y))
      (Set.pi Set.univ (fun _ : Fin 3 => Set.Icc (-3 : ℝ) 3)) :=
    hcont.continuousOn.integrableOn_compact (isCompact_univ_pi (fun _ => isCompact_Icc))
  have hIoo := hIcc.mono_set (Set.pi_mono (fun _ _ => Set.Ioo_subset_Icc_self))
  exact hIoo.congr_fun (fun s hs => hEq (cellPoint_mem_Q0box hs hy))
    (MeasurableSet.univ_pi (fun _ => measurableSet_Ioo))

end MWLitOriginalXprimeSliceIntegrability910
