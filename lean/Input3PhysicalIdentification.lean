import Input3PhysicalAction
import Input3KernelPairing
import Input3LiteralHR

open KWTargetPerturbation GmOffDiagSym159 GmOffDiagOverlap159 MeasureTheory
open scoped BigOperators
set_option autoImplicit false
noncomputable section
namespace Input3PhysicalKernel

theorem continuousOn (i : Fin 5) :
    ContinuousOn (fun pq : Point × Point => physical i pq.1 pq.2) {pq | Guard pq.1 pq.2} :=
  GmLiftAssy269.assy_cont269 rT guard_iff (realRow i)
    (Input3LiteralHR.literal_hr_cont i) (physical i) (onGuard i)

/-- Fibre matrix readout from the physical evaluation point (r,y) and source (0,s). -/
noncomputable def pt (r : Fin 3 → ℝ) (y : ℝ) : Point :=
  Fin.snoc r y

noncomputable def readout (i : Fin 5) (y s : ℝ) (k l : Fin 24) (r : Fin 3 → ℝ) : ℂ :=
  ((KWXprimeU0.flat (physical i (pt r y) (pt 0 s)
    (KWXprimeU0.flat.symm (Pi.single l 1))) k : ℝ) : ℂ)

theorem pt_height (r : Fin 3 → ℝ) (y : ℝ) : pt r y 3 = y := by
  change Fin.snoc (α := fun _ : Fin 4 => ℝ) r y (Fin.last 3) = y
  simp only [Fin.snoc_last]
theorem pt_slab (r : Fin 3 → ℝ) (y : ℝ) : pt r y ∈ KWMW272.Slab ↔ 0 < y ∧ y < 4 := by
  change (0 < pt r y 3 ∧ pt r y 3 < 4) ↔ _
  rw [pt_height]

theorem pt_disp (r : Fin 3 → ℝ) (y s : ℝ) : disp (pt r y) (pt 0 s) = r := by
  ext j
  simp [disp, pt, Fin.snoc_castSucc]

theorem readout_eq (i : Fin 5) {y s : ℝ} (hy : 0 < y) (hy4 : y < 4)
    (hs : 0 < s) (hs4 : s < 4) (hne : y ≠ s) (k l : Fin 24) (r : Fin 3 → ℝ) :
    readout i y s k l r = Input3SeparatedKernel.kernel i y s r k l := by
  have h : Guard (pt r y) (pt 0 s) :=
    ⟨(pt_slab _ _).2 ⟨hy,hy4⟩, (pt_slab _ _).2 ⟨hs,hs4⟩,
     (guard_iff _ _).2 (Or.inr (by simpa only [pt_height] using hne))⟩
  unfold readout
  rw [physical_entry _ _ _ h, pt_height, pt_height, pt_disp]
  rfl

/-- Negative character readout of the physical operator recovers the literal multiplier,
with no scalar left over from the volume of the horizontal cell. -/
theorem physical_fourier_recovery (i : Fin 5) {y s : ℝ} (hy : 0 < y) (hy4 : y < 4)
    (hs : 0 < s) (hs4 : s < 4) (hne : y ≠ s) (k l : Fin 24) (m : Fin 3 → ℤ) :
    (∫ r in CubeOrthogonality1160.Q 3, (starRingEnd ℂ) (CubeOrthogonality1160.phase 3 m r) *
      readout i y s k l r) = coeff i (y,s) m k l := by
  simp_rw [readout_eq i hy hy4 hs hs4 hne]
  exact Input3KernelPairing.fourier_recovery i hy hy4 hs hs4 hne k l m

theorem physical_test_pairing (i : Fin 5) {y s : ℝ} (hy : 0 < y) (hy4 : y < 4)
    (hs : 0 < s) (hs4 : s < 4) (hne : y ≠ s) (k l : Fin 24)
    (φ : (Fin 3 → ℝ) → ℂ) (hφ : IntegrableOn φ (CubeOrthogonality1160.Q 3)) :
    IntegrableOn (fun r => φ r * readout i y s k l r) (CubeOrthogonality1160.Q 3) ∧
    HasSum (fun m => (1/216 : ℂ) * coeff i (y,s) m k l *
        ∫ r in CubeOrthogonality1160.Q 3, φ r * ephase r m)
      (∫ r in CubeOrthogonality1160.Q 3, φ r * readout i y s k l r) := by
  simp_rw [readout_eq i hy hy4 hs hs4 hne]
  exact Input3KernelPairing.test_pairing i hy hy4 hs hs4 hne k l φ hφ

end Input3PhysicalKernel
