import Input3MovingNormalOuter
import Input3MovingJoin

open MeasureTheory KWTargetPerturbation Input3PhysicalKernel Input3Shell Input3HolderRadial
open Input3SeparatedKernel Input3SourceBand Input3MovingWindow MWLitSmoothCutoffAdmissibility1197
set_option autoImplicit false
noncomputable section
namespace Input3MovingNormal

theorem vertical {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ) :
    ∃ B : ℝ, 0<B ∧ ∀ (i : Fin 5) (x : Space) (y Y : ℝ), 0<y → y<4 → 0<Y → Y<4 →
      0 < |Y-y| → |Y-y| ≤ y/2048 →
      (∫ q, ‖far ζ i (pt x y) q-far ζ i (pt x Y) q‖ ∂sourceMeasure) ≤ B*(|Y-y|/y)^(1/3:ℝ) := by
  obtain ⟨D,hD,h⟩ := outer hζ
  obtain ⟨C,hC,H⟩ := Input3MovingJoin.bound hζ
  refine ⟨C+D,by linarith,?_⟩
  intro i x y Y hy hy4 hY hY4 hw hstep
  have O := h i x y Y hy hy4 hY hY4 hw (by linarith)
  have hp : pt x y∈KWMW272.Slab := (pt_slab ..).mpr ⟨hy,hy4⟩
  have hb : pt x Y∈KWMW272.Slab := (pt_slab ..).mpr ⟨hY,hY4⟩
  exact H i hp hb hw (by simpa only [pt_height] using hstep)
    (by rw [pt_radius,abs_sub_comm];linarith) O.1 O.2

end Input3MovingNormal
