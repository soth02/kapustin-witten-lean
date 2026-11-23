import Input3PairedEmbedding
import Input3ImagePhysicalData

open KWTargetPerturbation KWXprimeU1 Input3PhysicalKernel Input3SourceHeight Input3SourceModes
open GmOffDiagSym159 Input3SeparatedKernel CubeOrthogonality1160
open MWLitSpModeContract784 (ModeState embedModeProfile cast24 M3Tmode slotMat)
open MWLitLprimePhysicalLinearMap772 (Jop Jop_apply)
open MWLitCpackElaboration1201 (Cpack1201 Cpack1201_apply)
set_option autoImplicit false
noncomputable section
namespace Input3PairedImage

noncomputable def source (n : Lattice) (g : ℝ → ModeState) :=
  Input3ImageData.weighted (fun p => Jop (embedModeProfile n g p))

noncomputable def forcing (g : ℝ → ModeState) (s : ℝ) := encode (s • M3Tmode (g s))

theorem embed_matrix (n : Lattice) (w : ℝ → ModeState) (p : Point)
    (B : Matrix (Fin 24) (Fin 24) ℝ) :
    B.mulVec (KWXprimeU0.flat (embedModeProfile n w p)) =
      KWXprimeU0.flat (embedModeProfile n (fun t => slotMat B (w t)) p) := by
  simp only [embedModeProfile,LinearEquiv.apply_symm_apply,Matrix.mulVec_add,Matrix.mulVec_smul]
  rfl

theorem source_eq (n : Lattice) (g : ℝ → ModeState) (p : Point) :
    source n g p = embedModeProfile n (fun s => s • M3Tmode (g s)) p := by
  apply KWXprimeU0.flat.injective
  rw [source,Input3ImageData.weighted,Jop_apply,Cpack1201_apply,LinearEquiv.apply_symm_apply,
    map_smul,Matrix.mulVec_smul]
  change p 3 • (cast24 (KWXprimeU0.M 3).transpose).mulVec _ = _
  rw [embed_matrix]
  simp only [embedModeProfile,LinearEquiv.apply_symm_apply,smul_add,Pi.smul_apply]
  simp only [smul_comm (p 3),M3Tmode]

theorem source_coord (n : Lattice) (g : ℝ → ModeState) (x : Tangent) (s : ℝ) (l : Fin 24) :
    coord l (source n g (pt x s)) = ((phase 3 n x * forcing g s l).re : ℂ) := by
  rw [source_eq,embed_coord]
  rfl

theorem projector_embed (n : Lattice) (w : ℝ → ModeState) (p : Point) :
    KWXprimeU0.PiPlus (embedModeProfile n w p) =
      embedModeProfile n (fun s => slotMat (cast24 KWXprimeU0.PiCoord) (w s)) p := by
  apply KWXprimeU0.flat.injective
  change KWXprimeU0.flat (KWXprimeU0.flat.symm _) = _
  rw [LinearEquiv.apply_symm_apply]
  exact embed_matrix n w p _

theorem projection_coord (n : Lattice) (w : ℝ → ModeState) (x : Tangent) (s : ℝ) (l : Fin 24) :
    coord l (KWXprimeU0.PiPlus (embedModeProfile n w (pt x s))) =
       ((phase 3 n x * (cR KWXprimeU0.PiCoord).mulVec (encode (w s)) l).re : ℂ) := by
  rw [projector_embed,embed_coord]
  have h : (cR KWXprimeU0.PiCoord).mulVec (encode (w s)) l =
      encode (slotMat (cast24 KWXprimeU0.PiCoord) (w s)) l := Input3SourceHeight.real_action _ _ _
  rw [h]

end Input3PairedImage
