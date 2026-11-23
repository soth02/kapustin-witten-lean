import Input3AllPeriodPhysicalSource
open Set KWTargetPerturbation KWMW268 KWFmu370 CubeOrthogonality1160 GmOffDiagSym159 Input3SeparatedKernel
open MWLitLprimePhysicalLinearMap772 MWLitSpModeOdeIffLphysSlabLean805
set_option autoImplicit false
noncomputable section
namespace Input3AllPeriod

def packSource (H : ℝ→Vec) (s : ℝ) : Vec := (s:ℂ) • (cR (KWXprimeU0.M 3).transpose).mulVec (H s)

theorem unpack_normal (v : Vec) : Mop 3 (realize ((cR (KWXprimeU0.M 3).transpose).mulVec v))=realize v := by
  apply KWXprimeU0.flat.injective
  rw [flat_M,realize_map,M3_mulVec_M3T]

theorem packed_physical (k : ℕ) (n : Lattice) (H : ℝ→Vec) {p : Point} (hp : 0<p 3) :
    (p 3)⁻¹ • Jop (Mop 3 (realMode k n (packSource H) p))=realMode k n H p := by
  let z := phase (a k) n (horizontal p)
  change (p 3)⁻¹ • Jop (Mop 3 (realize (z • ((p 3:ℝ):ℂ) • (cR (KWXprimeU0.M 3).transpose).mulVec (H (p 3)))))=realize (z • H (p 3))
  rw [smul_comm z (((p 3:ℝ):ℂ)) _,←Matrix.mulVec_smul,realize_real_smul,map_smul,Jop_apply,smul_smul,
    inv_mul_cancel₀ hp.ne',one_smul,unpack_normal]

theorem action_prescribed (k : ℕ) (n : Lattice) (hn : n≠0) (H : ℝ→Vec)
    (hc : ContinuousOn (packSource H) (Ioo 0 4)) {B : ℝ} (hB : 0≤B)
    (hb : ∀ s ∈ Ioo (0:ℝ) 4, ‖packSource H s‖≤B) {p : Point} (hp : p∈KWMW272.Slab) :
    lphysSlab (realMode k n (action k n (packSource H))) p = realMode k n H p :=
  (action_physical k n hn _ hc hB hb hp).trans (packed_physical k n H hp.1)

theorem uniform_projected (k : ℕ) (n : Lattice) (w : ℝ→Vec) (p : Point) :
    ‖KWXprimeU0.PiPlus (realMode k n w p)‖ ≤ ‖realize‖*‖(cR KWXprimeU0.PiCoord).mulVec (w (p 3))‖ := by
  rw [realMode,real_projected,Matrix.mulVec_smul]
  apply (realize.le_opNorm _).trans
  rw [norm_smul]
  have h : ‖phase (a k) n (horizontal p)‖=1 := by
    unfold phase
    rw [Complex.norm_exp]
    simp [Complex.mul_re]
  rw [h,one_mul]

end Input3AllPeriod
