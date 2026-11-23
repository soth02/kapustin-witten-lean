import Input3PairedPacking
import Input3PairedSamples
import Input3NonzeroImage

open KWTargetPerturbation KWXprimeU1 Input3PhysicalKernel Input3SourceHeight Input3SourceModes
open GmOffDiagSym159 Input3SeparatedKernel Input3SourceInverse CubeOrthogonality1160
open MWLitSpModeContract784 (ModeState embedModeProfile ModeAdmissible Amode Hmode M3Tmode)
open MWLitLprimePhysicalLinearMap772 (lphysSlab Jop)
open MeasureTheory Set Filter
open scoped Matrix Topology
set_option autoImplicit false
noncomputable section
namespace Input3PairedImage

theorem atHeight_eq (x : Tangent) (s : ℝ) : pt x s = atHeight x s := by
  funext j
  refine Fin.lastCases ?_ (fun t => ?_) j
  · exact (pt_height x s).trans (atHeight_y x s).symm
  · simp [pt,Fin.snoc_castSucc,atHeight_tangential]

theorem trace (n : Lattice) (hn : n ≠ 0) (w : ℝ → ModeState) (U : Point → KWFmu370.St)
    (he : EqOn U (embedModeProfile n w) (KWMW268.Q0box 0)) (hT : TraceBC U) (k : Fin 24) :
    Tendsto (fun s => (cR KWXprimeU0.PiCoord *ᵥ encode (w s)) k) (𝓝[<] 4) (𝓝 0) := by
  obtain ⟨z,hz,hI⟩ := quarter n hn
  let H := fun p => KWXprimeU0.PiPlus (U p)
  have tr (x : Tangent) : Tendsto (fun s => coord k (H (pt x s))) (𝓝[<] 4) (𝓝 0) := by
    have h := hT x
    rw [nhdsWithin_Ioo_eq_nhdsLT (by norm_num : (0:ℝ)<4)] at h
    simpa only [H,atHeight_eq,map_zero,Function.comp_def] using
      (((coord k).continuous.tendsto 0).comp h)
  have lim := (tr 0).sub (tendsto_const_nhds (x := Complex.I) |>.mul (tr z))
  simp only [mul_zero,sub_zero] at lim
  apply lim.congr'
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0:ℝ)<4)] with s hs
  have hx (x : Tangent) (hx : pt x s ∈ KWMW268.Q0box 0) :
      coord k (H (pt x s)) = ((phase 3 n x * (cR KWXprimeU0.PiCoord *ᵥ encode (w s)) k).re : ℂ) := by
    dsimp only [H]
    rw [he hx,projection_coord]
  exact (sample n z hI H (fun t => cR KWXprimeU0.PiCoord *ᵥ encode (w t)) s k
    (hx 0 (origin_Q hs)) (hx z (hz s hs))).symm

theorem image_ode (n : Lattice) (hn : n ≠ 0) (w g : ℝ → ModeState)
    (hw : ∀ s ∈ Ioo (0:ℝ) 4, DifferentiableAt ℝ w s)
    (hphys : ∀ p ∈ KWMW268.Q0box 0, lphysSlab (embedModeProfile n w) p = Jop (embedModeProfile n g p))
    (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 4) (k : Fin 24) :
    HasDerivAt (fun t => encode (w t) k) (rhs n (fun t => encode (w t)) (forcing g) s k) s := by
  have adm (v : ℝ → ModeState) : ModeAdmissible n v := fun h => False.elim (hn h)
  have he := (MWLitSpModeOdeIffLphysSlabLean805.mode_ode_iff_lphys_slab n w g (adm w) (adm g) hw).2
    hphys s hs
  apply (encode_deriv (hw s hs) k).congr_deriv
  rw [he,rhs,encode_generator]
  simp only [forcing,encode,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Complex.ofReal_add,Complex.ofReal_mul]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hs.1.ne']
  ring

end Input3PairedImage
