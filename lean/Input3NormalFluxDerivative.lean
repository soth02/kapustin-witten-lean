import Input3PhysicalDivergenceIdentity
import Input3PhysicalFluxSlices
import Input3SliceIntegralContinuity
import Input3FluxFourierRows
open Set Filter MeasureTheory KWTargetPerturbation KWMW268 KWMW272 KWFmu370 KWGraph545
open Input3AllPeriodSeparation (profile Label)
open Input3OriginalProjectors (band)
open Input3PhysicalKernel (pt)
open CubeOrthogonality1160 (Q)
open MWLitLprimePhysicalLinearMap772 (Mop lphysSlab)
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Input3EnergyDivergence

theorem derivative_of_flux (k : ℕ) (F : Fin 4→Point→ℂ) (hf : ∀ i,DifferentiableOn ℝ (F i) Slab)
    (hper : ∀ (j : Fin 3) (p : Point), p∈Slab → F j.castSucc (p+Pi.single j.castSucc (2*a k))=F j.castSucc p)
    (W : Point→ℂ) (hw : ContinuousOn W Slab) (he : ∀ p∈Q0box k, ∑ i,fderiv ℝ (F i) p (Pi.single i 1)=W p)
    {y : ℝ} (hy : y∈band) :
    HasDerivAt (fun t => ∫ x in Q (a k),F 3 (pt x t)) (∫ x in Q (a k),W (pt x y)) y := by
  let V := fun t => ∫ x in Q (a k),W (pt x t)
  let A := fun t => ∫ x in Q (a k),F 3 (pt x t)
  let b := y/2
  have hb : 0<b := half_pos hy.1
  have hby : b<y := by dsimp only [b];linarith [hy.1]
  have hc : ContinuousOn V band := fun _ hz => (slice_integral_cont k hw hz).continuousWithinAt
  have hi := ContinuousOn.intervalIntegrable_of_Icc (μ:=volume) hby.le
    (hc.mono (show Icc b y⊆band from fun z hz => ⟨hb.trans_le hz.1,hz.2.trans_lt hy.2⟩))
  have hD := intervalIntegral.integral_hasDerivAt_right hi (hc.stronglyMeasurableAtFilter isOpen_Ioo _ hy)
    ((hc y hy).continuousAt (isOpen_Ioo.mem_nhds hy))
  apply (hD.const_add (A b)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hby hy.2] with t ht
  have H := box_flux k F hf hper W hw he hb ht.1.le ht.2
  rw [integral_slice k W hw hb ht.1.le ht.2] at H
  change A t=A b+∫ z in b..t,V z
  change (∫ z in b..t,V z)=A t-A b at H
  rw [H];abel

/-- Classical derivative of the Fourier normal flux on each interior slice.
The physical field itself only needs to be differentiable. -/
theorem normal_derivative (k : ℕ) (n : Label) {U : Point→St} (h : DifferentiableOn ℝ U Slab)
    (hp : PeriodicInterior k U) (hz : EqOn (lphysSlab U) 0 (Q0box k)) {y : ℝ} (hy : y∈band) :
    HasDerivAt (fun t => profile k (fun p => Mop 3 (U p)) t n) (fourierRows k n U y) y := by
  apply hasDerivAt_pi.mpr
  intro l
  have d := derivative_of_flux k (flux k n l U) (flux_diff k n l h) (flux_per k n l hp)
    (bulk k n l U) (bulk_cont k n l h)
    (fun p hq => divergence k n l ((h p hq.2).differentiableAt (Slab_open.mem_nhds hq.2)) (hz hq)) hy
  simpa only [flux_read,bulk_read k n l h hy] using d.const_mul (normalization k)

end Input3EnergyDivergence
