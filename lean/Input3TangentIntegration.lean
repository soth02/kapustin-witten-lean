import Input3TangentWeight
import Input3VectorCubeFTC

open KWTargetPerturbation KWXprimeU1 MeasureTheory Set
open Input3FiniteChart (Space angle)
open Input3PhysicalKernel (pt pt_height pt_slab)
open Input3OriginalProjectors
open KWFmu370 (St)
open MWLitSpModeContract784 (xi phase modeKernel)
set_option autoImplicit false
noncomputable section
namespace Input3ModeCommutation

theorem six_single {ι : Type*} [DecidableEq ι] (i : ι) :
    (6:ℝ) • (Pi.single i 1 : ι → ℝ) = Pi.single i 6 := by
  funext j
  by_cases h : j=i <;> simp [Pi.single_apply,h]

theorem weight_periodic (n : Label) (x z : Space) (j : Fin 3) :
    weight n x (z + Pi.single j 6) = weight n x z := by
  by_cases hn : n=0
  · simp [weight,modeKernel,hn]
  have he : x-(z+Pi.single j 6) = (x-z) - (6:ℝ) • (Pi.single j 1 : Space) := by
    rw [six_single]; abel
  change (if n=0 then 1 else 2*Real.cos (angle n (x-(z+Pi.single j 6)))) = _
  rw [if_neg hn,he,angle_line,show 6 * xi n j = (n j : ℝ)*(2*Real.pi) by unfold xi; ring,
    Real.cos_sub_int_mul_two_pi]
  simp only [weight,modeKernel,if_neg hn,angle]

noncomputable def slot (U : Point → St) (i : Fin 4) (p : Point) : St :=
  fderiv ℝ U p (Pi.single i 1)

theorem slot_cont (U : Point → St) (hc : ContDiffOn ℝ 1 U KWMW272.Slab) (i : Fin 4) :
    ContinuousOn (slot U i) KWMW272.Slab :=
  (hc.continuousOn_fderiv_of_isOpen KWMW272.Slab_open le_rfl).clm_apply continuousOn_const

theorem integral_tangent {n : Label} {t : Space} (hl : SampleLaw n t) (U : Point → St)
    (hc : ContDiffOn ℝ 1 U KWMW272.Slab) (hp : KWGraph545.PeriodicInterior 0 U)
    (x : Space) (j : Fin 3) {s : ℝ} (hs : s ∈ band) :
    moment n x (slot U j.castSucc) s =
      (Real.cos (angle n x)*xi n j) • moment n t U s -
      (Real.sin (angle n x)*xi n j) • moment n 0 U s := by
  let G := fun z : Space => weight n x z • U (pt z s)
  let K := fun (b z : Space) => weight n b z • U (pt z s)
  let a := Real.sin (angle n x)*xi n j
  let b := Real.cos (angle n x)*xi n j
  let D := fun z : Space => weight n x z • slot U j.castSucc (pt z s)
  have hG : ContDiff ℝ 1 G := (weight_smooth n x).smul (slice_smooth U hc hs)
  have hperiod (z : Space) (i : Fin 3) : G (z+Pi.single i 6) = G z := by
    dsimp only [G]; rw [weight_periodic,← six_single i,pt_add_tangent,six_single]
    have e := hp (pt z s) ((pt_slab z s).2 hs) i
    rw [show 2 * KWMW268.a 0 = 6 by norm_num [KWMW268.a]] at e
    exact congrArg (fun v : St => weight n x z • v) e
  have hd (z : Space) : fderiv ℝ G z (Pi.single j 1) = a • K 0 z - b • K t z + D z := by
    have hline := ((hasDerivAt_id' (0:ℝ)).smul_const (Pi.single j (1:ℝ) : Space)).const_add z
    have hGd : HasFDerivAt G (fderiv ℝ G z) (z + (0:ℝ) • (Pi.single j 1 : Space)) := by
      simpa using (hG.differentiable le_rfl z).hasFDerivAt
    have h1 := hGd.comp_hasDerivAt (0:ℝ) hline
    have h2 := (weight_line hl x z j).smul (shifted_deriv U hc z hs j)
    simp only [zero_smul,add_zero,one_smul] at h1 h2
    have e := h1.unique h2
    change _ = weight n x z • slot U j.castSucc (pt z s) + slope n t x j z • U (pt z s) at e
    rw [e]
    dsimp only [slope,a,b,D,K]
    module
  have H := integral_partial_zero j hG hperiod
  simp_rw [hd] at H
  have h0 : IntegrableOn (fun z => a • K 0 z) cell := (slice_int n 0 U hc.continuousOn hs).smul a
  have ht : IntegrableOn (fun z => b • K t z) cell := (slice_int n t U hc.continuousOn hs).smul b
  have hD : IntegrableOn D cell := slice_int n x _ (slot_cont U hc _) hs
  change (∫ z in cell, (a • K 0 z - b • K t z) + D z) = 0 at H
  have hsI : IntegrableOn (fun z => a • K 0 z - b • K t z) cell := h0.sub ht
  rw [integral_add hsI hD,integral_sub h0 ht,integral_smul,integral_smul] at H
  have H' : (∫ z in cell, D z) = b • (∫ z in cell, K t z) - a • (∫ z in cell, K 0 z) := by
    exact (eq_neg_of_add_eq_zero_right H).trans (neg_sub _ _)
  change (1/216:ℝ) • (∫ z in cell, D z) = b • ((1/216:ℝ) • ∫ z in cell, K t z) -
    a • ((1/216:ℝ) • ∫ z in cell, K 0 z)
  rw [H',smul_sub,smul_comm (1/216:ℝ) b,smul_comm (1/216:ℝ) a]

end Input3ModeCommutation
