import Input2AnnularPolarExtension212
import CurryIso312R277
set_option autoImplicit false
open MeasureTheory Set KWSeamm280 KWSzaHtail258
open scoped ENNReal
namespace Input2AnnularAngularCurry212
theorem actual_annular_angular_curry
    (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarData d)
    (u : (LinearPMap.adjoint (KWHx644.T_d d hs.1)).domain)
    (c r0 r1 : ℝ) (hc : c = d.a ∨ c = -d.a)
    (hr0 : 0 < r0) (hr01 : r0 < r1)
    (hsep : r1 < 2 * |d.a| ∨ d.a = 0) :
  let sigma : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere).restrict
      {omega : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
        0 < (omega : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)})
  ∃ G : Lp (Lp CValue 2 sigma) 2 (volume : Measure ℝ),
    ∀ᵐ R ∂(volume : Measure ℝ),
      (((G : ℝ → Lp CValue 2 sigma) R) :
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → CValue) =ᵐ[sigma]
        (fun omega =>
          if r0 < R ∧ R < r1 then
            Real.sqrt (R /
                (omega : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)) •
              (((u : Carrier muX) : X3 → CValue)
                (fun j : Fin 3 =>
                  (if j = 0 then c else 0) +
                    R * (omega : EuclideanSpace ℝ (Fin 3)) j))
          else 0) := by
  intro sigma
  -- accepted 879 at the identical telescope: the actual weighted annular field is in product L2
  have h879 : MemLp _ 2 ((volume : Measure ℝ).prod sigma) :=
    Input2AnnularPolarExtension212.annular_polar_extension_memLp d hs u c r0 r1 hc hr0 hr01 hsep
  -- structural instances of the verified R1 `curryIso_of`
  haveI : SigmaFinite sigma := inferInstance
  haveI : MeasurableSpace.CountablyGenerated (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    inferInstance
  haveI : SecondCountableTopology CValue := inferInstance
  obtain ⟨C, hC⟩ : KWSeamm280.CurryIso sigma CValue := KWCurryIso292.curryIso_of
  refine ⟨C (h879.toLp _), ?_⟩
  -- fibre law of `C` composed with the product-to-nested a.e. transfer of `coeFn_toLp`
  filter_upwards [hC (h879.toLp _), Measure.ae_ae_of_ae_prod h879.coeFn_toLp] with R h1 h2
  exact h1.trans h2
end Input2AnnularAngularCurry212
