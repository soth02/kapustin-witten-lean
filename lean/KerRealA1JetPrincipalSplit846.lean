import KerRealStep5RowA1LiteralSystemSmoothValue792

set_option autoImplicit false
noncomputable section
namespace KerRealA1JetPrincipalSplit846
open scoped BigOperators
open KWE3BoundOnRows176 KWE3JetRows168 KWA3OutputL2 KWE3HExt146
open KerRealStep5RowA1LiteralSystemSmoothValue792
open KerRealStep5RowA1SmoothRepRegularize789

/-- Reconstruction of the entire four-direction array, including its zero time row. -/
theorem jetOf_sum_axisJet (s : Fin 2) (w : KWCSliceJets.SliceJetValue) :
    jetOf s w = ∑ j : Fin 3, axisJet j s (derivProj j w) := by
  funext axis i k
  refine Fin.cases ?_ (fun j => ?_) axis
  · simp [jetOf, axisJet, Fin.sum_univ_succ]
  · change w (j.succ, (s,i,k)) = _
    fin_cases j <;> simp [axisJet, Fin.sum_univ_succ, derivProj_apply]

/-- The constant principal row, with the literal signed normalization retained. -/
theorem principal_split (w : KWCSliceJets.SliceJetValue) :
    pack (Krow (jetOf 0 w) (jetOf 1 w)) =
      ∑ j : Fin 3, A j (derivProj j w) := by
  rw [jetOf_sum_axisJet 0 w, jetOf_sum_axisJet 1 w]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rw [Krow_add, Krow_add, pack_add, pack_add]
  simp only [A_apply]

theorem rowMap_principal_potential (d : KWTargetApproximation.Data)
    (z : KWA3StaticSlices.SpatialPoint) (w : KWCSliceJets.SliceJetValue) :
    KWE3BoundOnRows176.rowMap d z w =
      (∑ j : Fin 3, KerRealStep5RowA1LiteralSystemSmoothValue792.A j
        (KerRealStep5RowA1SmoothRepRegularize789.derivProj j w)) +
      KerRealStep5RowA1LiteralSystemSmoothValue792.V d z
        ((WithLp.equiv 2 (KWRegularityImports.Slot → ℝ)).symm
          (fun c => z 2 * w (0,c))) := by
  rw [rowMap, principal_split, V_apply]
  change _ + _ = _ + pack (Vrow d z (fldOf (z 2) 0 w) (fldOf (z 2) 1 w))
  exact add_comm _ _

end KerRealA1JetPrincipalSplit846
