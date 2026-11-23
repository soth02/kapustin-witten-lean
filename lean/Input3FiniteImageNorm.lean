import Input3OriginalDimg920

open Set KWTargetPerturbation KWXprimeU1 KWFprime255 Input3ImageData Input3SourceCutoffs
open MWLitLprimeCLM775 MWLitCpackElaboration1201 Input3FiniteDimg
set_option autoImplicit false
noncomputable section
namespace Input3ImageNorm

/-- The actual packed representative of any Fprime datum obeys the operator norm bound. -/
theorem weighted_norm (f : Fprime) {F : Point → KWFmu370.St}
    (hF : EqOn F (KWFmu387.TVq 0 KWFmu370.St (1/3) 0 f.val.val) (KWMW268.Q0box 0)) :
    NN (weighted F) ≤ ‖Cpack1201‖ * ‖f‖ := by
  have h : EqOn (weighted F) (fun p => Cpack1201 (yField f p)) (KWMW268.Q0box 0) :=
    fun _ hp => by simp only [weighted,yField,hF hp]
  rw [NN_congr h,fprime_norm_formula,Nf]
  exact NN_clm_le Cpack1201 (Nf_bdd f)

theorem actual_inputs (f : Fprime) :
    ∃ F : Point → KWFmu370.St, ContinuousOn F KWMW272.Slab ∧ KWGraph545.PeriodicInterior 0 F ∧
    EqOn F (KWFmu387.TVq 0 KWFmu370.St (1/3) 0 f.val.val) (KWMW268.Q0box 0) ∧
    ContinuousOn (weighted F) KWMW272.Slab ∧ KWGraph545.PeriodicInterior 0 (weighted F) ∧
    (BddAbove (VSet (weighted F)) ∧ BddAbove (HSet (weighted F))) ∧ NN (weighted F) ≤ ‖Cpack1201‖ * ‖f‖ := by
  obtain ⟨F,hc,hp,he,C,hC,hR⟩ := f.property
  refine ⟨F,hc,hp,he,Cpack1201.continuous.comp_continuousOn ((continuous_apply 3).continuousOn.smul hc),?_,?_,weighted_norm f he⟩
  · intro p hs j
    have hne : (3:Fin 4) ≠ j.castSucc := Ne.symm (Fin.castSucc_ne_last j)
    simp only [weighted,Pi.add_apply,Pi.single_eq_of_ne hne,add_zero,hp p hs j]
  · exact bdd_of_rho (mul_nonneg (norm_nonneg _) hC) (rho_clm Cpack1201 hR)

/-- L8 for arbitrary finite projected sums from the sole remaining uniform action bound. -/
theorem l8_of_uniform_action (PiX : (Fin 3 → ℤ) → Xprime →ₗ[ℝ] Xprime) (hI2 : ProjectionChart PiX)
    (B : ℝ) (hB : 0 ≤ B)
    (hOp : ∀ H : Point → KWFmu370.St, ContinuousOn H KWMW272.Slab → KWGraph545.PeriodicInterior 0 H →
      (BddAbove (VSet H) ∧ BddAbove (HSet H)) → ∀ i : Fin 5, NN (action i H) ≤ B * NN H)
    (S : Finset (Fin 3 → ℤ)) (w : (Fin 3 → ℤ) → Xprime) :
    ‖∑ n ∈ S, PiX n (w n)‖ ≤ 5 * ‖Cpack1201‖ * B * ‖LprimeLin (∑ n ∈ S, PiX n (w n))‖ := by
  let u := ∑ n ∈ S, PiX n (w n)
  obtain ⟨F,hc,hp,he,hgc,hgp,hb,hN⟩ := actual_inputs (LprimeLin u)
  have hImage (p : Point) (h : p ∈ KWMW268.Q0box 0) :=
    Input3FiniteChart.dimg_actual PiX hI2 S w F hc hp he p h
  have h0 : NN (chart u) = NN (action 0 (weighted F)) :=
    NN_congr (fun p h => ((hImage p h).1).symm)
  have hj (j : Fin 4) : NN (RhoD (chart u) j) = NN (action j.succ (weighted F)) :=
    NN_congr (fun p h => ((hImage p h).2 j).symm)
  have C (i : Fin 5) := (hOp _ hgc hgp hb i).trans (mul_le_mul_of_nonneg_left hN hB)
  change ‖u‖ ≤ 5 * ‖Cpack1201‖ * B * ‖LprimeLin u‖
  rw [xprime_norm_formula,KWXprimeCore292.Nx]
  change NN (chart u) + (∑ j : Fin 4, NN (RhoD (chart u) j)) ≤ _
  rw [h0,Fin.sum_univ_four,hj,hj,hj,hj]
  linarith [C 0,C (0:Fin 4).succ,C (1:Fin 4).succ,C (2:Fin 4).succ,C (3:Fin 4).succ,
    show 5 * ‖Cpack1201‖ * B * ‖LprimeLin u‖ = 5 * (B * (‖Cpack1201‖ * ‖LprimeLin u‖)) by ring]

end Input3ImageNorm
