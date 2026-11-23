import Input3PeriodLift
open KWTargetPerturbation KWMW268 KWFmu370 KWL0321 MWLitLprimePhysicalLinearMap772
open KWStaticKWAlgebra KWOperatorConjugation KWStaticKWReconstruction KWA4NahmTau
set_option autoImplicit false
noncomputable section
namespace Input3RawSymbol

noncomputable def jets (t : ℝ) (u : St) (d : Fin 4 → St) : KWAlignedAugmentedSource.Value :=
  let P := fun i => t • standardTriad i
  let da := fun i => (d i).1
  let db := fun i => (d i).2
  ![linearQ 0 P u.1 u.2 da db 0 1,linearQ 0 P u.1 u.2 da db 0 2,
    linearQ 0 P u.1 u.2 da db 0 3,linearQ 0 P u.1 u.2 da db 1 2,
    linearQ 0 P u.1 u.2 da db 1 3,linearQ 0 P u.1 u.2 da db 2 3,
    linearG 0 P u.1 u.2 db,gaugeS 0 P u.1 u.2 da]

theorem physical_jets (U : Point → St) {p : Point} (h : DifferentiableAt ℝ U p) :
    Pstd (corrOf U) p=jets (p 3)⁻¹ (U p) (fun i => fderiv ℝ U p (Pi.single i 1)) := by
  have e1 : derivatives (fun x => (U x).1) p = fun i => (fderiv ℝ U p (Pi.single i 1)).1 := by
    funext i
    rw [←KWA1PullbackJets.fderiv_coordinate _ _ h.fst]
    rw [h.hasFDerivAt.fst.fderiv];rfl
  have e2 : derivatives (fun x => (U x).2) p = fun i => (fderiv ℝ U p (Pi.single i 1)).2 := by
    funext i
    rw [←KWA1PullbackJets.fderiv_coordinate _ _ h.snd]
    rw [h.hasFDerivAt.snd.fderiv];rfl
  unfold Pstd KWA1Operator.physicalLinear corrOf
  dsimp only
  rw [e1,e2];rfl

noncomputable def ix (r : Fin 8) (c : Fin 3) : Fin 24 := ⟨3*r.val+c.val,by omega⟩

theorem unpack_coord (v : St) (r : Fin 8) (c : Fin 3) :
    Input3Period.unpack v r c=KWXprimeU0.flat v (ix r c) := by
  fin_cases r <;> fin_cases c <;> rfl

noncomputable def rowSum (w : Fin 24 → ℚ) (v : St) : ℝ := ∑ j, (w j:ℝ)*KWXprimeU0.flat v j

theorem flat_Mop (i : Fin 4) (v : St) (j : Fin 24) :
    KWXprimeU0.flat (Mop i v) j=rowSum (KWXprimeU0.M i j) v := by
  simp only [Mop,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply,
    Matrix.toLin'_apply];rfl

theorem flat_Bop (v : St) (j : Fin 24) :
    KWXprimeU0.flat (B1op v) j=rowSum (KWXprimeU0.B1 j) v := by
  simp only [B1op,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply,
    Matrix.toLin'_apply];rfl

noncomputable def symbol (t : ℝ) (u : St) (d : Fin 4 → St) : KWAlignedAugmentedSource.Value :=
  Input3Period.unpack (Jop ((∑ i, Mop i (d i))+t • B1op u))

theorem symbol_scalar (t : ℝ) (u : St) (d : Fin 4 → St) (r : Fin 8) (c : Fin 3) :
    symbol t u d r c=(∑ i, rowSum (KWXprimeU0.M i (ix r c)) (d i))+
      t*rowSum (KWXprimeU0.B1 (ix r c)) u := by
  rw [symbol,Jop_apply,unpack_coord,map_add,map_sum,map_smul,Pi.add_apply,Finset.sum_apply,Pi.smul_apply]
  simp only [flat_Mop,flat_Bop,smul_eq_mul]

end Input3RawSymbol
