import First637R277
set_option autoImplicit false
noncomputable section
namespace KWHx637
open KWHx608 KWHx612 KWSzaHtail258 KWSeamm280
open KWStaticKWDerivatives KWStaticKWAlgebra KWStaticKWReconstruction
open KWOperatorConjugation KWPrincipalSymbol KWA3StaticTimeSplit
open KWTargetApproximation KWTargetPerturbation
open scoped ContDiff

theorem liftImag_smooth (v : X3 → CValue) (hv : Test603 v) (b : Bool)
    (i : Fin 4) (k : Fin 3) :
    ContDiff ℝ ∞ (fun p => (if b then (liftImag603 v).1 else (liftImag603 v).2) p i k) := by
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true]
  all_goals
    dsimp [liftImag603]
    exact Complex.imCLM.contDiff.comp
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 8 × Fin 3 => ℂ) _).contDiff.comp
        (hv.1.comp (contDiff_pi.mpr fun j => contDiff_apply ℝ ℝ j.succ)))

theorem spatial_continuous (u : KWTargetPerturbation.Field)
    (hu : ∀ i k, ContDiff ℝ ∞ (fun p => u p i k)) :
    Continuous (spatialDerivatives u) := by
  apply continuous_pi
  intro a
  apply continuous_pi
  intro i
  apply continuous_pi
  intro k
  dsimp [spatialDerivatives, derivatives]
  by_cases ha : a = 0
  · simp only [ha, if_true]; exact continuous_const
  · simp only [ha, if_false]; exact coord_continuous _ (hu i k) a

theorem connection_continuousAt (d : Data) (hs : KWMinimumTarget.ScalarSmooth d)
    (p : KWTargetPerturbation.Point) (hp : p ∈ halfSpace) : ContinuousAt (staticBackground d).1 p := by
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro k
  have hg (j : Fin 3) := (KWTargetFermiCoefficientRegularity.gradient_c1_at d hs p hp j).continuousAt
  change ContinuousAt (fun q => connection (U d) q i k) p
  fin_cases i <;> fin_cases k <;>
    simp [connection, reconstructedA, staticA]
  all_goals first | exact continuousAt_const | exact hg _ | exact (hg _).neg

@[fun_prop] theorem bracket_continuous {E : Type*} [TopologicalSpace E]
    (f g : E → Vec) (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => bracket (f x) (g x)) := by
  apply continuous_pi
  intro k
  fin_cases k <;> simp [bracket] <;> fun_prop

@[fun_prop] theorem hodge_continuous {E : Type*} [TopologicalSpace E]
    (B : E → Fin 4 → Fin 4 → Vec) (hB : Continuous B) (i j : Fin 4) :
    Continuous (fun x => hodge (B x) i j) := by
  fin_cases i <;> fin_cases j <;> simp [hodge] <;> fun_prop

@[fun_prop] theorem linearB_continuous {E : Type*} [TopologicalSpace E]
    (A P a b : E → Fields) (db : E → Jets)
    (hA : Continuous A) (hP : Continuous P) (ha : Continuous a)
    (hb : Continuous b) (hdb : Continuous db) :
    Continuous (fun x => linearB (A x) (P x) (a x) (b x) (db x)) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  simp only [linearB, cov]
  fun_prop

attribute [local irreducible] KWTargetApproximation.staticBackground

theorem rows_continuous : Continuous
    (fun z : Fields × Fields × Fields × Fields × Jets × Jets =>
      orderedRows z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2) := by
  apply continuous_pi
  intro r
  fin_cases r <;> simp [orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov]
  all_goals fun_prop

theorem normalize_continuous : Continuous KWA3StaticTimeSplit.normalize := by
  apply continuous_pi
  intro r
  apply continuous_pi
  intro k
  fin_cases r <;> simp [KWA3StaticTimeSplit.normalize] <;> fun_prop

theorem transverse_continuousAt (d : Data) (hs : KWMinimumTarget.ScalarSmooth d)
    (u : Correction) (hu : ∀ b : Bool, ∀ i k,
      ContDiff ℝ ∞ (fun p => (if b then u.1 else u.2) p i k))
    (p : KWTargetPerturbation.Point) (hp : p ∈ halfSpace) : ContinuousAt (transverseAt d u) p := by
  have h1 : Continuous u.1 := continuous_pi fun i => continuous_pi fun k => (hu true i k).continuous
  have h2 : Continuous u.2 := continuous_pi fun i => continuous_pi fun k => (hu false i k).continuous
  have hd1 := spatial_continuous u.1 (hu true)
  have hd2 := spatial_continuous u.2 (hu false)
  have hP := (KWTargetFermiCoefficientRegularity.staticHiggs_c1_at d hs p hp).continuousAt
  have htuple : ContinuousAt (fun q => ((staticBackground d).1 q,
      (staticBackground d).2 q, u.1 q, u.2 q, spatialDerivatives u.1 q,
      spatialDerivatives u.2 q)) p :=
    (connection_continuousAt d hs p hp).prodMk
      (hP.prodMk (h1.continuousAt.prodMk
        (h2.continuousAt.prodMk (hd1.continuousAt.prodMk hd2.continuousAt))))
  have hrows := rows_continuous.continuousAt.comp htuple
  change ContinuousAt (fun q => normalize (orderedRows ((staticBackground d).1 q)
    ((staticBackground d).2 q) (u.1 q) (u.2 q) (spatialDerivatives u.1 q)
    (spatialDerivatives u.2 q))) p
  exact normalize_continuous.continuousAt.comp hrows

theorem actionContinuous (d : Data) (hs : KWMinimumTarget.ScalarSmooth d)
    (v : X3 → CValue) (hv : Test603 v) : ActionContinuous608 d v := by
  apply continuous_of_tsupport
  intro x hx
  have hsub : tsupport (action603 d v) ⊆ tsupport v := by
    apply closure_minimal ?_ isClosed_closure
    intro y hy
    by_contra hn
    exact hy (action_zero_off_support d v y hn)
  have hp : eT.symm (0,x) ∈ halfSpace := hv.2.2 (hsub hx)
  have hr := transverse_continuousAt d hs (liftReal603 v) (liftReal_smooth v hv) _ hp
  have hi := transverse_continuousAt d hs (liftImag603 v) (liftImag_smooth v hv) _ hp
  have he : Continuous (fun y : X3 => eT.symm (0,y)) := by
    have heq : (fun y : X3 => eT.symm (0,y)) =
        (fun y : X3 => ![(0 : ℝ), y 0, y 1, y 2]) := by
      funext y i
      fin_cases i <;> rfl
    rw [heq]
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_const
    · exact continuous_apply 0
    · exact continuous_apply 1
    · exact continuous_apply 2
  have hrc := hr.comp (f := fun y : X3 => eT.symm (0,y)) (he.continuousAt (x := x))
  have hic := hi.comp (f := fun y : X3 => eT.symm (0,y)) (he.continuousAt (x := x))
  apply (PiLp.continuousLinearEquiv (𝕜 := ℝ) (p := 2) (β := fun _ : Fin 8 × Fin 3 => ℂ)).symm.continuousAt.comp
  apply continuousAt_pi.mpr
  intro rk
  exact ((continuousAt_pi.mp (continuousAt_pi.mp hrc rk.1) rk.2).ofReal).add
    (continuousAt_const.mul ((continuousAt_pi.mp (continuousAt_pi.mp hic rk.1) rk.2).ofReal))

noncomputable def actionLpUncond (d : Data) (hs : KWMinimumTarget.ScalarSmooth d)
    (v : testSpace) : Carrier muX := actionLp d v v.property (actionContinuous d hs v v.property)

theorem actionLpUncond_rep (d : Data) (hs : KWMinimumTarget.ScalarSmooth d)
    (v : testSpace) : actionLpUncond d hs v =ᵐ[muX] action603 d v :=
  actionLp_rep d v v.property (actionContinuous d hs v v.property)
end KWHx637
