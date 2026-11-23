import Input2OrdinaryBackgroundLimit139
import Input2OrdinaryPhaseAlgebra139
set_option autoImplicit false
open Filter Set KWTargetApproximation KWTargetBoundary
open KWSzaHtail258 KWStaticKWAlgebra
namespace Input2OrdinaryGaugedPotentialLimit139

/-! Ordinary phase-gauged potential estimate, uniform in the fibre.
`Cm`/`Rc` are the accepted verbatim declarations of the skeleton's `C`/`R`
(Input2OrdinaryPhaseAlgebra139). Route: zero-jet rows are bilinear, so the
height-scaled potential is `Cm` of the height-scaled background; static time
independence moves the time-zero slice to `extendPoint q y`; `C_rot` gauges the
limit; continuity at the zero background (accepted 496) on the compact unit ball
plus real homogeneity in the fibre gives one scale for every fibre vector.
T6 variant named before the first build (attempt A1): the sign-flipped limit
`‖y • potential (R z) + R (M z)‖ ≤ eps ‖z‖` is false for nonempty compact
ordinary `K` (controls module). -/

theorem bracket_smul_left (t : ℝ) (u v : Vec) : bracket (t • u) v = t • bracket u v := by
  funext k
  fin_cases k <;> simp [bracket] <;> ring

theorem bracket_smul_right (t : ℝ) (u v : Vec) : bracket u (t • v) = t • bracket u v := by
  funext k
  fin_cases k <;> simp [bracket] <;> ring

theorem bracket_sub_left (u u' v : Vec) : bracket (u - u') v = bracket u v - bracket u' v := by
  funext k
  fin_cases k <;> simp [bracket] <;> ring

theorem bracket_sub_right (u v v' : Vec) : bracket u (v - v') = bracket u v - bracket u v' := by
  funext k
  fin_cases k <;> simp [bracket] <;> ring

theorem cov_zj (A a : Fields) (i j : Fin 4) :
    KWOperatorConjugation.cov A a 0 i j = bracket (A i) (a j) := by
  simp [KWOperatorConjugation.cov]

theorem hodge_smul (t : ℝ) (B : Fin 4 → Fin 4 → Vec) (i j : Fin 4) :
    hodge (fun i j => t • B i j) i j = t • hodge B i j := by
  fin_cases i <;> fin_cases j <;> simp [hodge]

theorem hodge_sub (B B' : Fin 4 → Fin 4 → Vec) (i j : Fin 4) :
    hodge (fun i j => B i j - B' i j) i j = hodge B i j - hodge B' i j := by
  fin_cases i <;> fin_cases j <;> simp [hodge] <;> abel

/-! Background homogeneity of the zero-jet rows. -/

theorem linearC_bg_smul (t : ℝ) (A P a b : Fields) (i j : Fin 4) :
    KWOperatorConjugation.linearC (t • A) (t • P) a b 0 i j =
      t • KWOperatorConjugation.linearC A P a b 0 i j := by
  simp only [KWOperatorConjugation.linearC, cov_zj, Pi.smul_apply, bracket_smul_left,
    bracket_smul_right, smul_sub]

theorem linearB_bg_smul (t : ℝ) (A P a b : Fields) :
    KWOperatorConjugation.linearB (t • A) (t • P) a b 0 =
      fun i j => t • KWOperatorConjugation.linearB A P a b 0 i j := by
  funext i j
  simp only [KWOperatorConjugation.linearB, cov_zj, Pi.smul_apply, bracket_smul_left,
    bracket_smul_right, smul_sub, smul_add]

theorem linearQ_bg_smul (t : ℝ) (A P a b : Fields) (i j : Fin 4) :
    KWOperatorConjugation.linearQ (t • A) (t • P) a b 0 0 i j =
      t • KWOperatorConjugation.linearQ A P a b 0 0 i j := by
  simp only [KWOperatorConjugation.linearQ, linearC_bg_smul, linearB_bg_smul, hodge_smul,
    smul_add]

theorem linearG_bg_smul (t : ℝ) (A P a b : Fields) :
    KWOperatorConjugation.linearG (t • A) (t • P) a b 0 =
      t • KWOperatorConjugation.linearG A P a b 0 := by
  simp only [KWOperatorConjugation.linearG, cov_zj, Pi.smul_apply, bracket_smul_left,
    bracket_smul_right, smul_add, smul_neg]

theorem gaugeS_bg_smul (t : ℝ) (A P a b : Fields) :
    KWOperatorConjugation.gaugeS (t • A) (t • P) a b 0 =
      t • KWOperatorConjugation.gaugeS A P a b 0 := by
  simp only [KWOperatorConjugation.gaugeS, cov_zj, Pi.smul_apply, bracket_smul_left,
    bracket_smul_right, smul_add]

/-! Background additivity (difference form) of the zero-jet rows. -/

theorem linearC_bg_sub (A P A' P' a b : Fields) (i j : Fin 4) :
    KWOperatorConjugation.linearC (A - A') (P - P') a b 0 i j =
      KWOperatorConjugation.linearC A P a b 0 i j -
        KWOperatorConjugation.linearC A' P' a b 0 i j := by
  simp only [KWOperatorConjugation.linearC, cov_zj, Pi.sub_apply, bracket_sub_left,
    bracket_sub_right]
  abel

theorem linearB_bg_sub (A P A' P' a b : Fields) :
    KWOperatorConjugation.linearB (A - A') (P - P') a b 0 =
      fun i j => KWOperatorConjugation.linearB A P a b 0 i j -
        KWOperatorConjugation.linearB A' P' a b 0 i j := by
  funext i j
  simp only [KWOperatorConjugation.linearB, cov_zj, Pi.sub_apply, bracket_sub_left,
    bracket_sub_right]
  abel

theorem linearQ_bg_sub (A P A' P' a b : Fields) (i j : Fin 4) :
    KWOperatorConjugation.linearQ (A - A') (P - P') a b 0 0 i j =
      KWOperatorConjugation.linearQ A P a b 0 0 i j -
        KWOperatorConjugation.linearQ A' P' a b 0 0 i j := by
  simp only [KWOperatorConjugation.linearQ, linearC_bg_sub, linearB_bg_sub, hodge_sub]
  abel

theorem linearG_bg_sub (A P A' P' a b : Fields) :
    KWOperatorConjugation.linearG (A - A') (P - P') a b 0 =
      KWOperatorConjugation.linearG A P a b 0 - KWOperatorConjugation.linearG A' P' a b 0 := by
  simp only [KWOperatorConjugation.linearG, cov_zj, Pi.sub_apply, bracket_sub_left,
    bracket_sub_right]
  abel

theorem gaugeS_bg_sub (A P A' P' a b : Fields) :
    KWOperatorConjugation.gaugeS (A - A') (P - P') a b 0 =
      KWOperatorConjugation.gaugeS A P a b 0 - KWOperatorConjugation.gaugeS A' P' a b 0 := by
  simp only [KWOperatorConjugation.gaugeS, cov_zj, Pi.sub_apply, bracket_sub_left,
    bracket_sub_right]
  abel

/-! Fibre homogeneity of the zero-jet rows. -/

theorem linearC_fib_smul (t : ℝ) (A P a b : Fields) (i j : Fin 4) :
    KWOperatorConjugation.linearC A P (t • a) (t • b) 0 i j =
      t • KWOperatorConjugation.linearC A P a b 0 i j := by
  simp only [KWOperatorConjugation.linearC, cov_zj, Pi.smul_apply, bracket_smul_left,
    bracket_smul_right, smul_sub]

theorem linearB_fib_smul (t : ℝ) (A P a b : Fields) :
    KWOperatorConjugation.linearB A P (t • a) (t • b) 0 =
      fun i j => t • KWOperatorConjugation.linearB A P a b 0 i j := by
  funext i j
  simp only [KWOperatorConjugation.linearB, cov_zj, Pi.smul_apply, bracket_smul_left,
    bracket_smul_right, smul_sub, smul_add]

theorem linearQ_fib_smul (t : ℝ) (A P a b : Fields) (i j : Fin 4) :
    KWOperatorConjugation.linearQ A P (t • a) (t • b) 0 0 i j =
      t • KWOperatorConjugation.linearQ A P a b 0 0 i j := by
  simp only [KWOperatorConjugation.linearQ, linearC_fib_smul, linearB_fib_smul, hodge_smul,
    smul_add]

theorem linearG_fib_smul (t : ℝ) (A P a b : Fields) :
    KWOperatorConjugation.linearG A P (t • a) (t • b) 0 =
      t • KWOperatorConjugation.linearG A P a b 0 := by
  simp only [KWOperatorConjugation.linearG, cov_zj, Pi.smul_apply, bracket_smul_left,
    bracket_smul_right, smul_add, smul_neg]

theorem gaugeS_fib_smul (t : ℝ) (A P a b : Fields) :
    KWOperatorConjugation.gaugeS A P (t • a) (t • b) 0 =
      t • KWOperatorConjugation.gaugeS A P a b 0 := by
  simp only [KWOperatorConjugation.gaugeS, cov_zj, Pi.smul_apply, bracket_smul_left,
    bracket_smul_right, smul_add]

/-- All eight zero-jet rows are homogeneous in the background pair. -/
theorem rows_bg_smul (t : ℝ) (A P a b : Fields) :
    KWPrincipalSymbol.orderedRows (t • A) (t • P) a b 0 0 =
      t • KWPrincipalSymbol.orderedRows A P a b 0 0 := by
  funext r
  fin_cases r
  exacts [linearQ_bg_smul t A P a b 0 1, linearQ_bg_smul t A P a b 0 2,
    linearQ_bg_smul t A P a b 0 3, linearQ_bg_smul t A P a b 1 2,
    linearQ_bg_smul t A P a b 1 3, linearQ_bg_smul t A P a b 2 3,
    linearG_bg_smul t A P a b, gaugeS_bg_smul t A P a b]

/-- All eight zero-jet rows are additive (difference form) in the background pair. -/
theorem rows_bg_sub (A P A' P' a b : Fields) :
    KWPrincipalSymbol.orderedRows (A - A') (P - P') a b 0 0 =
      KWPrincipalSymbol.orderedRows A P a b 0 0 - KWPrincipalSymbol.orderedRows A' P' a b 0 0 := by
  funext r
  fin_cases r
  exacts [linearQ_bg_sub A P A' P' a b 0 1, linearQ_bg_sub A P A' P' a b 0 2,
    linearQ_bg_sub A P A' P' a b 0 3, linearQ_bg_sub A P A' P' a b 1 2,
    linearQ_bg_sub A P A' P' a b 1 3, linearQ_bg_sub A P A' P' a b 2 3,
    linearG_bg_sub A P A' P' a b, gaugeS_bg_sub A P A' P' a b]

/-- All eight zero-jet rows are homogeneous in the fibre slots. -/
theorem rows_fib_smul (t : ℝ) (A P a b : Fields) :
    KWPrincipalSymbol.orderedRows A P (t • a) (t • b) 0 0 =
      t • KWPrincipalSymbol.orderedRows A P a b 0 0 := by
  funext r
  fin_cases r
  exacts [linearQ_fib_smul t A P a b 0 1, linearQ_fib_smul t A P a b 0 2,
    linearQ_fib_smul t A P a b 0 3, linearQ_fib_smul t A P a b 1 2,
    linearQ_fib_smul t A P a b 1 3, linearQ_fib_smul t A P a b 2 3,
    linearG_fib_smul t A P a b, gaugeS_fib_smul t A P a b]

theorem normalize_smul (t : ℝ) (x : Fin 8 → Vec) :
    KWA3StaticTimeSplit.normalize (t • x) = t • KWA3StaticTimeSplit.normalize x := by
  funext r k
  fin_cases r <;> simp [KWA3StaticTimeSplit.normalize]

theorem normalize_sub (x x' : Fin 8 → Vec) :
    KWA3StaticTimeSplit.normalize (x - x') =
      KWA3StaticTimeSplit.normalize x - KWA3StaticTimeSplit.normalize x' := by
  funext r k
  fin_cases r <;> simp [KWA3StaticTimeSplit.normalize] <;> ring

theorem complexify_smul (t : ℝ) (a b : Fin 8 → Vec) :
    KWPairPrincipal314.complexify (t • a) (t • b) =
      t • KWPairPrincipal314.complexify a b := by
  refine PiLp.ext fun rk => ?_
  simp only [KWPairPrincipal314.complexify, PiLp.smul_apply, Pi.smul_apply, smul_eq_mul,
    Complex.real_smul]
  push_cast
  ring

theorem complexify_sub (a b a' b' : Fin 8 → Vec) :
    KWPairPrincipal314.complexify (a - a') (b - b') =
      KWPairPrincipal314.complexify a b - KWPairPrincipal314.complexify a' b' := by
  refine PiLp.ext fun rk => ?_
  simp only [KWPairPrincipal314.complexify, PiLp.sub_apply, Pi.sub_apply]
  push_cast
  ring

theorem reSlots_smul (t : ℝ) (z : CValue) :
    KWPairPrincipal314.reSlots (t • z) = t • KWPairPrincipal314.reSlots z := by
  funext r k
  simp [KWPairPrincipal314.reSlots]

theorem imSlots_smul (t : ℝ) (z : CValue) :
    KWPairPrincipal314.imSlots (t • z) = t • KWPairPrincipal314.imSlots z := by
  funext r k
  simp [KWPairPrincipal314.imSlots]

theorem valA_smul (t : ℝ) (x : Fin 8 → Vec) :
    KWPairConsumer330.valA (t • x) = t • KWPairConsumer330.valA x := rfl

theorem valB_smul (t : ℝ) (x : Fin 8 → Vec) :
    KWPairConsumer330.valB (t • x) = t • KWPairConsumer330.valB x := rfl

/-- First discriminator: the complete normalized background-scaling identity, all
eight rows (gauge rows `g`, `S` included) and both complex branches. -/
theorem cm_bg_smul (t : ℝ) (A P : Fields) (w : CValue) :
    t • Input2OrdinaryPhaseAlgebra139.Cm A P w =
      Input2OrdinaryPhaseAlgebra139.Cm (t • A) (t • P) w := by
  unfold Input2OrdinaryPhaseAlgebra139.Cm
  rw [rows_bg_smul, rows_bg_smul, normalize_smul, normalize_smul, complexify_smul]

theorem cm_bg_sub (A P A' P' : Fields) (w : CValue) :
    Input2OrdinaryPhaseAlgebra139.Cm A P w - Input2OrdinaryPhaseAlgebra139.Cm A' P' w =
      Input2OrdinaryPhaseAlgebra139.Cm (A - A') (P - P') w := by
  unfold Input2OrdinaryPhaseAlgebra139.Cm
  rw [rows_bg_sub, rows_bg_sub, normalize_sub, normalize_sub, complexify_sub]

theorem cm_fib_smul (t : ℝ) (A P : Fields) (w : CValue) :
    Input2OrdinaryPhaseAlgebra139.Cm A P (t • w) = t • Input2OrdinaryPhaseAlgebra139.Cm A P w := by
  unfold Input2OrdinaryPhaseAlgebra139.Cm
  simp only [reSlots_smul, imSlots_smul, valA_smul, valB_smul, rows_fib_smul, normalize_smul,
    complexify_smul]

theorem cm_zero_bg (w : CValue) : Input2OrdinaryPhaseAlgebra139.Cm 0 0 w = 0 := by
  have h := cm_bg_smul 0 0 0 w
  simp only [zero_smul] at h
  exact h.symm

theorem cm_zero_fib (A P : Fields) : Input2OrdinaryPhaseAlgebra139.Cm A P 0 = 0 := by
  have h := cm_fib_smul 0 A P 0
  simp only [zero_smul] at h
  exact h

/-- The literal Consumer330 potential is `Cm` of the time-zero slice background. -/
theorem potential_eq_Cm (d : KWTargetApproximation.Data) (x : KWA3StaticSlices.SpatialPoint)
    (w : CValue) :
    KWPairConsumer330.potential d x w =
      Input2OrdinaryPhaseAlgebra139.Cm ((KWA3StaticSlices.staticSliceBackground d).1 x)
        ((KWA3StaticSlices.staticSliceBackground d).2 x) w := rfl

/-- Static time independence: the time-zero slice at `(q 1, q 2, y)` is the
background at `extendPoint q y` (connection half). -/
theorem slice_fst (d : KWTargetApproximation.Data) (q : BoundaryPoint) (y : ℝ) :
    (KWA3StaticSlices.staticSliceBackground d).1 ![q 1, q 2, y] =
      (staticBackground d).1 (extendPoint q y) :=
  congrArg Prod.fst
    (KWA3StaticSlices.staticBackground_time_independent d 0 (q 0) ![q 1, q 2, y])

/-- Static time independence, Higgs half. -/
theorem slice_snd (d : KWTargetApproximation.Data) (q : BoundaryPoint) (y : ℝ) :
    (KWA3StaticSlices.staticSliceBackground d).2 ![q 1, q 2, y] =
      (staticBackground d).2 (extendPoint q y) :=
  congrArg Prod.snd
    (KWA3StaticSlices.staticBackground_time_independent d 0 (q 0) ![q 1, q 2, y])

/-- Height-scaled potential = `Cm` of the height-scaled spacetime background. -/
theorem scaled_potential_eq (d : KWTargetApproximation.Data) (q : BoundaryPoint) (y : ℝ)
    (w : CValue) :
    y • KWPairConsumer330.potential d ![q 1, q 2, y] w =
      Input2OrdinaryPhaseAlgebra139.Cm (y • (staticBackground d).1 (extendPoint q y))
        (y • (staticBackground d).2 (extendPoint q y)) w := by
  rw [potential_eq_Cm, cm_bg_smul, slice_fst, slice_snd]

/-- `c(q)^2 + s(q)^2 = 1` at every ordinary boundary point. -/
theorem unit_circle (d : KWTargetApproximation.Data) (q : BoundaryPoint)
    (hq : q ∈ ordinaryBoundary d) :
    (KWTargetApproximation.Pr d (extendPoint q 0) / boundaryModulus d q) ^ 2 +
      (KWTargetApproximation.Pi d (extendPoint q 0) / boundaryModulus d q) ^ 2 = 1 := by
  have hB : 0 < boundaryModulus d q := hq
  have hsq : boundaryModulus d q ^ 2 =
      KWTargetApproximation.Pr d (extendPoint q 0) ^ 2 +
        KWTargetApproximation.Pi d (extendPoint q 0) ^ 2 := by
    show Real.sqrt _ ^ 2 = _
    exact Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [div_pow, div_pow, ← add_div, ← hsq, div_self (pow_ne_zero 2 hB.ne')]

/-- One background scale for every fibre vector: continuity at the zero background
(accepted 496) on the compact unit ball, then real homogeneity; `w = 0` separately. -/
theorem fibre_uniform_small (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ AP : Fields × Fields, ‖AP‖ < δ → ∀ w : CValue,
      ‖Input2OrdinaryPhaseAlgebra139.Cm AP.1 AP.2 w‖ ≤ ε * ‖w‖ := by
  have hcont : Continuous (fun p : (Fields × Fields) × CValue =>
      Input2OrdinaryPhaseAlgebra139.Cm p.1.1 p.1.2 p.2) :=
    Input2ZeroJetPotentialContinuity070.continuous_zero_jet_formula
  have hev : ∀ᶠ AP in nhds (0 : Fields × Fields), ∀ w ∈ Metric.closedBall (0 : CValue) 1,
      ‖Input2OrdinaryPhaseAlgebra139.Cm AP.1 AP.2 w‖ < ε := by
    refine (isCompact_closedBall (0 : CValue) 1).eventually_forall_of_forall_eventually
      fun w _ => ?_
    filter_upwards [(hcont.tendsto ((0 : Fields × Fields), w)).eventually
      (Metric.ball_mem_nhds _ hε)] with p hp
    have hp' : dist (Input2OrdinaryPhaseAlgebra139.Cm p.1.1 p.1.2 p.2)
        (Input2OrdinaryPhaseAlgebra139.Cm (0 : Fields) (0 : Fields) w) < ε := hp
    rw [cm_zero_bg, dist_zero_right] at hp'
    exact hp'
  obtain ⟨δ, hδ, hδP⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨δ, hδ, fun AP hAP w => ?_⟩
  have hd : dist AP 0 < δ := by rwa [dist_zero_right]
  have hball := hδP hd
  by_cases hw : w = 0
  · rw [hw, cm_zero_fib]
    simp
  · have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have key : Input2OrdinaryPhaseAlgebra139.Cm AP.1 AP.2 w =
        ‖w‖ • Input2OrdinaryPhaseAlgebra139.Cm AP.1 AP.2 (‖w‖⁻¹ • w) := by
      rw [cm_fib_smul, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
    have hu1 : ‖w‖⁻¹ • w ∈ Metric.closedBall (0 : CValue) 1 := by
      rw [mem_closedBall_zero_iff]
      exact le_of_eq (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])
    have hlt := hball _ hu1
    rw [key, norm_smul, norm_norm, mul_comm]
    exact mul_le_mul_of_nonneg_right hlt.le (norm_nonneg _)

/-- The estimate with the accepted `Cm`/`Rc` declarations in place of the lets. -/
theorem main_estimate
    (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarData d)
    (K : Set BoundaryPoint) (hK : IsCompact K)
    (hOrd : K ⊆ ordinaryBoundary d) :
    ∀ eps : ℝ, 0 < eps → ∃ eta : ℝ, 0 < eta ∧
      ∀ q : BoundaryPoint, q ∈ K → ∀ y : ℝ, 0 < y → y < eta →
        ∀ z : CValue,
          ‖y • KWPairConsumer330.potential d ![q 1, q 2, y]
              (Input2OrdinaryPhaseAlgebra139.Rc
                (KWTargetApproximation.Pr d (extendPoint q 0) / boundaryModulus d q)
                (KWTargetApproximation.Pi d (extendPoint q 0) / boundaryModulus d q) z) -
            Input2OrdinaryPhaseAlgebra139.Rc
              (KWTargetApproximation.Pr d (extendPoint q 0) / boundaryModulus d q)
              (KWTargetApproximation.Pi d (extendPoint q 0) / boundaryModulus d q)
              (Input2OrdinaryPhaseAlgebra139.Cm 0 (staticPhi 1 1 0 ![0, 0, 1]) z)‖ ≤
            eps * ‖z‖ := by
  intro eps heps
  obtain ⟨δ, hδ, hsmall⟩ := fibre_uniform_small eps heps
  have hU := (Metric.tendstoUniformlyOn_iff.mp
    (Input2OrdinaryBackgroundLimit139.ordinary_scaled_background d hs K hK hOrd)) δ hδ
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hU
  refine ⟨u, hu, fun q hq y hy hyu z => ?_⟩
  have hclose := hsub ⟨hy, hyu⟩ q hq
  have hcs := unit_circle d q (hOrd hq)
  rw [scaled_potential_eq, ← Input2OrdinaryPhaseAlgebra139.C_rot _ _ hcs, cm_bg_sub]
  refine (hsmall (_, _) ?_ _).trans_eq ?_
  · rw [← Prod.mk_sub_mk, ← dist_eq_norm, dist_comm]
    exact hclose
  · rw [Input2OrdinaryPhaseAlgebra139.norm_R _ _ hcs]

theorem ordinary_gauged_potential_limit
    (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarData d)
    (K : Set BoundaryPoint) (hK : IsCompact K)
    (hOrd : K ⊆ ordinaryBoundary d) :
  let C : Fields → Fields → CValue → CValue := fun A P z =>
    KWPairPrincipal314.complexify
      (KWA3StaticTimeSplit.normalize (KWPrincipalSymbol.orderedRows A P
        (KWPairConsumer330.valA (KWPairPrincipal314.reSlots z))
        (KWPairConsumer330.valB (KWPairPrincipal314.reSlots z)) (0 : Jets) (0 : Jets)))
      (KWA3StaticTimeSplit.normalize (KWPrincipalSymbol.orderedRows A P
        (KWPairConsumer330.valA (KWPairPrincipal314.imSlots z))
        (KWPairConsumer330.valB (KWPairPrincipal314.imSlots z)) (0 : Jets) (0 : Jets)))
  let R : ℝ → ℝ → CValue → CValue := fun c s z rk =>
    if rk.2 = 0 then z rk
    else if rk.2 = 1 then
      (c : ℂ) * z (rk.1, 1) - (s : ℂ) * z (rk.1, 2)
    else (s : ℂ) * z (rk.1, 1) + (c : ℂ) * z (rk.1, 2)
  let c : BoundaryPoint → ℝ := fun q =>
    KWTargetApproximation.Pr d (extendPoint q 0) / boundaryModulus d q
  let s : BoundaryPoint → ℝ := fun q =>
    KWTargetApproximation.Pi d (extendPoint q 0) / boundaryModulus d q
  ∀ eps : ℝ, 0 < eps → ∃ eta : ℝ, 0 < eta ∧
    ∀ q : BoundaryPoint, q ∈ K → ∀ y : ℝ, 0 < y → y < eta →
      ∀ z : CValue,
        ‖y • KWPairConsumer330.potential d ![q 1, q 2, y] (R (c q) (s q) z) -
          R (c q) (s q) (C 0 (staticPhi 1 1 0 ![0, 0, 1]) z)‖ ≤ eps * ‖z‖ := by
  intro C R c s
  exact main_estimate d hs K hK hOrd
end Input2OrdinaryGaugedPotentialLimit139
