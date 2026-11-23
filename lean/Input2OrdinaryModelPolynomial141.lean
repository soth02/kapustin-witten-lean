import Input2OrdinaryPhaseAlgebra139
set_option autoImplicit false
open KWSzaHtail258 KWStaticKWAlgebra
open scoped InnerProductSpace
namespace Input2OrdinaryModelPolynomial141


/-! Literal normal residue polynomial on the original complex fibre.
`Mr`/`Gr` are the real row maps inside the accepted `Cm`/`principal` bodies (equalities by `rfl`);
`pn_rows` (761) rewrites the normal background and `principal_skew` (328) gives the skew clauses. -/

open KWPairPrincipal314 in
/-- Real row map of `Cm 0 (staticPhi 1 1 0 ![0,0,1])` (literal body, valA/valB, zero jets). -/
noncomputable def Mr (x : Fin 8 → Vec) : Fin 8 → Vec :=
  KWA3StaticTimeSplit.normalize (KWPrincipalSymbol.orderedRows 0 (staticPhi 1 1 0 ![0, 0, 1])
    (KWPairConsumer330.valA x) (KWPairConsumer330.valB x) (0 : Jets) (0 : Jets))

/-- Real row map of `principal j` (literal body, raw axis `j.succ`). -/
noncomputable def Gr (j : Fin 3) (x : Fin 8 → Vec) : Fin 8 → Vec :=
  KWA3StaticTimeSplit.normalize (KWPrincipalSymbol.orderedRows 0 0 0 0
    (KWPrincipalSymbol.connectionJets j.succ x) (KWPrincipalSymbol.higgsJets j.succ x))

/-- Real form of `alpha = G 2 ∘ M`. -/
noncomputable def al (x : Fin 8 → Vec) : Fin 8 → Vec := Gr 2 (Mr x)

/-- Real form of `Ctan j = -(G 2 ∘ G j)`. -/
noncomputable def cr (j : Fin 3) (x : Fin 8 → Vec) : Fin 8 → Vec := -(Gr 2 (Gr j x))

/-- The skeleton's `alpha`, as a declaration. -/
noncomputable def alphaC (z : CValue) : CValue :=
  KWPairPrincipal314.principal 2 (Input2OrdinaryPhaseAlgebra139.Cm 0 (staticPhi 1 1 0 ![0, 0, 1]) z)

theorem Cm_eq (z : CValue) :
    Input2OrdinaryPhaseAlgebra139.Cm 0 (staticPhi 1 1 0 ![0, 0, 1]) z =
      KWPairPrincipal314.complexify (Mr (KWPairPrincipal314.reSlots z))
        (Mr (KWPairPrincipal314.imSlots z)) := rfl

theorem G_eq (j : Fin 3) (z : CValue) :
    KWPairPrincipal314.principal j z =
      KWPairPrincipal314.complexify (Gr j (KWPairPrincipal314.reSlots z))
        (Gr j (KWPairPrincipal314.imSlots z)) := rfl

/-- The accepted `pn_rows` (761) at the exact normal background `c = 1, s = 0`. -/
theorem Mr_rows (x : Fin 8 → Vec) :
    Mr x = KWA3StaticTimeSplit.normalize (KWPrincipalSymbol.orderedRows 0
      (![![1, 0, 0], ![0, 1, 0], ![0, -0, 1], 0] : Fields)
      (KWPairConsumer330.valA x) (KWPairConsumer330.valB x) (0 : Jets) (0 : Jets)) := by
  unfold Mr
  rw [Input2OrdinaryPhaseAlgebra139.pn_rows] <;> rfl

theorem bracket_zero_right (v : Vec) : bracket v 0 = 0 := by
  funext k
  fin_cases k <;> simp [bracket]

theorem ext8 {x y : Fin 8 → Vec} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2)
    (h3 : x 3 = y 3) (h4 : x 4 = y 4) (h5 : x 5 = y 5) (h6 : x 6 = y 6) (h7 : x 7 = y 7) :
    x = y := by
  funext r
  fin_cases r <;> assumption

theorem forall24 {P : Fin 8 → Fin 3 → Prop}
    (h00 : P 0 0) (h01 : P 0 1) (h02 : P 0 2) (h10 : P 1 0) (h11 : P 1 1) (h12 : P 1 2) (h20 : P 2 0) (h21 : P 2 1) (h22 : P 2 2) (h30 : P 3 0) (h31 : P 3 1) (h32 : P 3 2) (h40 : P 4 0) (h41 : P 4 1) (h42 : P 4 2) (h50 : P 5 0) (h51 : P 5 1) (h52 : P 5 2) (h60 : P 6 0) (h61 : P 6 1) (h62 : P 6 2) (h70 : P 7 0) (h71 : P 7 1) (h72 : P 7 2) :
    ∀ r k, P r k := by
  intro r k
  fin_cases r <;> fin_cases k <;> assumption

/-! Signed row permutations `Gr j`, read off the literal rows. -/

theorem Gr0_0 (x : Fin 8 → Vec) : Gr 0 x 0 = x 1 := by
  funext k
  simp [Gr, KWA3StaticTimeSplit.normalize, KWPrincipalSymbol.orderedRows, KWPrincipalSymbol.connectionJets,
    KWPrincipalSymbol.higgsJets, KWOperatorConjugation.linearQ, KWOperatorConjugation.linearC,
    KWOperatorConjugation.linearB, KWOperatorConjugation.linearG, KWOperatorConjugation.gaugeS,
    KWOperatorConjugation.cov, hodge, Input2OrdinaryPhaseAlgebra139.bracket_zero_left,
    bracket_zero_right] <;> ring

theorem Gr0_1 (x : Fin 8 → Vec) : Gr 0 x 1 = -x 0 := by
  funext k
  simp [Gr, KWA3StaticTimeSplit.normalize, KWPrincipalSymbol.orderedRows, KWPrincipalSymbol.connectionJets,
    KWPrincipalSymbol.higgsJets, KWOperatorConjugation.linearQ, KWOperatorConjugation.linearC,
    KWOperatorConjugation.linearB, KWOperatorConjugation.linearG, KWOperatorConjugation.gaugeS,
    KWOperatorConjugation.cov, hodge, Input2OrdinaryPhaseAlgebra139.bracket_zero_left,
    bracket_zero_right] <;> ring

theorem Gr0_2 (x : Fin 8 → Vec) : Gr 0 x 2 = -x 7 := by
  funext k
  simp [Gr, KWA3StaticTimeSplit.normalize, KWPrincipalSymbol.orderedRows, KWPrincipalSymbol.connectionJets,
    KWPrincipalSymbol.higgsJets, KWOperatorConjugation.linearQ, KWOperatorConjugation.linearC,
    KWOperatorConjugation.linearB, KWOperatorConjugation.linearG, KWOperatorConjugation.gaugeS,
    KWOperatorConjugation.cov, hodge, Input2OrdinaryPhaseAlgebra139.bracket_zero_left,
    bracket_zero_right] <;> ring

theorem Gr0_3 (x : Fin 8 → Vec) : Gr 0 x 3 = x 6 := by
  funext k
  simp [Gr, KWA3StaticTimeSplit.normalize, KWPrincipalSymbol.orderedRows, KWPrincipalSymbol.connectionJets,
    KWPrincipalSymbol.higgsJets, KWOperatorConjugation.linearQ, KWOperatorConjugation.linearC,
    KWOperatorConjugation.linearB, KWOperatorConjugation.linearG, KWOperatorConjugation.gaugeS,
    KWOperatorConjugation.cov, hodge, Input2OrdinaryPhaseAlgebra139.bracket_zero_left,
    bracket_zero_right] <;> ring

theorem Gr0_4 (x : Fin 8 → Vec) : Gr 0 x 4 = x 5 := by
  funext k
  simp [Gr, KWA3StaticTimeSplit.normalize, KWPrincipalSymbol.orderedRows, KWPrincipalSymbol.connectionJets,
    KWPrincipalSymbol.higgsJets, KWOperatorConjugation.linearQ, KWOperatorConjugation.linearC,
    KWOperatorConjugation.linearB, KWOperatorConjugation.linearG, KWOperatorConjugation.gaugeS,
    KWOperatorConjugation.cov, hodge, Input2OrdinaryPhaseAlgebra139.bracket_zero_left,
    bracket_zero_right] <;> ring

theorem Gr0_5 (x : Fin 8 → Vec) : Gr 0 x 5 = -x 4 := by
  funext k
  simp [Gr, KWA3StaticTimeSplit.normalize, KWPrincipalSymbol.orderedRows, KWPrincipalSymbol.connectionJets,
    KWPrincipalSymbol.higgsJets, KWOperatorConjugation.linearQ, KWOperatorConjugation.linearC,
    KWOperatorConjugation.linearB, KWOperatorConjugation.linearG, KWOperatorConjugation.gaugeS,
    KWOperatorConjugation.cov, hodge, Input2OrdinaryPhaseAlgebra139.bracket_zero_left,
    bracket_zero_right] <;> ring

theorem Gr0_6 (x : Fin 8 → Vec) : Gr 0 x 6 = -x 3 := by
  funext k
  simp [Gr, KWA3StaticTimeSplit.normalize, KWPrincipalSymbol.orderedRows, KWPrincipalSymbol.connectionJets,
    KWPrincipalSymbol.higgsJets, KWOperatorConjugation.linearQ, KWOperatorConjugation.linearC,
    KWOperatorConjugation.linearB, KWOperatorConjugation.linearG, KWOperatorConjugation.gaugeS,
    KWOperatorConjugation.cov, hodge, Input2OrdinaryPhaseAlgebra139.bracket_zero_left,
    bracket_zero_right] <;> ring

theorem Gr0_7 (x : Fin 8 → Vec) : Gr 0 x 7 = x 2 := by
  funext k
  simp [Gr, KWA3StaticTimeSplit.normalize, KWPrincipalSymbol.orderedRows, KWPrincipalSymbol.connectionJets,
    KWPrincipalSymbol.higgsJets, KWOperatorConjugation.linearQ, KWOperatorConjugation.linearC,
    KWOperatorConjugation.linearB, KWOperatorConjugation.linearG, KWOperatorConjugation.gaugeS,
    KWOperatorConjugation.cov, hodge, Input2OrdinaryPhaseAlgebra139.bracket_zero_left,
    bracket_zero_right] <;> ring

theorem Gr1_0 (x : Fin 8 → Vec) : Gr 1 x 0 = x 2 := by
  funext k
  simp [Gr, KWA3StaticTimeSplit.normalize, KWPrincipalSymbol.orderedRows, KWPrincipalSymbol.connectionJets,
    KWPrincipalSymbol.higgsJets, KWOperatorConjugation.linearQ, KWOperatorConjugation.linearC,
    KWOperatorConjugation.linearB, KWOperatorConjugation.linearG, KWOperatorConjugation.gaugeS,
    KWOperatorConjugation.cov, hodge, Input2OrdinaryPhaseAlgebra139.bracket_zero_left,
    bracket_zero_right] <;> ring

theorem Gr1_1 (x : Fin 8 → Vec) : Gr 1 x 1 = x 7 := by
  funext k
  simp [Gr, KWA3StaticTimeSplit.normalize, KWPrincipalSymbol.orderedRows, KWPrincipalSymbol.connectionJets,
    KWPrincipalSymbol.higgsJets, KWOperatorConjugation.linearQ, KWOperatorConjugation.linearC,
    KWOperatorConjugation.linearB, KWOperatorConjugation.linearG, KWOperatorConjugation.gaugeS,
    KWOperatorConjugation.cov, hodge, Input2OrdinaryPhaseAlgebra139.bracket_zero_left,
    bracket_zero_right] <;> ring

theorem Gr1_2 (x : Fin 8 → Vec) : Gr 1 x 2 = -x 0 := by
  funext k
  simp [Gr, KWA3StaticTimeSplit.normalize, KWPrincipalSymbol.orderedRows, KWPrincipalSymbol.connectionJets,
    KWPrincipalSymbol.higgsJets, KWOperatorConjugation.linearQ, KWOperatorConjugation.linearC,
    KWOperatorConjugation.linearB, KWOperatorConjugation.linearG, KWOperatorConjugation.gaugeS,
    KWOperatorConjugation.cov, hodge, Input2OrdinaryPhaseAlgebra139.bracket_zero_left,
    bracket_zero_right] <;> ring

theorem Gr1_3 (x : Fin 8 → Vec) : Gr 1 x 3 = -x 5 := by
  funext k
  simp [Gr, KWA3StaticTimeSplit.normalize, KWPrincipalSymbol.orderedRows, KWPrincipalSymbol.connectionJets,
    KWPrincipalSymbol.higgsJets, KWOperatorConjugation.linearQ, KWOperatorConjugation.linearC,
    KWOperatorConjugation.linearB, KWOperatorConjugation.linearG, KWOperatorConjugation.gaugeS,
    KWOperatorConjugation.cov, hodge, Input2OrdinaryPhaseAlgebra139.bracket_zero_left,
    bracket_zero_right] <;> ring

theorem Gr1_4 (x : Fin 8 → Vec) : Gr 1 x 4 = x 6 := by
  funext k
  simp [Gr, KWA3StaticTimeSplit.normalize, KWPrincipalSymbol.orderedRows, KWPrincipalSymbol.connectionJets,
    KWPrincipalSymbol.higgsJets, KWOperatorConjugation.linearQ, KWOperatorConjugation.linearC,
    KWOperatorConjugation.linearB, KWOperatorConjugation.linearG, KWOperatorConjugation.gaugeS,
    KWOperatorConjugation.cov, hodge, Input2OrdinaryPhaseAlgebra139.bracket_zero_left,
    bracket_zero_right] <;> ring

theorem Gr1_5 (x : Fin 8 → Vec) : Gr 1 x 5 = x 3 := by
  funext k
  simp [Gr, KWA3StaticTimeSplit.normalize, KWPrincipalSymbol.orderedRows, KWPrincipalSymbol.connectionJets,
    KWPrincipalSymbol.higgsJets, KWOperatorConjugation.linearQ, KWOperatorConjugation.linearC,
    KWOperatorConjugation.linearB, KWOperatorConjugation.linearG, KWOperatorConjugation.gaugeS,
    KWOperatorConjugation.cov, hodge, Input2OrdinaryPhaseAlgebra139.bracket_zero_left,
    bracket_zero_right] <;> ring

theorem Gr1_6 (x : Fin 8 → Vec) : Gr 1 x 6 = -x 4 := by
  funext k
  simp [Gr, KWA3StaticTimeSplit.normalize, KWPrincipalSymbol.orderedRows, KWPrincipalSymbol.connectionJets,
    KWPrincipalSymbol.higgsJets, KWOperatorConjugation.linearQ, KWOperatorConjugation.linearC,
    KWOperatorConjugation.linearB, KWOperatorConjugation.linearG, KWOperatorConjugation.gaugeS,
    KWOperatorConjugation.cov, hodge, Input2OrdinaryPhaseAlgebra139.bracket_zero_left,
    bracket_zero_right] <;> ring

theorem Gr1_7 (x : Fin 8 → Vec) : Gr 1 x 7 = -x 1 := by
  funext k
  simp [Gr, KWA3StaticTimeSplit.normalize, KWPrincipalSymbol.orderedRows, KWPrincipalSymbol.connectionJets,
    KWPrincipalSymbol.higgsJets, KWOperatorConjugation.linearQ, KWOperatorConjugation.linearC,
    KWOperatorConjugation.linearB, KWOperatorConjugation.linearG, KWOperatorConjugation.gaugeS,
    KWOperatorConjugation.cov, hodge, Input2OrdinaryPhaseAlgebra139.bracket_zero_left,
    bracket_zero_right] <;> ring

theorem Gr2_0 (x : Fin 8 → Vec) : Gr 2 x 0 = x 3 := by
  funext k
  simp [Gr, KWA3StaticTimeSplit.normalize, KWPrincipalSymbol.orderedRows, KWPrincipalSymbol.connectionJets,
    KWPrincipalSymbol.higgsJets, KWOperatorConjugation.linearQ, KWOperatorConjugation.linearC,
    KWOperatorConjugation.linearB, KWOperatorConjugation.linearG, KWOperatorConjugation.gaugeS,
    KWOperatorConjugation.cov, hodge, Input2OrdinaryPhaseAlgebra139.bracket_zero_left,
    bracket_zero_right] <;> ring

theorem Gr2_1 (x : Fin 8 → Vec) : Gr 2 x 1 = -x 6 := by
  funext k
  simp [Gr, KWA3StaticTimeSplit.normalize, KWPrincipalSymbol.orderedRows, KWPrincipalSymbol.connectionJets,
    KWPrincipalSymbol.higgsJets, KWOperatorConjugation.linearQ, KWOperatorConjugation.linearC,
    KWOperatorConjugation.linearB, KWOperatorConjugation.linearG, KWOperatorConjugation.gaugeS,
    KWOperatorConjugation.cov, hodge, Input2OrdinaryPhaseAlgebra139.bracket_zero_left,
    bracket_zero_right] <;> ring

theorem Gr2_2 (x : Fin 8 → Vec) : Gr 2 x 2 = x 5 := by
  funext k
  simp [Gr, KWA3StaticTimeSplit.normalize, KWPrincipalSymbol.orderedRows, KWPrincipalSymbol.connectionJets,
    KWPrincipalSymbol.higgsJets, KWOperatorConjugation.linearQ, KWOperatorConjugation.linearC,
    KWOperatorConjugation.linearB, KWOperatorConjugation.linearG, KWOperatorConjugation.gaugeS,
    KWOperatorConjugation.cov, hodge, Input2OrdinaryPhaseAlgebra139.bracket_zero_left,
    bracket_zero_right] <;> ring

theorem Gr2_3 (x : Fin 8 → Vec) : Gr 2 x 3 = -x 0 := by
  funext k
  simp [Gr, KWA3StaticTimeSplit.normalize, KWPrincipalSymbol.orderedRows, KWPrincipalSymbol.connectionJets,
    KWPrincipalSymbol.higgsJets, KWOperatorConjugation.linearQ, KWOperatorConjugation.linearC,
    KWOperatorConjugation.linearB, KWOperatorConjugation.linearG, KWOperatorConjugation.gaugeS,
    KWOperatorConjugation.cov, hodge, Input2OrdinaryPhaseAlgebra139.bracket_zero_left,
    bracket_zero_right] <;> ring

theorem Gr2_4 (x : Fin 8 → Vec) : Gr 2 x 4 = x 7 := by
  funext k
  simp [Gr, KWA3StaticTimeSplit.normalize, KWPrincipalSymbol.orderedRows, KWPrincipalSymbol.connectionJets,
    KWPrincipalSymbol.higgsJets, KWOperatorConjugation.linearQ, KWOperatorConjugation.linearC,
    KWOperatorConjugation.linearB, KWOperatorConjugation.linearG, KWOperatorConjugation.gaugeS,
    KWOperatorConjugation.cov, hodge, Input2OrdinaryPhaseAlgebra139.bracket_zero_left,
    bracket_zero_right] <;> ring

theorem Gr2_5 (x : Fin 8 → Vec) : Gr 2 x 5 = -x 2 := by
  funext k
  simp [Gr, KWA3StaticTimeSplit.normalize, KWPrincipalSymbol.orderedRows, KWPrincipalSymbol.connectionJets,
    KWPrincipalSymbol.higgsJets, KWOperatorConjugation.linearQ, KWOperatorConjugation.linearC,
    KWOperatorConjugation.linearB, KWOperatorConjugation.linearG, KWOperatorConjugation.gaugeS,
    KWOperatorConjugation.cov, hodge, Input2OrdinaryPhaseAlgebra139.bracket_zero_left,
    bracket_zero_right] <;> ring

theorem Gr2_6 (x : Fin 8 → Vec) : Gr 2 x 6 = x 1 := by
  funext k
  simp [Gr, KWA3StaticTimeSplit.normalize, KWPrincipalSymbol.orderedRows, KWPrincipalSymbol.connectionJets,
    KWPrincipalSymbol.higgsJets, KWOperatorConjugation.linearQ, KWOperatorConjugation.linearC,
    KWOperatorConjugation.linearB, KWOperatorConjugation.linearG, KWOperatorConjugation.gaugeS,
    KWOperatorConjugation.cov, hodge, Input2OrdinaryPhaseAlgebra139.bracket_zero_left,
    bracket_zero_right] <;> ring

theorem Gr2_7 (x : Fin 8 → Vec) : Gr 2 x 7 = -x 4 := by
  funext k
  simp [Gr, KWA3StaticTimeSplit.normalize, KWPrincipalSymbol.orderedRows, KWPrincipalSymbol.connectionJets,
    KWPrincipalSymbol.higgsJets, KWOperatorConjugation.linearQ, KWOperatorConjugation.linearC,
    KWOperatorConjugation.linearB, KWOperatorConjugation.linearG, KWOperatorConjugation.gaugeS,
    KWOperatorConjugation.cov, hodge, Input2OrdinaryPhaseAlgebra139.bracket_zero_left,
    bracket_zero_right] <;> ring

/-! Coordinates of `al = Gr 2 ∘ Mr`, from the literal rows and `pn_rows`. -/

theorem al_0_0 (x : Fin 8 → Vec) : al x 0 0 = x 1 1 + x 2 2 := by
  simp [al, Gr, Mr_rows, KWA3StaticTimeSplit.normalize, KWPrincipalSymbol.orderedRows, KWPrincipalSymbol.connectionJets,
    KWPrincipalSymbol.higgsJets, KWOperatorConjugation.linearQ, KWOperatorConjugation.linearC,
    KWOperatorConjugation.linearB, KWOperatorConjugation.linearG, KWOperatorConjugation.gaugeS,
    KWOperatorConjugation.cov, hodge, bracket,
    KWPairConsumer330.valA, KWPairConsumer330.valB] <;> ring

theorem al_0_1 (x : Fin 8 → Vec) : al x 0 1 = -x 1 0 + x 7 2 := by
  simp [al, Gr, Mr_rows, KWA3StaticTimeSplit.normalize, KWPrincipalSymbol.orderedRows, KWPrincipalSymbol.connectionJets,
    KWPrincipalSymbol.higgsJets, KWOperatorConjugation.linearQ, KWOperatorConjugation.linearC,
    KWOperatorConjugation.linearB, KWOperatorConjugation.linearG, KWOperatorConjugation.gaugeS,
    KWOperatorConjugation.cov, hodge, bracket,
    KWPairConsumer330.valA, KWPairConsumer330.valB] <;> ring

theorem al_0_2 (x : Fin 8 → Vec) : al x 0 2 = -x 2 0 - x 7 1 := by
  simp [al, Gr, Mr_rows, KWA3StaticTimeSplit.normalize, KWPrincipalSymbol.orderedRows, KWPrincipalSymbol.connectionJets,
    KWPrincipalSymbol.higgsJets, KWOperatorConjugation.linearQ, KWOperatorConjugation.linearC,
    KWOperatorConjugation.linearB, KWOperatorConjugation.linearG, KWOperatorConjugation.gaugeS,
    KWOperatorConjugation.cov, hodge, bracket,
    KWPairConsumer330.valA, KWPairConsumer330.valB] <;> ring

theorem al_1_0 (x : Fin 8 → Vec) : al x 1 0 = -x 0 1 - x 7 2 := by
  simp [al, Gr, Mr_rows, KWA3StaticTimeSplit.normalize, KWPrincipalSymbol.orderedRows, KWPrincipalSymbol.connectionJets,
    KWPrincipalSymbol.higgsJets, KWOperatorConjugation.linearQ, KWOperatorConjugation.linearC,
    KWOperatorConjugation.linearB, KWOperatorConjugation.linearG, KWOperatorConjugation.gaugeS,
    KWOperatorConjugation.cov, hodge, bracket,
    KWPairConsumer330.valA, KWPairConsumer330.valB] <;> ring

theorem al_1_1 (x : Fin 8 → Vec) : al x 1 1 = x 0 0 + x 2 2 := by
  simp [al, Gr, Mr_rows, KWA3StaticTimeSplit.normalize, KWPrincipalSymbol.orderedRows, KWPrincipalSymbol.connectionJets,
    KWPrincipalSymbol.higgsJets, KWOperatorConjugation.linearQ, KWOperatorConjugation.linearC,
    KWOperatorConjugation.linearB, KWOperatorConjugation.linearG, KWOperatorConjugation.gaugeS,
    KWOperatorConjugation.cov, hodge, bracket,
    KWPairConsumer330.valA, KWPairConsumer330.valB] <;> ring

theorem al_1_2 (x : Fin 8 → Vec) : al x 1 2 = -x 2 1 + x 7 0 := by
  simp [al, Gr, Mr_rows, KWA3StaticTimeSplit.normalize, KWPrincipalSymbol.orderedRows, KWPrincipalSymbol.connectionJets,
    KWPrincipalSymbol.higgsJets, KWOperatorConjugation.linearQ, KWOperatorConjugation.linearC,
    KWOperatorConjugation.linearB, KWOperatorConjugation.linearG, KWOperatorConjugation.gaugeS,
    KWOperatorConjugation.cov, hodge, bracket,
    KWPairConsumer330.valA, KWPairConsumer330.valB] <;> ring

theorem al_2_0 (x : Fin 8 → Vec) : al x 2 0 = -x 0 2 + x 7 1 := by
  simp [al, Gr, Mr_rows, KWA3StaticTimeSplit.normalize, KWPrincipalSymbol.orderedRows, KWPrincipalSymbol.connectionJets,
    KWPrincipalSymbol.higgsJets, KWOperatorConjugation.linearQ, KWOperatorConjugation.linearC,
    KWOperatorConjugation.linearB, KWOperatorConjugation.linearG, KWOperatorConjugation.gaugeS,
    KWOperatorConjugation.cov, hodge, bracket,
    KWPairConsumer330.valA, KWPairConsumer330.valB] <;> ring

theorem al_2_1 (x : Fin 8 → Vec) : al x 2 1 = -x 1 2 - x 7 0 := by
  simp [al, Gr, Mr_rows, KWA3StaticTimeSplit.normalize, KWPrincipalSymbol.orderedRows, KWPrincipalSymbol.connectionJets,
    KWPrincipalSymbol.higgsJets, KWOperatorConjugation.linearQ, KWOperatorConjugation.linearC,
    KWOperatorConjugation.linearB, KWOperatorConjugation.linearG, KWOperatorConjugation.gaugeS,
    KWOperatorConjugation.cov, hodge, bracket,
    KWPairConsumer330.valA, KWPairConsumer330.valB] <;> ring

theorem al_2_2 (x : Fin 8 → Vec) : al x 2 2 = x 0 0 + x 1 1 := by
  simp [al, Gr, Mr_rows, KWA3StaticTimeSplit.normalize, KWPrincipalSymbol.orderedRows, KWPrincipalSymbol.connectionJets,
    KWPrincipalSymbol.higgsJets, KWOperatorConjugation.linearQ, KWOperatorConjugation.linearC,
    KWOperatorConjugation.linearB, KWOperatorConjugation.linearG, KWOperatorConjugation.gaugeS,
    KWOperatorConjugation.cov, hodge, bracket,
    KWPairConsumer330.valA, KWPairConsumer330.valB] <;> ring

theorem al_3_0 (x : Fin 8 → Vec) : al x 3 0 = -x 5 2 + x 6 1 := by
  simp [al, Gr, Mr_rows, KWA3StaticTimeSplit.normalize, KWPrincipalSymbol.orderedRows, KWPrincipalSymbol.connectionJets,
    KWPrincipalSymbol.higgsJets, KWOperatorConjugation.linearQ, KWOperatorConjugation.linearC,
    KWOperatorConjugation.linearB, KWOperatorConjugation.linearG, KWOperatorConjugation.gaugeS,
    KWOperatorConjugation.cov, hodge, bracket,
    KWPairConsumer330.valA, KWPairConsumer330.valB] <;> ring

theorem al_3_1 (x : Fin 8 → Vec) : al x 3 1 = x 4 2 - x 6 0 := by
  simp [al, Gr, Mr_rows, KWA3StaticTimeSplit.normalize, KWPrincipalSymbol.orderedRows, KWPrincipalSymbol.connectionJets,
    KWPrincipalSymbol.higgsJets, KWOperatorConjugation.linearQ, KWOperatorConjugation.linearC,
    KWOperatorConjugation.linearB, KWOperatorConjugation.linearG, KWOperatorConjugation.gaugeS,
    KWOperatorConjugation.cov, hodge, bracket,
    KWPairConsumer330.valA, KWPairConsumer330.valB] <;> ring

theorem al_3_2 (x : Fin 8 → Vec) : al x 3 2 = -x 4 1 + x 5 0 := by
  simp [al, Gr, Mr_rows, KWA3StaticTimeSplit.normalize, KWPrincipalSymbol.orderedRows, KWPrincipalSymbol.connectionJets,
    KWPrincipalSymbol.higgsJets, KWOperatorConjugation.linearQ, KWOperatorConjugation.linearC,
    KWOperatorConjugation.linearB, KWOperatorConjugation.linearG, KWOperatorConjugation.gaugeS,
    KWOperatorConjugation.cov, hodge, bracket,
    KWPairConsumer330.valA, KWPairConsumer330.valB] <;> ring

theorem al_4_0 (x : Fin 8 → Vec) : al x 4 0 = -x 5 1 - x 6 2 := by
  simp [al, Gr, Mr_rows, KWA3StaticTimeSplit.normalize, KWPrincipalSymbol.orderedRows, KWPrincipalSymbol.connectionJets,
    KWPrincipalSymbol.higgsJets, KWOperatorConjugation.linearQ, KWOperatorConjugation.linearC,
    KWOperatorConjugation.linearB, KWOperatorConjugation.linearG, KWOperatorConjugation.gaugeS,
    KWOperatorConjugation.cov, hodge, bracket,
    KWPairConsumer330.valA, KWPairConsumer330.valB] <;> ring

theorem al_4_1 (x : Fin 8 → Vec) : al x 4 1 = -x 3 2 + x 5 0 := by
  simp [al, Gr, Mr_rows, KWA3StaticTimeSplit.normalize, KWPrincipalSymbol.orderedRows, KWPrincipalSymbol.connectionJets,
    KWPrincipalSymbol.higgsJets, KWOperatorConjugation.linearQ, KWOperatorConjugation.linearC,
    KWOperatorConjugation.linearB, KWOperatorConjugation.linearG, KWOperatorConjugation.gaugeS,
    KWOperatorConjugation.cov, hodge, bracket,
    KWPairConsumer330.valA, KWPairConsumer330.valB] <;> ring

theorem al_4_2 (x : Fin 8 → Vec) : al x 4 2 = x 3 1 + x 6 0 := by
  simp [al, Gr, Mr_rows, KWA3StaticTimeSplit.normalize, KWPrincipalSymbol.orderedRows, KWPrincipalSymbol.connectionJets,
    KWPrincipalSymbol.higgsJets, KWOperatorConjugation.linearQ, KWOperatorConjugation.linearC,
    KWOperatorConjugation.linearB, KWOperatorConjugation.linearG, KWOperatorConjugation.gaugeS,
    KWOperatorConjugation.cov, hodge, bracket,
    KWPairConsumer330.valA, KWPairConsumer330.valB] <;> ring

theorem al_5_0 (x : Fin 8 → Vec) : al x 5 0 = x 3 2 + x 4 1 := by
  simp [al, Gr, Mr_rows, KWA3StaticTimeSplit.normalize, KWPrincipalSymbol.orderedRows, KWPrincipalSymbol.connectionJets,
    KWPrincipalSymbol.higgsJets, KWOperatorConjugation.linearQ, KWOperatorConjugation.linearC,
    KWOperatorConjugation.linearB, KWOperatorConjugation.linearG, KWOperatorConjugation.gaugeS,
    KWOperatorConjugation.cov, hodge, bracket,
    KWPairConsumer330.valA, KWPairConsumer330.valB] <;> ring

theorem al_5_1 (x : Fin 8 → Vec) : al x 5 1 = -x 4 0 - x 6 2 := by
  simp [al, Gr, Mr_rows, KWA3StaticTimeSplit.normalize, KWPrincipalSymbol.orderedRows, KWPrincipalSymbol.connectionJets,
    KWPrincipalSymbol.higgsJets, KWOperatorConjugation.linearQ, KWOperatorConjugation.linearC,
    KWOperatorConjugation.linearB, KWOperatorConjugation.linearG, KWOperatorConjugation.gaugeS,
    KWOperatorConjugation.cov, hodge, bracket,
    KWPairConsumer330.valA, KWPairConsumer330.valB] <;> ring

theorem al_5_2 (x : Fin 8 → Vec) : al x 5 2 = -x 3 0 + x 6 1 := by
  simp [al, Gr, Mr_rows, KWA3StaticTimeSplit.normalize, KWPrincipalSymbol.orderedRows, KWPrincipalSymbol.connectionJets,
    KWPrincipalSymbol.higgsJets, KWOperatorConjugation.linearQ, KWOperatorConjugation.linearC,
    KWOperatorConjugation.linearB, KWOperatorConjugation.linearG, KWOperatorConjugation.gaugeS,
    KWOperatorConjugation.cov, hodge, bracket,
    KWPairConsumer330.valA, KWPairConsumer330.valB] <;> ring

theorem al_6_0 (x : Fin 8 → Vec) : al x 6 0 = -x 3 1 + x 4 2 := by
  simp [al, Gr, Mr_rows, KWA3StaticTimeSplit.normalize, KWPrincipalSymbol.orderedRows, KWPrincipalSymbol.connectionJets,
    KWPrincipalSymbol.higgsJets, KWOperatorConjugation.linearQ, KWOperatorConjugation.linearC,
    KWOperatorConjugation.linearB, KWOperatorConjugation.linearG, KWOperatorConjugation.gaugeS,
    KWOperatorConjugation.cov, hodge, bracket,
    KWPairConsumer330.valA, KWPairConsumer330.valB] <;> ring

theorem al_6_1 (x : Fin 8 → Vec) : al x 6 1 = x 3 0 + x 5 2 := by
  simp [al, Gr, Mr_rows, KWA3StaticTimeSplit.normalize, KWPrincipalSymbol.orderedRows, KWPrincipalSymbol.connectionJets,
    KWPrincipalSymbol.higgsJets, KWOperatorConjugation.linearQ, KWOperatorConjugation.linearC,
    KWOperatorConjugation.linearB, KWOperatorConjugation.linearG, KWOperatorConjugation.gaugeS,
    KWOperatorConjugation.cov, hodge, bracket,
    KWPairConsumer330.valA, KWPairConsumer330.valB] <;> ring

theorem al_6_2 (x : Fin 8 → Vec) : al x 6 2 = -x 4 0 - x 5 1 := by
  simp [al, Gr, Mr_rows, KWA3StaticTimeSplit.normalize, KWPrincipalSymbol.orderedRows, KWPrincipalSymbol.connectionJets,
    KWPrincipalSymbol.higgsJets, KWOperatorConjugation.linearQ, KWOperatorConjugation.linearC,
    KWOperatorConjugation.linearB, KWOperatorConjugation.linearG, KWOperatorConjugation.gaugeS,
    KWOperatorConjugation.cov, hodge, bracket,
    KWPairConsumer330.valA, KWPairConsumer330.valB] <;> ring

theorem al_7_0 (x : Fin 8 → Vec) : al x 7 0 = x 1 2 - x 2 1 := by
  simp [al, Gr, Mr_rows, KWA3StaticTimeSplit.normalize, KWPrincipalSymbol.orderedRows, KWPrincipalSymbol.connectionJets,
    KWPrincipalSymbol.higgsJets, KWOperatorConjugation.linearQ, KWOperatorConjugation.linearC,
    KWOperatorConjugation.linearB, KWOperatorConjugation.linearG, KWOperatorConjugation.gaugeS,
    KWOperatorConjugation.cov, hodge, bracket,
    KWPairConsumer330.valA, KWPairConsumer330.valB] <;> ring

theorem al_7_1 (x : Fin 8 → Vec) : al x 7 1 = -x 0 2 + x 2 0 := by
  simp [al, Gr, Mr_rows, KWA3StaticTimeSplit.normalize, KWPrincipalSymbol.orderedRows, KWPrincipalSymbol.connectionJets,
    KWPrincipalSymbol.higgsJets, KWOperatorConjugation.linearQ, KWOperatorConjugation.linearC,
    KWOperatorConjugation.linearB, KWOperatorConjugation.linearG, KWOperatorConjugation.gaugeS,
    KWOperatorConjugation.cov, hodge, bracket,
    KWPairConsumer330.valA, KWPairConsumer330.valB] <;> ring

theorem al_7_2 (x : Fin 8 → Vec) : al x 7 2 = x 0 1 - x 1 0 := by
  simp [al, Gr, Mr_rows, KWA3StaticTimeSplit.normalize, KWPrincipalSymbol.orderedRows, KWPrincipalSymbol.connectionJets,
    KWPrincipalSymbol.higgsJets, KWOperatorConjugation.linearQ, KWOperatorConjugation.linearC,
    KWOperatorConjugation.linearB, KWOperatorConjugation.linearG, KWOperatorConjugation.gaugeS,
    KWOperatorConjugation.cov, hodge, bracket,
    KWPairConsumer330.valA, KWPairConsumer330.valB] <;> ring

/-! Real identities. -/

theorem Gr2_sq (x : Fin 8 → Vec) : Gr 2 (Gr 2 x) = -x := by
  refine ext8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp only [Pi.neg_apply, neg_neg, Gr0_0, Gr0_1, Gr0_2, Gr0_3, Gr0_4, Gr0_5, Gr0_6, Gr0_7, Gr1_0, Gr1_1, Gr1_2, Gr1_3, Gr1_4, Gr1_5, Gr1_6, Gr1_7, Gr2_0, Gr2_1, Gr2_2, Gr2_3, Gr2_4, Gr2_5, Gr2_6, Gr2_7]

theorem Gr0_Gr2 (x : Fin 8 → Vec) : Gr 0 (Gr 2 x) = -Gr 2 (Gr 0 x) := by
  refine ext8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp only [Pi.neg_apply, neg_neg, Gr0_0, Gr0_1, Gr0_2, Gr0_3, Gr0_4, Gr0_5, Gr0_6, Gr0_7, Gr1_0, Gr1_1, Gr1_2, Gr1_3, Gr1_4, Gr1_5, Gr1_6, Gr1_7, Gr2_0, Gr2_1, Gr2_2, Gr2_3, Gr2_4, Gr2_5, Gr2_6, Gr2_7]

theorem Gr1_Gr2 (x : Fin 8 → Vec) : Gr 1 (Gr 2 x) = -Gr 2 (Gr 1 x) := by
  refine ext8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp only [Pi.neg_apply, neg_neg, Gr0_0, Gr0_1, Gr0_2, Gr0_3, Gr0_4, Gr0_5, Gr0_6, Gr0_7, Gr1_0, Gr1_1, Gr1_2, Gr1_3, Gr1_4, Gr1_5, Gr1_6, Gr1_7, Gr2_0, Gr2_1, Gr2_2, Gr2_3, Gr2_4, Gr2_5, Gr2_6, Gr2_7]

theorem al_Gr2 (x : Fin 8 → Vec) : al (Gr 2 x) = -Gr 2 (al x) := by
  funext r k
  revert r k
  apply forall24 <;> simp only [Pi.neg_apply, neg_neg, al_0_0, al_0_1, al_0_2, al_1_0, al_1_1, al_1_2, al_2_0, al_2_1, al_2_2, al_3_0, al_3_1, al_3_2, al_4_0, al_4_1, al_4_2, al_5_0, al_5_1, al_5_2, al_6_0, al_6_1, al_6_2, al_7_0, al_7_1, al_7_2, Gr0_0, Gr0_1, Gr0_2, Gr0_3, Gr0_4, Gr0_5, Gr0_6, Gr0_7, Gr1_0, Gr1_1, Gr1_2, Gr1_3, Gr1_4, Gr1_5, Gr1_6, Gr1_7, Gr2_0, Gr2_1, Gr2_2, Gr2_3, Gr2_4, Gr2_5, Gr2_6, Gr2_7] <;> ring

theorem al_cr0 (x : Fin 8 → Vec) : al (cr 0 x) = -cr 0 (al x) := by
  funext r k
  revert r k
  apply forall24 <;> simp only [cr, Pi.neg_apply, neg_neg, al_0_0, al_0_1, al_0_2, al_1_0, al_1_1, al_1_2, al_2_0, al_2_1, al_2_2, al_3_0, al_3_1, al_3_2, al_4_0, al_4_1, al_4_2, al_5_0, al_5_1, al_5_2, al_6_0, al_6_1, al_6_2, al_7_0, al_7_1, al_7_2, Gr0_0, Gr0_1, Gr0_2, Gr0_3, Gr0_4, Gr0_5, Gr0_6, Gr0_7, Gr1_0, Gr1_1, Gr1_2, Gr1_3, Gr1_4, Gr1_5, Gr1_6, Gr1_7, Gr2_0, Gr2_1, Gr2_2, Gr2_3, Gr2_4, Gr2_5, Gr2_6, Gr2_7] <;> ring

theorem al_cr1 (x : Fin 8 → Vec) : al (cr 1 x) = -cr 1 (al x) := by
  funext r k
  revert r k
  apply forall24 <;> simp only [cr, Pi.neg_apply, neg_neg, al_0_0, al_0_1, al_0_2, al_1_0, al_1_1, al_1_2, al_2_0, al_2_1, al_2_2, al_3_0, al_3_1, al_3_2, al_4_0, al_4_1, al_4_2, al_5_0, al_5_1, al_5_2, al_6_0, al_6_1, al_6_2, al_7_0, al_7_1, al_7_2, Gr0_0, Gr0_1, Gr0_2, Gr0_3, Gr0_4, Gr0_5, Gr0_6, Gr0_7, Gr1_0, Gr1_1, Gr1_2, Gr1_3, Gr1_4, Gr1_5, Gr1_6, Gr1_7, Gr2_0, Gr2_1, Gr2_2, Gr2_3, Gr2_4, Gr2_5, Gr2_6, Gr2_7] <;> ring

theorem al_quartic (x : Fin 8 → Vec) :
    ∀ r k, al (al (al (al x))) r k - 5 * al (al x) r k + 4 * x r k = 0 := by
  apply forall24 <;> simp only [al_0_0, al_0_1, al_0_2, al_1_0, al_1_1, al_1_2, al_2_0, al_2_1, al_2_2, al_3_0, al_3_1, al_3_2, al_4_0, al_4_1, al_4_2, al_5_0, al_5_1, al_5_2, al_6_0, al_6_1, al_6_2, al_7_0, al_7_1, al_7_2] <;> ring

theorem al_symm (x y : Fin 8 → Vec) :
    KWA3TransverseSymmetry.pairing (al x) y = KWA3TransverseSymmetry.pairing x (al y) := by
  simp only [KWA3TransverseSymmetry.pairing, Fin.sum_univ_eight, Fin.sum_univ_three, al_0_0, al_0_1, al_0_2, al_1_0, al_1_1, al_1_2, al_2_0, al_2_1, al_2_2, al_3_0, al_3_1, al_3_2, al_4_0, al_4_1, al_4_2, al_5_0, al_5_1, al_5_2, al_6_0, al_6_1, al_6_2, al_7_0, al_7_1, al_7_2]
  ring

/-! Complex lift. -/

theorem complexify_neg (a b : Fin 8 → Vec) :
    KWPairPrincipal314.complexify (-a) (-b) = -KWPairPrincipal314.complexify a b := by
  apply PiLp.ext
  intro rk
  simp only [KWPairPrincipal314.complexify, Pi.neg_apply, Complex.ofReal_neg, PiLp.neg_apply]
  ring

theorem alpha_eq (z : CValue) :
    alphaC z = KWPairPrincipal314.complexify (al (KWPairPrincipal314.reSlots z))
      (al (KWPairPrincipal314.imSlots z)) := by
  show KWPairPrincipal314.principal 2 (Input2OrdinaryPhaseAlgebra139.Cm 0 (staticPhi 1 1 0 ![0, 0, 1]) z) =
    KWPairPrincipal314.complexify (Gr 2 (Mr (KWPairPrincipal314.reSlots z)))
      (Gr 2 (Mr (KWPairPrincipal314.imSlots z)))
  rw [G_eq, Cm_eq, KWPairPrincipal314.reSlots_complexify, KWPairPrincipal314.imSlots_complexify]

theorem complexify_slots (z : CValue) :
    KWPairPrincipal314.complexify (KWPairPrincipal314.reSlots z) (KWPairPrincipal314.imSlots z) = z := by
  apply PiLp.ext
  intro rk
  apply Complex.ext <;>
    simp [KWPairPrincipal314.complexify, KWPairPrincipal314.reSlots, KWPairPrincipal314.imSlots]

theorem slot_apply (z : CValue) (r : Fin 8) (k : Fin 3) :
    z (r, k) = ((KWPairPrincipal314.reSlots z r k : ℝ) : ℂ) +
      Complex.I * ((KWPairPrincipal314.imSlots z r k : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [KWPairPrincipal314.reSlots, KWPairPrincipal314.imSlots]

/-- First discriminator, on the original complex fibre. -/
theorem disc00 (z : CValue) : alphaC z (0, 0) = z (1, 1) + z (2, 2) := by
  rw [alpha_eq]
  apply Complex.ext <;>
    simp [KWPairPrincipal314.complexify, al_0_0, KWPairPrincipal314.reSlots,
      KWPairPrincipal314.imSlots]

/-- First discriminator, second entry. -/
theorem disc01 (z : CValue) : alphaC z (0, 1) = -z (1, 0) + z (7, 2) := by
  rw [alpha_eq]
  apply Complex.ext <;>
    simp [KWPairPrincipal314.complexify, al_0_1, KWPairPrincipal314.reSlots,
      KWPairPrincipal314.imSlots] <;> ring

theorem alpha_herm (z w : CValue) : ⟪alphaC z, w⟫_ℂ = ⟪z, alphaC w⟫_ℂ := by
  apply Complex.ext <;>
    simp only [KWPairPrincipal314.inner_re, KWPairPrincipal314.inner_im, alpha_eq,
      KWPairPrincipal314.reSlots_complexify, KWPairPrincipal314.imSlots_complexify, al_symm]

theorem alpha_quartic (z : CValue) :
    alphaC (alphaC (alphaC (alphaC z))) - (5 : ℂ) • alphaC (alphaC z) + (4 : ℂ) • z = 0 := by
  apply PiLp.ext
  rintro ⟨r, k⟩
  have h1 := al_quartic (KWPairPrincipal314.reSlots z) r k
  have h2 := al_quartic (KWPairPrincipal314.imSlots z) r k
  have c1 : ((al (al (al (al (KWPairPrincipal314.reSlots z)))) r k : ℝ) : ℂ) -
      5 * ((al (al (KWPairPrincipal314.reSlots z)) r k : ℝ) : ℂ) +
      4 * ((KWPairPrincipal314.reSlots z r k : ℝ) : ℂ) = 0 := by exact_mod_cast h1
  have c2 : ((al (al (al (al (KWPairPrincipal314.imSlots z)))) r k : ℝ) : ℂ) -
      5 * ((al (al (KWPairPrincipal314.imSlots z)) r k : ℝ) : ℂ) +
      4 * ((KWPairPrincipal314.imSlots z r k : ℝ) : ℂ) = 0 := by exact_mod_cast h2
  simp only [alpha_eq, KWPairPrincipal314.reSlots_complexify, KWPairPrincipal314.imSlots_complexify,
    PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
  rw [slot_apply z r k]
  simp only [KWPairPrincipal314.complexify]
  linear_combination c1 + Complex.I * c2

theorem G2_sq (z : CValue) :
    KWPairPrincipal314.principal 2 (KWPairPrincipal314.principal 2 z) = -z := by
  simp only [G_eq, KWPairPrincipal314.reSlots_complexify, KWPairPrincipal314.imSlots_complexify,
    Gr2_sq, complexify_neg, complexify_slots]

theorem alpha_G2 (z : CValue) :
    alphaC (KWPairPrincipal314.principal 2 z) = -KWPairPrincipal314.principal 2 (alphaC z) := by
  simp only [alpha_eq, G_eq, KWPairPrincipal314.reSlots_complexify,
    KWPairPrincipal314.imSlots_complexify, al_Gr2, complexify_neg]

theorem G0_G2 (z : CValue) :
    KWPairPrincipal314.principal 0 (KWPairPrincipal314.principal 2 z) =
      -KWPairPrincipal314.principal 2 (KWPairPrincipal314.principal 0 z) := by
  simp only [G_eq, KWPairPrincipal314.reSlots_complexify, KWPairPrincipal314.imSlots_complexify,
    Gr0_Gr2, complexify_neg]

theorem G1_G2 (z : CValue) :
    KWPairPrincipal314.principal 1 (KWPairPrincipal314.principal 2 z) =
      -KWPairPrincipal314.principal 2 (KWPairPrincipal314.principal 1 z) := by
  simp only [G_eq, KWPairPrincipal314.reSlots_complexify, KWPairPrincipal314.imSlots_complexify,
    Gr1_Gr2, complexify_neg]

theorem Ctan_eq (j : Fin 3) (z : CValue) :
    -KWPairPrincipal314.principal 2 (KWPairPrincipal314.principal j z) =
      KWPairPrincipal314.complexify (cr j (KWPairPrincipal314.reSlots z))
        (cr j (KWPairPrincipal314.imSlots z)) := by
  simp only [G_eq, KWPairPrincipal314.reSlots_complexify, KWPairPrincipal314.imSlots_complexify,
    cr, complexify_neg]

/-- Skewness of `Ctan j` through the accepted `principal_skew` (328), twice. -/
theorem Ctan_skew (j : Fin 3)
    (hj : ∀ w : CValue, KWPairPrincipal314.principal j (KWPairPrincipal314.principal 2 w) =
      -KWPairPrincipal314.principal 2 (KWPairPrincipal314.principal j w))
    (z w : CValue) :
    ⟪-KWPairPrincipal314.principal 2 (KWPairPrincipal314.principal j z), w⟫_ℂ =
      -⟪z, -KWPairPrincipal314.principal 2 (KWPairPrincipal314.principal j w)⟫_ℂ := by
  rw [inner_neg_left, KWPairPrincipal314.principal_skew, KWPairPrincipal314.principal_skew, hj]
  simp only [neg_neg]

theorem alpha_Ctan (j : Fin 3) (hj : ∀ x : Fin 8 → Vec, al (cr j x) = -cr j (al x)) (z : CValue) :
    alphaC (-KWPairPrincipal314.principal 2 (KWPairPrincipal314.principal j z)) =
      -(-KWPairPrincipal314.principal 2 (KWPairPrincipal314.principal j (alphaC z))) := by
  rw [Ctan_eq, Ctan_eq, alpha_eq, alpha_eq, KWPairPrincipal314.reSlots_complexify,
    KWPairPrincipal314.imSlots_complexify, KWPairPrincipal314.reSlots_complexify,
    KWPairPrincipal314.imSlots_complexify, hj, hj, complexify_neg]

theorem ordinary_model_polynomial :
  let M : CValue → CValue := fun z =>
    Input2OrdinaryPhaseAlgebra139.Cm 0 (staticPhi 1 1 0 ![0, 0, 1]) z
  let G : Fin 3 → CValue → CValue := KWPairPrincipal314.principal
  let alpha : CValue → CValue := fun z => G 2 (M z)
  let Ctan : Fin 3 → CValue → CValue := fun j z => -(G 2 (G j z))
  (∀ z w : CValue, ⟪alpha z, w⟫_ℂ = ⟪z, alpha w⟫_ℂ) ∧
  (∀ z : CValue,
    alpha (alpha (alpha (alpha z))) -
      (5 : ℂ) • alpha (alpha z) + (4 : ℂ) • z = 0) ∧
  (∀ z : CValue, G 2 (G 2 z) = -z) ∧
  (∀ z : CValue, alpha (G 2 z) = -(G 2 (alpha z))) ∧
  (∀ j : Fin 3, j ≠ 2 →
    (∀ z w : CValue, ⟪Ctan j z, w⟫_ℂ = -⟪z, Ctan j w⟫_ℂ) ∧
    (∀ z : CValue, alpha (Ctan j z) = -(Ctan j (alpha z)))) := by 
  intro M G alpha Ctan
  refine ⟨alpha_herm, alpha_quartic, G2_sq, alpha_G2, ?_⟩
  intro j hj
  fin_cases j
  · exact ⟨Ctan_skew 0 G0_G2, alpha_Ctan 0 al_cr0⟩
  · exact ⟨Ctan_skew 1 G1_G2, alpha_Ctan 1 al_cr1⟩
  · exact absurd rfl hj
end Input2OrdinaryModelPolynomial141
