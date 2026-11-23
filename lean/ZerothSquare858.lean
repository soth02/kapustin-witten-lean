import KerRealJoinObjects796
set_option autoImplicit false
noncomputable section
open KWStaticKWAlgebra KWOperatorConjugation KWA3StaticTimeSplit KWPrincipalSymbol
namespace KerRealTypeIZeroth858

/- These finite arrays are coefficients only. No derivative realization is assumed. -/
abbrev RV := Fin 8 → Vec

noncomputable def pot (A P : Fields) (v : RV) : RV :=
  KWA3StaticTimeSplit.normalize (orderedRows A P
    (fun i => v ⟨i.val, by omega⟩)
    (fun i => v ⟨4+i.val, by omega⟩) 0 0)

noncomputable def principal (j : Fin 3) (v : RV) : RV :=
  KWA3StaticTimeSplit.normalize (orderedRows 0 0 0 0
    (fun axis i => if axis = j.succ then v ⟨i.val, by omega⟩ else 0)
    (fun axis i => if axis = j.succ then v ⟨4+i.val, by omega⟩ else 0))

theorem bracket_zero_left (v : Vec) : bracket 0 v = 0 := by
  ext k; fin_cases k <;> simp [bracket]

theorem bracket_zero_right (v : Vec) : bracket v 0 = 0 := by
  ext k; fin_cases k <;> simp [bracket]

theorem principal_eq_symbol (j : Fin 3) (v : RV) :
    principal j v = KWA3StaticTimeSplit.normalize
      (fun r k => ∑ c : Fin 8, symbol j.succ r c * v c k) := by
  change KWA3StaticTimeSplit.normalize
    (orderedRows 0 0 0 0 (connectionJets j.succ v) (higgsJets j.succ v)) = _
  apply congrArg KWA3StaticTimeSplit.normalize
  funext r k
  exact (symbol_matches_rows j.succ v r k).symm

theorem principal_zero (v : RV) :
    principal 0 v = ![v 1,-v 0,-v 7,v 6,v 5,-v 4,-v 3,v 2] := by
  ext r k
  fin_cases r <;>
    simp [principal_eq_symbol, KWA3StaticTimeSplit.normalize,
      symbol,symbolInt,Matrix.map_apply,Fin.sum_univ_succ]

theorem principal_one (v : RV) :
    principal 1 v = ![v 2,v 7,-v 0,-v 5,v 6,v 3,-v 4,-v 1] := by
  ext r k
  fin_cases r <;>
    simp [principal_eq_symbol, KWA3StaticTimeSplit.normalize,
      symbol,symbolInt,Matrix.map_apply,Fin.sum_univ_succ]

theorem principal_two (v : RV) :
    principal 2 v = ![v 3,-v 6,v 5,-v 0,v 7,-v 2,v 1,-v 4] := by
  ext r k
  fin_cases r <;>
    simp [principal_eq_symbol, KWA3StaticTimeSplit.normalize,
      symbol,symbolInt,Matrix.map_apply,Fin.sum_univ_succ]

set_option maxHeartbeats 800000 in
theorem pot_special (A1 A2 P0 P1 P2 : Vec) (v : RV) :
    pot ![0,A1,A2,0] ![P0,P1,P2,0] v =
    ![bracket P0 (v 4) + bracket A1 (v 1) + bracket P1 (v 5) +
        bracket A2 (v 2) + bracket P2 (v 6),
      -bracket A1 (v 0) - bracket (v 4) P1 - bracket P0 (v 5) +
        bracket A2 (v 7) - bracket (v 3) P2,
      -bracket A2 (v 0) - bracket (v 4) P2 - bracket P0 (v 6) -
        bracket A1 (v 7) + bracket (v 3) P1,
      -bracket P0 (v 7) + bracket A1 (v 6) - bracket A2 (v 5) +
        bracket (v 1) P2 - bracket (v 2) P1,
      bracket (v 0) P0 + bracket A1 (v 5) + bracket (v 1) P1 +
        bracket A2 (v 6) + bracket (v 2) P2,
      bracket A2 (v 3) - bracket P2 (v 7) - bracket A1 (v 4) +
        bracket (v 0) P1 - bracket (v 1) P0,
      -bracket A1 (v 3) + bracket P1 (v 7) - bracket A2 (v 4) +
        bracket (v 0) P2 - bracket (v 2) P0,
      bracket A1 (v 2) - bracket A2 (v 1) - bracket (v 5) P2 -
        bracket P1 (v 6) - bracket (v 3) P0] := by
  funext r
  fin_cases r <;>
    simp [pot, KWA3StaticTimeSplit.normalize, orderedRows,
      linearQ,linearC,linearB,linearG,gaugeS,cov,hodge,
      bracket_zero_left,bracket_zero_right,Fin.coe_ofNat_eq_mod] <;> abel

noncomputable def zeroth (h p q : ℝ) (g : Vec) (J : Fin 3 → Fin 3 → ℝ)
    (pxr pxi pwr pwi : ℝ) (v : RV) : RV :=
  (∑ j : Fin 3, principal j
    (pot (staticDA J j.succ) (staticDPhi h p q g J pxr pxi pwr pwi j.succ) v)) +
  pot (staticA g) (staticPhi h p q g) (pot (staticA g) (staticPhi h p q g) v)

noncomputable def covCorrection (g : Vec) (J : Fin 3 → Fin 3 → ℝ) (v : RV) : RV :=
  fun r => ∑ j : Fin 3,
    (bracket (staticDA J j.succ j.succ) (v r) +
      bracket (staticA g j.succ) (bracket (staticA g j.succ) (v r)))

noncomputable def phiSquare (h p q : ℝ) (g : Vec) (v : RV) : RV :=
  fun r => ∑ i : Fin 3,
    bracket (staticPhi h p q g i.castSucc)
      (bracket (staticPhi h p q g i.castSucc) (v r))

set_option maxHeartbeats 800000 in
theorem zeroth_a0 (h p q : ℝ) (g : Vec) (J : Fin 3 → Fin 3 → ℝ)
    (pxr pxi pwr pwi : ℝ) (v : RV)
    (hcr1 : pwr = -pxi) (hcr2 : pwi = pxr)
    (h01 : J 1 0 = J 0 1) (h02 : J 2 0 = J 0 2) (h12 : J 2 1 = J 1 2) :
    zeroth h p q g J pxr pxi pwr pwi v 0 + covCorrection g J v 0 +
      phiSquare h p q g v 0 =
        -scalarJet h p q J • bracket ![1,0,0] (v 7) := by
  ext k
  fin_cases k <;>
    simp [zeroth, covCorrection, phiSquare, principal_zero, principal_one, principal_two,
      pot_special, bracket,
      staticA, staticPhi, staticDA, spatialDA, staticDPhi, spatialDPhi,
      scalarJet, Fin.sum_univ_succ, hcr1, hcr2, h01, h02, h12] <;> ring

set_option maxHeartbeats 800000 in
theorem zeroth_b3 (h p q : ℝ) (g : Vec) (J : Fin 3 → Fin 3 → ℝ)
    (pxr pxi pwr pwi : ℝ) (v : RV)
    (hcr1 : pwr = -pxi) (hcr2 : pwi = pxr)
    (h01 : J 1 0 = J 0 1) (h02 : J 2 0 = J 0 2) (h12 : J 2 1 = J 1 2) :
    zeroth h p q g J pxr pxi pwr pwi v 7 + covCorrection g J v 7 +
      phiSquare h p q g v 7 =
        scalarJet h p q J • bracket ![1,0,0] (v 0) := by
  ext k
  fin_cases k <;>
    simp [zeroth, covCorrection, phiSquare, principal_zero, principal_one, principal_two,
      pot_special, bracket,
      staticA, staticPhi, staticDA, spatialDA, staticDPhi, spatialDPhi,
      scalarJet, Fin.sum_univ_succ, hcr1, hcr2, h01, h02, h12] <;> ring

end KerRealTypeIZeroth858
