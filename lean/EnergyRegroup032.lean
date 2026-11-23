/-
EnergyRegroup032 — job zero-energy-join-032.  The FOUR family-II components (T, T') × (u, v):
integrated ORIGINAL-Gram derivative block + integrated RAW block ≥ 0, each under exactly the five
original binders, via one generic component lemma `fii_component` (constant-two Picone mass produced by
accepted 016/029 identities and consumed exactly by accepted 013 shifted signs through the 022 interface).
No sign, integrability, endpoint or compensating-term premise.  FI and the 20 raw contributions are NOT
here (see RESULT.md).
-/
import GateFII032

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace KWZeroEnergyJoin032
open Set MeasureTheory
open KWInteger084 KWData086 KWBasis016 KWBasisBridge025 KWDerInt029 KWRawInt030
open KWZeroFamilyII013 KWFamilyIIRaw022 KWConsumerII022 KWZeroRaw012 KWPhysK2096

theorem selOf9 (z : Fin 24 → ℝ) : selOf 9 z = z 6 := rfl
theorem selOf10 (z : Fin 24 → ℝ) : selOf 10 z = z 12 := rfl
theorem selOf11 (z : Fin 24 → ℝ) : selOf 11 z = sel_tp2 z := rfl

/-- Explicit form of the T' block: weights (1,1,2) on (tp0,tp1,tp2) = (selOf 9, selOf 10, selOf 11). -/
theorem blkTp_explicit032 (z : ℝ → Fin 24 → ℝ) (h : ℝ) :
    blk029 3 z h = p096 h * (1 * (dsel029 z 9 h) ^ 2 + 1 * (dsel029 z 10 h) ^ 2
      + 2 * (dsel029 z 11 h) ^ 2) := by
  have hS : Finset.univ.filter (fun k : Fin 24 => g029 k = 3) = {9, 10, 11} := by decide
  unfold blk029; rw [hS]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Fin.reduceEq, or_self, not_false_eq_true]
  have h9 : w029 9 = 1 := rfl
  have h10 : w029 10 = 1 := rfl
  have h11 : w029 11 = 2 := rfl
  rw [h9, h10, h11]; ring

theorem blk029T_z (z : ℝ → Fin 24 → ℝ) (h : ℝ) :
    blk029 2 z h
      = (1 - h ^ 2) * (deriv (fun t : ℝ => z t 3) h) ^ 2
        + (1 - h ^ 2) * (deriv (fun t : ℝ => z t 9) h) ^ 2
        + 2 * ((1 - h ^ 2) * (deriv (fun t : ℝ => sel_t2 (z t)) h) ^ 2) := by
  rw [blkT_explicit029]
  simp only [dsel029, selOf6, selOf7, selOf8, p096]
  ring

theorem blk029Tp_z (z : ℝ → Fin 24 → ℝ) (h : ℝ) :
    blk029 3 z h
      = (1 - h ^ 2) * (deriv (fun t : ℝ => z t 6) h) ^ 2
        + (1 - h ^ 2) * (deriv (fun t : ℝ => z t 12) h) ^ 2
        + 2 * ((1 - h ^ 2) * (deriv (fun t : ℝ => sel_tp2 (z t)) h) ^ 2) := by
  rw [blkTp_explicit032]
  simp only [dsel029, selOf9, selOf10, selOf11, p096]
  ring

theorem blkTp_as_Q013 (h : ℝ) (z : Fin 24 → ℝ) :
    blkTp h z = Q013 (Np022 h) ![sel_tp0 z, sel_tp1 z, sel_tp2 z] := by
  simp only [Q013, Np022, Fin.sum_univ_three, blkTp]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons]
  ring

theorem G013_entries : G013 0 0 = 1 ∧ G013 0 1 = 0 ∧ G013 0 2 = 0 ∧ G013 1 0 = 0 ∧ G013 1 1 = 1
    ∧ G013 1 2 = 0 ∧ G013 2 0 = 0 ∧ G013 2 1 = 0 ∧ G013 2 2 = 2 := by
  first
    | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | (simp (config := {decide := true}) [G013])

theorem blkTp_shifted_nonneg (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (z : Fin 24 → ℝ) :
    0 ≤ blkTp h z + 2 * (sel_tp0 z ^ 2 + sel_tp1 z ^ 2 + 2 * sel_tp2 z ^ 2) := by
  have hS := familyII_Tp_nonneg013 h h0 h1 ![sel_tp0 z, sel_tp1 z, sel_tp2 z]
  have hN : ∀ a b : Fin 3, Mres colTp h a b = Np022 h a b := fun a b =>
    (transport_Tp h a b).symm.trans (consumer_Tp022 h h0 h1 a b)
  obtain ⟨g00, g01, g02, g10, g11, g12, g20, g21, g22⟩ := G013_entries
  rw [blkTp_as_Q013]
  simp only [Q013, Fin.sum_univ_three, hN, g00, g01, g02, g10, g11, g12, g20, g21, g22] at hS ⊢
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons] at hS ⊢
  nlinarith [hS]

/-- Imaginary-field coordinate package (mirror of `coord_package_u`). -/
theorem coord_package_v (q : Pair084) (hq : PairCore084 q) (r : ℝ) (hr : 0 < r)
    (hm : Mode084 0 q r) (j : Fin 24) :
    IntegrableOn (fun h => (vMer086 q r h j) ^ 2) (Ioo (0:ℝ) 1) volume ∧
    IntegrableOn (fun h => (1 - h ^ 2) * (deriv (fun t : ℝ => vMer086 q r t j) h) ^ 2)
      (Ioo (0:ℝ) 1) volume ∧
    IntegrableOn (fun h => (1 - h ^ 2) * (deriv (fun t : ℝ => vMer086 q r t j) h
      - vMer086 q r h j / h) ^ 2) (Ioo (0:ℝ) 1) volume := by
  obtain ⟨δ, hpole, C, M, hδ0, hδp, hp1, hC, hM, hall⟩ :=
    KWBounds015.actual_zero_profile_bounds015 q hq r hr hm
  obtain ⟨hFc, hFcol, hFB, hFW, -, -, -⟩ := hall (Sum.inr j)
  have hσ : ∀ h, (fun t : ℝ => vMer086 q r t j) h
      = (1 * KWBounds015.profile015 q r (Sum.inr j) h
        + 1 * KWBounds015.profile015 q r (Sum.inr j) h) / 2 := by
    intro h
    show vMer086 q r h j = (1 * vMer086 q r h j + 1 * vMer086 q r h j) / 2
    ring
  obtain ⟨-, -, -, -, -, hI1, hI2, hI3, -⟩ :=
    KWPiconeSel029.combo_package029 _ _ (fun t : ℝ => vMer086 q r t j) 1 1 δ hpole C M
      (by simp) (by simp) hσ hδ0 hδp hp1 hC hM hFc hFcol hFB hFW hFc hFcol hFB hFW
  exact ⟨hI1, hI2, hI3⟩

/-- **Generic family-II component.**  Original Gram (1,1,2) on `(z·i, z·j, σ∘z)`, raw block `R`,
shifted pointwise sign, the accepted triple Picone identity and the seven integrabilities give the
integrated component sign. -/
theorem fii_component (z : ℝ → Fin 24 → ℝ) (i j : Fin 24) (σ : (Fin 24 → ℝ) → ℝ) (b : Fin 14)
    (R : ℝ → (Fin 24 → ℝ) → ℝ)
    (hK : ∀ h : ℝ, blk029 b z h
      = (1 - h ^ 2) * (deriv (fun t : ℝ => z t i) h) ^ 2
        + (1 - h ^ 2) * (deriv (fun t : ℝ => z t j) h) ^ 2
        + 2 * ((1 - h ^ 2) * (deriv (fun t : ℝ => σ (z t)) h) ^ 2))
    (hshift : ∀ h : ℝ, 0 < h → h < 1 →
      0 ≤ R h (z h) + 2 * ((z h i) ^ 2 + (z h j) ^ 2 + 2 * (σ (z h)) ^ 2))
    (hIi : IntegrableOn (fun h => (z h i) ^ 2) (Ioo (0:ℝ) 1) volume)
    (hIj : IntegrableOn (fun h => (z h j) ^ 2) (Ioo (0:ℝ) 1) volume)
    (hIσ : IntegrableOn (fun h => (σ (z h)) ^ 2) (Ioo (0:ℝ) 1) volume)
    (hIdi : IntegrableOn (fun h => (1 - h ^ 2) * (deriv (fun t : ℝ => z t i) h) ^ 2) (Ioo (0:ℝ) 1) volume)
    (hIdj : IntegrableOn (fun h => (1 - h ^ 2) * (deriv (fun t : ℝ => z t j) h) ^ 2) (Ioo (0:ℝ) 1) volume)
    (hIdσ : IntegrableOn (fun h => (1 - h ^ 2) * (deriv (fun t : ℝ => σ (z t)) h) ^ 2) (Ioo (0:ℝ) 1) volume)
    (hIR : IntegrableOn (fun h => R h (z h)) (Ioo (0:ℝ) 1) volume)
    (htr : (∫ h in Ioo (0:ℝ) 1, (1 - h ^ 2) * (deriv (fun t : ℝ => z t i) h) ^ 2)
        + (∫ h in Ioo (0:ℝ) 1, (1 - h ^ 2) * (deriv (fun t : ℝ => z t j) h) ^ 2)
        + 2 * (∫ h in Ioo (0:ℝ) 1, (1 - h ^ 2) * (deriv (fun t : ℝ => σ (z t)) h) ^ 2)
      = ((∫ h in Ioo (0:ℝ) 1, (1 - h ^ 2) * (deriv (fun t : ℝ => z t i) h - z h i / h) ^ 2)
        + (∫ h in Ioo (0:ℝ) 1, (1 - h ^ 2) * (deriv (fun t : ℝ => z t j) h - z h j / h) ^ 2)
        + 2 * (∫ h in Ioo (0:ℝ) 1, (1 - h ^ 2) * (deriv (fun t : ℝ => σ (z t)) h - σ (z h) / h) ^ 2))
        + 2 * ((∫ h in Ioo (0:ℝ) 1, (z h i) ^ 2) + (∫ h in Ioo (0:ℝ) 1, (z h j) ^ 2)
          + 2 * ∫ h in Ioo (0:ℝ) 1, (σ (z h)) ^ 2)) :
    0 ≤ (∫ h in Ioo (0:ℝ) 1, blk029 b z h) + ∫ h in Ioo (0:ℝ) 1, R h (z h) := by
  have hsplit : (∫ h in Ioo (0:ℝ) 1, blk029 b z h)
      = (∫ h in Ioo (0:ℝ) 1, (1 - h ^ 2) * (deriv (fun t : ℝ => z t i) h) ^ 2)
        + (∫ h in Ioo (0:ℝ) 1, (1 - h ^ 2) * (deriv (fun t : ℝ => z t j) h) ^ 2)
        + 2 * ∫ h in Ioo (0:ℝ) 1, (1 - h ^ 2) * (deriv (fun t : ℝ => σ (z t)) h) ^ 2 := by
    have hfun : (fun h => blk029 b z h)
        = fun h => (1 - h ^ 2) * (deriv (fun t : ℝ => z t i) h) ^ 2
          + (1 - h ^ 2) * (deriv (fun t : ℝ => z t j) h) ^ 2
          + 2 * ((1 - h ^ 2) * (deriv (fun t : ℝ => σ (z t)) h) ^ 2) := by
      funext h; exact hK h
    have hadd : IntegrableOn (fun h => (1 - h ^ 2) * (deriv (fun t : ℝ => z t i) h) ^ 2
        + (1 - h ^ 2) * (deriv (fun t : ℝ => z t j) h) ^ 2) (Ioo (0:ℝ) 1) volume := hIdi.add hIdj
    have hσ2 : IntegrableOn (fun h => 2 * ((1 - h ^ 2)
        * (deriv (fun t : ℝ => σ (z t)) h) ^ 2)) (Ioo (0:ℝ) 1) volume := hIdσ.const_mul 2
    rw [hfun]
    simp only [integral_add hadd hσ2, integral_add hIdi hIdj, integral_const_mul]
  have hnn : ∀ (F : ℝ → ℝ), 0 ≤ ∫ h in Ioo (0:ℝ) 1, (1 - h ^ 2) * (F h) ^ 2 := by
    intro F
    apply setIntegral_nonneg measurableSet_Ioo
    intro h hh
    have : 0 < 1 - h ^ 2 := by nlinarith [hh.1, hh.2]
    positivity
  have hSi := hnn (fun h => deriv (fun t : ℝ => z t i) h - z h i / h)
  have hSj := hnn (fun h => deriv (fun t : ℝ => z t j) h - z h j / h)
  have hSσ := hnn (fun h => deriv (fun t : ℝ => σ (z t)) h - σ (z h) / h)
  have hmass : 0 ≤ (∫ h in Ioo (0:ℝ) 1, R h (z h))
      + 2 * ((∫ h in Ioo (0:ℝ) 1, (z h i) ^ 2) + (∫ h in Ioo (0:ℝ) 1, (z h j) ^ 2)
        + 2 * ∫ h in Ioo (0:ℝ) 1, (σ (z h)) ^ 2) := by
    have hMσ : IntegrableOn (fun h => 2 * (σ (z h)) ^ 2) (Ioo (0:ℝ) 1) volume := hIσ.const_mul 2
    have hM1 : IntegrableOn (fun h => (z h i) ^ 2 + (z h j) ^ 2) (Ioo (0:ℝ) 1) volume := hIi.add hIj
    have hM12 : IntegrableOn (fun h => (z h i) ^ 2 + (z h j) ^ 2 + 2 * (σ (z h)) ^ 2)
        (Ioo (0:ℝ) 1) volume := hM1.add hMσ
    have hM2 : IntegrableOn (fun h => 2 * ((z h i) ^ 2 + (z h j) ^ 2 + 2 * (σ (z h)) ^ 2))
        (Ioo (0:ℝ) 1) volume := hM12.const_mul 2
    have hcomb : (∫ h in Ioo (0:ℝ) 1, (R h (z h) + 2 * ((z h i) ^ 2 + (z h j) ^ 2 + 2 * (σ (z h)) ^ 2)))
        = (∫ h in Ioo (0:ℝ) 1, R h (z h))
          + 2 * ((∫ h in Ioo (0:ℝ) 1, (z h i) ^ 2) + (∫ h in Ioo (0:ℝ) 1, (z h j) ^ 2)
            + 2 * ∫ h in Ioo (0:ℝ) 1, (σ (z h)) ^ 2) := by
      simp only [integral_add hIR hM2, integral_const_mul, integral_add hM1 hMσ, integral_add hIi hIj]
    rw [← hcomb]
    apply setIntegral_nonneg measurableSet_Ioo
    intro h hh
    exact hshift h hh.1 hh.2
  simp only at hSi hSj hSσ
  linarith [hsplit, htr, hSi, hSj, hSσ, hmass]

/-- Raw-block integrabilities of T, T' on u and v, projected from the accepted 031 parent. -/
theorem raw_TTp_integrable (q : Pair084) (hq : PairCore084 q) (r : ℝ) (hr : 0 < r)
    (hm : Mode084 0 q r) :
    IntegrableOn (fun h => blkT h (uMer086 q r h)) (Ioo (0:ℝ) 1) volume ∧
    IntegrableOn (fun h => blkTp h (uMer086 q r h)) (Ioo (0:ℝ) 1) volume ∧
    IntegrableOn (fun h => blkT h (vMer086 q r h)) (Ioo (0:ℝ) 1) volume ∧
    IntegrableOn (fun h => blkTp h (vMer086 q r h)) (Ioo (0:ℝ) 1) volume := by
  have hraw := KWPassageF2031.actual_zero_passage031 q hq r hr hm
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hBLK, -⟩ := hraw
  obtain ⟨-, -, hu, hv⟩ := hBLK
  obtain ⟨-, -, hTu, hTpu, -⟩ := hu
  obtain ⟨-, -, hTv, hTpv, -⟩ := hv
  exact ⟨hTu, hTpu, hTv, hTpv⟩

/-- **All four family-II components** (T,u), (T',u), (T,v), (T',v). -/
theorem fii_all032 (q : Pair084) (hq : PairCore084 q) (r : ℝ) (hr : 0 < r) (hm : Mode084 0 q r) :
    (0 ≤ (∫ h in Ioo (0:ℝ) 1, blk029 2 (uMer086 q r) h) + ∫ h in Ioo (0:ℝ) 1, blkT h (uMer086 q r h))
    ∧ (0 ≤ (∫ h in Ioo (0:ℝ) 1, blk029 3 (uMer086 q r) h) + ∫ h in Ioo (0:ℝ) 1, blkTp h (uMer086 q r h))
    ∧ (0 ≤ (∫ h in Ioo (0:ℝ) 1, blk029 2 (vMer086 q r) h) + ∫ h in Ioo (0:ℝ) 1, blkT h (vMer086 q r h))
    ∧ (0 ≤ (∫ h in Ioo (0:ℝ) 1, blk029 3 (vMer086 q r) h) + ∫ h in Ioo (0:ℝ) 1, blkTp h (vMer086 q r h)) := by
  obtain ⟨hTu, hTpu, hTv, hTpv⟩ := raw_TTp_integrable q hq r hr hm
  obtain ⟨u3sq, u3d, -⟩ := coord_package_u q hq r hr hm 3
  obtain ⟨u9sq, u9d, -⟩ := coord_package_u q hq r hr hm 9
  obtain ⟨u6sq, u6d, -⟩ := coord_package_u q hq r hr hm 6
  obtain ⟨u12sq, u12d, -⟩ := coord_package_u q hq r hr hm 12
  obtain ⟨v3sq, v3d, -⟩ := coord_package_v q hq r hr hm 3
  obtain ⟨v9sq, v9d, -⟩ := coord_package_v q hq r hr hm 9
  obtain ⟨v6sq, v6d, -⟩ := coord_package_v q hq r hr hm 6
  obtain ⟨v12sq, v12d, -⟩ := coord_package_v q hq r hr hm 12
  obtain ⟨-, utσ, utd, -, -⟩ := KWPiconeSel029.u_t_package029 q hq r hr hm
  obtain ⟨-, utpσ, utpd, -, -⟩ := KWPiconeSel029.u_tp_package029 q hq r hr hm
  obtain ⟨-, vtσ, vtd, -, -⟩ := KWPiconeSel029.v_t_package029 q hq r hr hm
  obtain ⟨-, vtpσ, vtpd, -, -⟩ := KWPiconeSel029.v_tp_package029 q hq r hr hm
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact fii_component (uMer086 q r) 3 9 sel_t2 2 blkT (blk029T_z _)
      (fun h h0 h1 => blkT_shifted_nonneg h h0 h1 (uMer086 q r h))
      u3sq u9sq utσ u3d u9d utd hTu (KWPiconeSel029.u_t_triple029 q hq r hr hm)
  · exact fii_component (uMer086 q r) 6 12 sel_tp2 3 blkTp (blk029Tp_z _)
      (fun h h0 h1 => blkTp_shifted_nonneg h h0 h1 (uMer086 q r h))
      u6sq u12sq utpσ u6d u12d utpd hTpu (KWPiconeSel029.u_tp_triple029 q hq r hr hm)
  · exact fii_component (vMer086 q r) 3 9 sel_t2 2 blkT (blk029T_z _)
      (fun h h0 h1 => blkT_shifted_nonneg h h0 h1 (vMer086 q r h))
      v3sq v9sq vtσ v3d v9d vtd hTv (KWPiconeSel029.v_t_triple029 q hq r hr hm)
  · exact fii_component (vMer086 q r) 6 12 sel_tp2 3 blkTp (blk029Tp_z _)
      (fun h h0 h1 => blkTp_shifted_nonneg h h0 h1 (vMer086 q r h))
      v6sq v12sq vtpσ v6d v12d vtpd hTpv (KWPiconeSel029.v_tp_triple029 q hq r hr hm)

end KWZeroEnergyJoin032
