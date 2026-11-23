/-
GateFII032 — job zero-energy-join-032 (Z0-E-Join-Lean gate).

ONE original family-II half-selector energy sign, block FII-T on the actual REAL meridian
field `uMer086 q r`, with the ORIGINAL Gram (1,1,2) (weight 2 on the halved selector
`sel_t2 = (z17 - z19)/2`), against its RAW coefficient block `blkT` (KWRawInt030, verbatim
Q012 summand), under exactly the five original binders `q hq r hr hm`.

Sign route (written 026 clause FII, S-013 + Lemma P):
  ∫ blk029 2 u + ∫ blkT(u)
    = [∫p(t0'-t0/h)² + ∫p(t1'-t1/h)² + 2∫p(t2'-t2/h)²]              (each ≥ 0)
    + ∫ [ blkT(u) + 2(t0² + t1² + 2 t2²) ]                             (= ∫ Q013(Mres colT + 2G013) t ≥ 0)
The constant-two mass 2(t0²+t1²+2t2²) is produced by the accepted Picone identities
(ActualPicone016 on coordinates 3, 9; SelectorPicone029 on the halved selector) and is
consumed EXACTLY by the accepted shifted sign familyII_T_nonneg013 (N + 2G).  No mass is
assumed, moved or dropped.
-/
import FullPassage031
import SelectorPicone029
import ConsumerII022

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace KWZeroEnergyJoin032
open Set MeasureTheory
open KWInteger084 KWData086 KWBasis016 KWBasisBridge025 KWDerInt029 KWRawInt030
open KWZeroFamilyII013 KWFamilyIIRaw022 KWConsumerII022 KWZeroRaw012 KWPhysK2096

/-! ### Selector aliases (definitional) -/
theorem selOf6 (z : Fin 24 → ℝ) : selOf 6 z = z 3 := rfl
theorem selOf7 (z : Fin 24 → ℝ) : selOf 7 z = z 9 := rfl
theorem selOf8 (z : Fin 24 → ℝ) : selOf 8 z = sel_t2 z := rfl

/-- Raw T block = unweighted `Fin 3` double sum of the DEFINED raw matrix on `(t0,t1,t2)`. -/
theorem blkT_as_Q013 (h : ℝ) (z : Fin 24 → ℝ) :
    blkT h z = Q013 (N022 h) ![sel_t0 z, sel_t1 z, sel_t2 z] := by
  simp only [Q013, N022, Fin.sum_univ_three, blkT]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons]
  ring

/-- Pointwise shifted sign: raw T block plus the constant-two Gram mass is the accepted
`Q013 (Mres colT h + 2 G013)` form, hence `≥ 0` for `0<h<1`. -/
theorem blkT_shifted_nonneg (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (z : Fin 24 → ℝ) :
    0 ≤ blkT h z + 2 * (sel_t0 z ^ 2 + sel_t1 z ^ 2 + 2 * sel_t2 z ^ 2) := by
  have hS := familyII_T_nonneg013 h h0 h1 ![sel_t0 z, sel_t1 z, sel_t2 z]
  have hN : ∀ a b : Fin 3, Mres colT h a b = N022 h a b := fun a b =>
    (transport_T h a b).symm.trans (consumer_T022 h h0 h1 a b)
  have g : G013 0 0 = 1 ∧ G013 0 1 = 0 ∧ G013 0 2 = 0 ∧ G013 1 0 = 0 ∧ G013 1 1 = 1 ∧ G013 1 2 = 0
      ∧ G013 2 0 = 0 ∧ G013 2 1 = 0 ∧ G013 2 2 = 2 := by
    first
      | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      | (simp (config := {decide := true}) [G013])
  obtain ⟨g00, g01, g02, g10, g11, g12, g20, g21, g22⟩ := g
  rw [blkT_as_Q013]
  simp only [Q013, Fin.sum_univ_three, hN, g00, g01, g02, g10, g11, g12, g20, g21, g22] at hS ⊢
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons] at hS ⊢
  nlinarith [hS]

/-- Derivative T block of the actual real field in coordinate/selector form. -/
theorem blk029T_u (q : Pair084) (r : ℝ) (h : ℝ) :
    blk029 2 (uMer086 q r) h
      = (1 - h ^ 2) * (deriv (fun t : ℝ => uMer086 q r t 3) h) ^ 2
        + (1 - h ^ 2) * (deriv (fun t : ℝ => uMer086 q r t 9) h) ^ 2
        + 2 * ((1 - h ^ 2) * (deriv (fun t : ℝ => sel_t2 (uMer086 q r t)) h) ^ 2) := by
  rw [blkT_explicit029]
  simp only [dsel029, selOf6, selOf7, selOf8, p096]
  ring

/-- Coordinate package via `combo_package029` with `F = G = uMer086 q r · j` (σ = F). -/
theorem coord_package_u (q : Pair084) (hq : PairCore084 q) (r : ℝ) (hr : 0 < r)
    (hm : Mode084 0 q r) (j : Fin 24) :
    IntegrableOn (fun h => (uMer086 q r h j) ^ 2) (Ioo (0:ℝ) 1) volume ∧
    IntegrableOn (fun h => (1 - h ^ 2) * (deriv (fun t : ℝ => uMer086 q r t j) h) ^ 2)
      (Ioo (0:ℝ) 1) volume ∧
    IntegrableOn (fun h => (1 - h ^ 2) * (deriv (fun t : ℝ => uMer086 q r t j) h
      - uMer086 q r h j / h) ^ 2) (Ioo (0:ℝ) 1) volume := by
  obtain ⟨δ, hpole, C, M, hδ0, hδp, hp1, hC, hM, hall⟩ :=
    KWBounds015.actual_zero_profile_bounds015 q hq r hr hm
  obtain ⟨hFc, hFcol, hFB, hFW, -, -, -⟩ := hall (Sum.inl j)
  have hσ : ∀ h, (fun t : ℝ => uMer086 q r t j) h
      = (1 * KWBounds015.profile015 q r (Sum.inl j) h
        + 1 * KWBounds015.profile015 q r (Sum.inl j) h) / 2 := by
    intro h
    show uMer086 q r h j = (1 * uMer086 q r h j + 1 * uMer086 q r h j) / 2
    ring
  obtain ⟨-, -, -, -, -, hI1, hI2, hI3, -⟩ :=
    KWPiconeSel029.combo_package029 _ _ (fun t : ℝ => uMer086 q r t j) 1 1 δ hpole C M
      (by simp) (by simp) hσ hδ0 hδp hp1 hC hM hFc hFcol hFB hFW hFc hFcol hFB hFW
  exact ⟨hI1, hI2, hI3⟩

/-- **GATE (FII-T, real field).**  Integrated derivative T block plus integrated raw T block
of the actual real meridian field is nonnegative, under exactly the five original binders. -/
theorem gate_FII_T_u (q : Pair084) (hq : PairCore084 q) (r : ℝ) (hr : 0 < r)
    (hm : Mode084 0 q r) :
    0 ≤ (∫ h in Ioo (0:ℝ) 1, blk029 2 (uMer086 q r) h)
        + ∫ h in Ioo (0:ℝ) 1, blkT h (uMer086 q r h) := by
  -- integrabilities
  obtain ⟨hI3sq, hI3d, hI3s⟩ := coord_package_u q hq r hr hm 3
  obtain ⟨hI9sq, hI9d, hI9s⟩ := coord_package_u q hq r hr hm 9
  obtain ⟨-, hIσsq, hIσd, hIσs, -⟩ := KWPiconeSel029.u_t_package029 q hq r hr hm
  have hraw := KWPassageF2031.actual_zero_passage031 q hq r hr hm
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hBLK, -⟩ := hraw
  obtain ⟨-, -, hu, -⟩ := hBLK
  obtain ⟨-, -, hIT, -⟩ := hu
  -- the triple Picone identity (accepted)
  have htr := KWPiconeSel029.u_t_triple029 q hq r hr hm
  -- split the derivative block integral
  have hsplit : (∫ h in Ioo (0:ℝ) 1, blk029 2 (uMer086 q r) h)
      = (∫ h in Ioo (0:ℝ) 1, (1 - h ^ 2) * (deriv (fun t : ℝ => uMer086 q r t 3) h) ^ 2)
        + (∫ h in Ioo (0:ℝ) 1, (1 - h ^ 2) * (deriv (fun t : ℝ => uMer086 q r t 9) h) ^ 2)
        + 2 * ∫ h in Ioo (0:ℝ) 1, (1 - h ^ 2) * (deriv (fun t : ℝ => sel_t2 (uMer086 q r t)) h) ^ 2 := by
    have : (fun h => blk029 2 (uMer086 q r) h)
        = fun h => (1 - h ^ 2) * (deriv (fun t : ℝ => uMer086 q r t 3) h) ^ 2
          + (1 - h ^ 2) * (deriv (fun t : ℝ => uMer086 q r t 9) h) ^ 2
          + 2 * ((1 - h ^ 2) * (deriv (fun t : ℝ => sel_t2 (uMer086 q r t)) h) ^ 2) := by
      funext h; exact blk029T_u q r h
    have hadd : IntegrableOn (fun h => (1 - h ^ 2) * (deriv (fun t : ℝ => uMer086 q r t 3) h) ^ 2
        + (1 - h ^ 2) * (deriv (fun t : ℝ => uMer086 q r t 9) h) ^ 2) (Ioo (0:ℝ) 1) volume :=
      hI3d.add hI9d
    have hσ2 : IntegrableOn (fun h => 2 * ((1 - h ^ 2)
        * (deriv (fun t : ℝ => sel_t2 (uMer086 q r t)) h) ^ 2)) (Ioo (0:ℝ) 1) volume :=
      hIσd.const_mul 2
    rw [this]
    simp only [integral_add hadd hσ2, integral_add hI3d hI9d, integral_const_mul]
  -- shifted integrals are nonnegative
  have hnn : ∀ (F : ℝ → ℝ), 0 ≤ ∫ h in Ioo (0:ℝ) 1, (1 - h ^ 2) * (F h) ^ 2 := by
    intro F
    apply setIntegral_nonneg measurableSet_Ioo
    intro h hh
    have : 0 < 1 - h ^ 2 := by nlinarith [hh.1, hh.2]
    positivity
  have hS3 := hnn (fun h => deriv (fun t : ℝ => uMer086 q r t 3) h - uMer086 q r h 3 / h)
  have hS9 := hnn (fun h => deriv (fun t : ℝ => uMer086 q r t 9) h - uMer086 q r h 9 / h)
  have hSσ := hnn (fun h => deriv (fun t : ℝ => sel_t2 (uMer086 q r t)) h
    - sel_t2 (uMer086 q r h) / h)
  -- raw block plus mass is nonnegative
  have hmass : 0 ≤ (∫ h in Ioo (0:ℝ) 1, blkT h (uMer086 q r h))
      + 2 * ((∫ h in Ioo (0:ℝ) 1, (uMer086 q r h 3) ^ 2)
        + (∫ h in Ioo (0:ℝ) 1, (uMer086 q r h 9) ^ 2)
        + 2 * ∫ h in Ioo (0:ℝ) 1, (sel_t2 (uMer086 q r h)) ^ 2) := by
    have hMσ : IntegrableOn (fun h => 2 * (sel_t2 (uMer086 q r h)) ^ 2) (Ioo (0:ℝ) 1) volume :=
      hIσsq.const_mul 2
    have hM1 : IntegrableOn (fun h => (uMer086 q r h 3) ^ 2 + (uMer086 q r h 9) ^ 2)
        (Ioo (0:ℝ) 1) volume := hI3sq.add hI9sq
    have hM12 : IntegrableOn (fun h => (uMer086 q r h 3) ^ 2 + (uMer086 q r h 9) ^ 2
        + 2 * (sel_t2 (uMer086 q r h)) ^ 2) (Ioo (0:ℝ) 1) volume := hM1.add hMσ
    have hM2 : IntegrableOn (fun h => 2 * ((uMer086 q r h 3) ^ 2 + (uMer086 q r h 9) ^ 2
        + 2 * (sel_t2 (uMer086 q r h)) ^ 2)) (Ioo (0:ℝ) 1) volume := hM12.const_mul 2
    have hcomb : (∫ h in Ioo (0:ℝ) 1, (blkT h (uMer086 q r h)
          + 2 * ((uMer086 q r h 3) ^ 2 + (uMer086 q r h 9) ^ 2 + 2 * (sel_t2 (uMer086 q r h)) ^ 2)))
        = (∫ h in Ioo (0:ℝ) 1, blkT h (uMer086 q r h))
          + 2 * ((∫ h in Ioo (0:ℝ) 1, (uMer086 q r h 3) ^ 2)
            + (∫ h in Ioo (0:ℝ) 1, (uMer086 q r h 9) ^ 2)
            + 2 * ∫ h in Ioo (0:ℝ) 1, (sel_t2 (uMer086 q r h)) ^ 2) := by
      simp only [integral_add hIT hM2, integral_const_mul, integral_add hM1 hMσ,
        integral_add hI3sq hI9sq]
    rw [← hcomb]
    apply setIntegral_nonneg measurableSet_Ioo
    intro h hh
    have := blkT_shifted_nonneg h hh.1 hh.2 (uMer086 q r h)
    simp only [sel_t0, sel_t1] at this
    exact this
  simp only at htr hS3 hS9 hSσ
  linarith [hsplit, htr, hS3, hS9, hSσ, hmass]

end KWZeroEnergyJoin032
