import CAngularOperatorInterface

/-! # Packet 013 helper B: linearity and bound of the frozen coefficient fiber map `bFiber`

Slot-wise linearity of every piece of the frozen `bFiber` (form action, Lie action, derivative/Hardy slot
projections, `tangentialTerm`, `potentialTerm`, `gammaFiber`) and the packaged linear map `bFiberL n`.
Then generic Euclidean slot/norm comparison lemmas and the explicit uniform bound on the sphere.
Nothing here is an `L²` realization; those targets are recorded in the contract. -/

noncomputable section
set_option maxHeartbeats 1600000

namespace KWAngularOperator

open MeasureTheory Set Finset Metric
open KWA3StaticSlices KWA3SliceCore KWPhysPolar KWPhysDeriv KWCSliceJets KWStaticKWAlgebra
open KWAngularCarrier KWValueCarrier KWAngularClosedGraph KWAngularJointAdmission KWRegularityImports

/-! ## 1. Linearity, slot by slot -/

theorem bracket_add_right (φ a b : Fin 3 → ℝ) : bracket φ (a + b) = bracket φ a + bracket φ b := by
  funext k; fin_cases k <;> simp [bracket] <;> ring

theorem bracket_smul_right (φ : Fin 3 → ℝ) (c : ℝ) (a : Fin 3 → ℝ) :
    bracket φ (c • a) = c • bracket φ a := by
  funext k; fin_cases k <;> simp [bracket] <;> ring

theorem formAct_add (M : Fin 8 → Fin 8 → ℝ) (x y : ValueVec) :
    formAct M (x + y) = formAct M x + formAct M y := by
  ext s
  simp only [formAct_apply, PiLp.add_apply, mul_add, Finset.sum_add_distrib]

theorem formAct_smul (M : Fin 8 → Fin 8 → ℝ) (c : ℝ) (x : ValueVec) :
    formAct M (c • x) = c • formAct M x := by
  ext s
  simp only [formAct_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun f _ => by ring)

theorem lieAct_add (φ : Fin 3 → ℝ) (x y : ValueVec) : lieAct φ (x + y) = lieAct φ x + lieAct φ y := by
  ext s
  simp only [lieAct_apply, PiLp.add_apply]
  have h : (fun k => x (s.1, s.2.1, k) + y (s.1, s.2.1, k))
      = (fun k => x (s.1, s.2.1, k)) + (fun k => y (s.1, s.2.1, k)) := rfl
  rw [h, bracket_add_right]; rfl

theorem lieAct_smul (φ : Fin 3 → ℝ) (c : ℝ) (x : ValueVec) : lieAct φ (c • x) = c • lieAct φ x := by
  ext s
  simp only [lieAct_apply, PiLp.smul_apply, smul_eq_mul]
  have h : (fun k => c * x (s.1, s.2.1, k)) = c • (fun k => x (s.1, s.2.1, k)) := rfl
  rw [h, bracket_smul_right]; rfl

theorem derivPart_add (y₁ y₂ : AngularValue) (j : Fin 3) :
    derivPart (y₁ + y₂) j = derivPart y₁ j + derivPart y₂ j := by
  ext s; simp only [derivPart_apply, PiLp.add_apply]

theorem derivPart_smul (c : ℝ) (y : AngularValue) (j : Fin 3) : derivPart (c • y) j = c • derivPart y j := by
  ext s; simp only [derivPart_apply, PiLp.smul_apply]

theorem hardyPart_add (y₁ y₂ : AngularValue) : hardyPart (y₁ + y₂) = hardyPart y₁ + hardyPart y₂ := by
  ext s; simp only [hardyPart_apply, PiLp.add_apply]

theorem hardyPart_smul (c : ℝ) (y : AngularValue) : hardyPart (c • y) = c • hardyPart y := by
  ext s; simp only [hardyPart_apply, PiLp.smul_apply]

theorem gammaFiber_add (n : E3) (x y : ValueVec) : gammaFiber n (x + y) = gammaFiber n x + gammaFiber n y := by
  simp only [gammaFiber, formAct_add, smul_add, Finset.sum_add_distrib]

theorem gammaFiber_smul (n : E3) (c : ℝ) (x : ValueVec) : gammaFiber n (c • x) = c • gammaFiber n x := by
  simp only [gammaFiber, formAct_smul, Finset.smul_sum, smul_comm (n _) c]

theorem tangentialTerm_add (y₁ y₂ : AngularValue) :
    tangentialTerm (y₁ + y₂) = tangentialTerm y₁ + tangentialTerm y₂ := by
  simp only [tangentialTerm, derivPart_add, formAct_add, Finset.sum_add_distrib]

theorem tangentialTerm_smul (c : ℝ) (y : AngularValue) : tangentialTerm (c • y) = c • tangentialTerm y := by
  simp only [tangentialTerm, derivPart_smul, formAct_smul, Finset.smul_sum]

theorem potentialTerm_add (n : E3) (x₁ x₂ : ValueVec) (y₁ y₂ : AngularValue) :
    potentialTerm n (x₁ + x₂) (y₁ + y₂) = potentialTerm n x₁ y₁ + potentialTerm n x₂ y₂ := by
  simp only [potentialTerm, hardyPart_add, lieAct_add, formAct_add, Finset.sum_add_distrib]
  abel

theorem potentialTerm_smul (n : E3) (c : ℝ) (x : ValueVec) (y : AngularValue) :
    potentialTerm n (c • x) (c • y) = c • potentialTerm n x y := by
  simp only [potentialTerm, hardyPart_smul, lieAct_smul, formAct_smul, Finset.smul_sum, smul_add]

/-- **Additivity of the frozen fiber map** in `(x, y)`. -/
theorem bFiber_add (n : E3) (x₁ x₂ : ValueVec) (y₁ y₂ : AngularValue) :
    bFiber n (x₁ + x₂) (y₁ + y₂) = bFiber n x₁ y₁ + bFiber n x₂ y₂ := by
  simp only [bFiber, tangentialTerm_add, potentialTerm_add]
  rw [show tangentialTerm y₁ + tangentialTerm y₂ + (potentialTerm n x₁ y₁ + potentialTerm n x₂ y₂)
      = (tangentialTerm y₁ + potentialTerm n x₁ y₁) + (tangentialTerm y₂ + potentialTerm n x₂ y₂) by abel,
    gammaFiber_add]
  abel

/-- **Homogeneity of the frozen fiber map** in `(x, y)`. -/
theorem bFiber_smul (n : E3) (c : ℝ) (x : ValueVec) (y : AngularValue) :
    bFiber n (c • x) (c • y) = c • bFiber n x y := by
  simp only [bFiber, tangentialTerm_smul, potentialTerm_smul, ← smul_add, gammaFiber_smul, smul_neg, smul_sub]

/-- The frozen fiber map as a linear map on `ValueVec × AngularValue`, for each direction `n`. -/
noncomputable def bFiberL (n : E3) : ValueVec × AngularValue →ₗ[ℝ] ValueVec where
  toFun p := bFiber n p.1 p.2
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add]
    exact bFiber_add n _ _ _ _
  map_smul' c p := by
    simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]
    exact bFiber_smul n c _ _

@[simp] theorem bFiberL_apply (n : E3) (p : ValueVec × AngularValue) : bFiberL n p = bFiber n p.1 p.2 := rfl

/-! ## 2. Generic Euclidean slot/norm comparisons -/

theorem abs_apply_le_norm {ι : Type*} [Fintype ι] (z : EuclideanSpace ℝ ι) (i : ι) : |z i| ≤ ‖z‖ := by
  have := PiLp.norm_apply_le z i
  simpa [Real.norm_eq_abs] using this

/-- A slot bound `|z s| ≤ M` on the 24 slots gives `‖z‖ ≤ 5 M` (since `√24 ≤ 5`). -/
theorem norm_le_of_abs_apply_le (z : ValueVec) {M : ℝ} (hM : 0 ≤ M) (h : ∀ s, |z s| ≤ M) :
    ‖z‖ ≤ 5 * M := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity)]
  have hsum : ∑ s : Slot, ‖z s‖ ^ 2 ≤ ∑ _s : Slot, M ^ 2 :=
    Finset.sum_le_sum (fun s _ => by
      rw [Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h s) 2)
  refine hsum.trans ?_
  rw [Finset.sum_const, Finset.card_univ]
  simp only [Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  nlinarith [sq_nonneg M]

theorem norm_derivPart_le (y : AngularValue) (j : Fin 3) : ‖derivPart y j‖ ≤ 5 * ‖y‖ :=
  norm_le_of_abs_apply_le _ (norm_nonneg _) (fun s => by
    rw [derivPart_apply]; exact abs_apply_le_norm y _)

theorem norm_hardyPart_le (y : AngularValue) : ‖hardyPart y‖ ≤ 5 * ‖y‖ :=
  norm_le_of_abs_apply_le _ (norm_nonneg _) (fun s => by
    rw [hardyPart_apply]; exact abs_apply_le_norm y _)

/-! ## 3. The explicit uniform bound on the sphere -/

/-- A finite sum of slot vectors applies slot-wise. -/
theorem PiLp_sum_apply {ι : Type*} (t : Finset ι) (v : ι → ValueVec) (a : Slot) :
    (∑ i ∈ t, v i) a = ∑ i ∈ t, v i a := by
  classical
  refine Finset.induction_on t ?_ ?_
  · simp [PiLp.zero_apply]
  · intro i t hi ih
    rw [Finset.sum_insert hi, Finset.sum_insert hi, PiLp.add_apply, ih]

/-- Entry sum of a table; every entry is bounded by it. -/
noncomputable def entrySum (M : Fin 8 → Fin 8 → ℝ) : ℝ := ∑ a : Fin 8, ∑ b : Fin 8, |M a b|

theorem entrySum_nonneg (M : Fin 8 → Fin 8 → ℝ) : 0 ≤ entrySum M :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))

theorem abs_entry_le (M : Fin 8 → Fin 8 → ℝ) (a b : Fin 8) : |M a b| ≤ entrySum M := by
  unfold entrySum
  calc |M a b| ≤ ∑ b' : Fin 8, |M a b'| :=
        Finset.single_le_sum (f := fun b' => |M a b'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ b)
    _ ≤ ∑ a' : Fin 8, ∑ b' : Fin 8, |M a' b'| :=
        Finset.single_le_sum (f := fun a' => ∑ b' : Fin 8, |M a' b'|)
          (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Finset.mem_univ a)

theorem abs_formAct_apply_le (M : Fin 8 → Fin 8 → ℝ) (x : ValueVec) (s : Slot) :
    |formAct M x s| ≤ 8 * entrySum M * ‖x‖ := by
  rw [formAct_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ f : FormSlot, |M (formIdx (s.1, s.2.1)) (formIdx f) * x (f.1, f.2, s.2.2)|
      ≤ ∑ _f : FormSlot, entrySum M * ‖x‖ := Finset.sum_le_sum (fun f _ => by
        rw [abs_mul]
        exact mul_le_mul (abs_entry_le M _ _) (abs_apply_le_norm x _) (abs_nonneg _) (entrySum_nonneg M))
    _ = 8 * entrySum M * ‖x‖ := by
        rw [Finset.sum_const, Finset.card_univ]
        simp only [Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

theorem abs_bracket_apply_le {φ w : Fin 3 → ℝ} {P W : ℝ} (hP0 : 0 ≤ P) (hW0 : 0 ≤ W)
    (hP : ∀ i, |φ i| ≤ P) (hW : ∀ i, |w i| ≤ W) (k : Fin 3) : |bracket φ w k| ≤ 2 * (P * W) := by
  have key : ∀ i j i' j' : Fin 3, |φ i * w j - φ i' * w j'| ≤ 2 * (P * W) := by
    intro i j i' j'
    calc |φ i * w j - φ i' * w j'| = |φ i * w j + -(φ i' * w j')| := by rw [sub_eq_add_neg]
      _ ≤ |φ i * w j| + |-(φ i' * w j')| := abs_add _ _
      _ = |φ i| * |w j| + |φ i'| * |w j'| := by rw [abs_neg, abs_mul, abs_mul]
      _ ≤ P * W + P * W := add_le_add (mul_le_mul (hP i) (hW j) (abs_nonneg _) hP0)
            (mul_le_mul (hP i') (hW j') (abs_nonneg _) hP0)
      _ = 2 * (P * W) := by ring
  fin_cases k <;> simp only [bracket] <;> simp <;> exact key _ _ _ _

theorem abs_lieAct_apply_le {φ : Fin 3 → ℝ} (hP : ∀ i, |φ i| ≤ 1) (x : ValueVec) (s : Slot) :
    |lieAct φ x s| ≤ 2 * (1 * ‖x‖) := by
  rw [lieAct_apply]
  exact abs_bracket_apply_le zero_le_one (norm_nonneg _) hP (fun i => abs_apply_le_norm x _) _

theorem norm_lieAct_le {φ : Fin 3 → ℝ} (hP : ∀ i, |φ i| ≤ 1) (x : ValueVec) : ‖lieAct φ x‖ ≤ 10 * ‖x‖ :=
  (norm_le_of_abs_apply_le _ (by positivity) (abs_lieAct_apply_le hP x)).trans (le_of_eq (by ring))

theorem sphere_abs_coord_le_one (u : sphere (0 : E3) 1) (j : Fin 3) : |(u : E3) j| ≤ 1 := by
  have h := abs_apply_le_norm (u : E3) j
  rwa [mem_sphere_zero_iff_norm.mp u.2] at h

theorem seedA_abs_le {n : E3} (hn : ∀ j, |n j| ≤ 1) (i : Fin 4) (k : Fin 3) : |seedA n i k| ≤ 1 := by
  fin_cases i <;> fin_cases k <;> simp [seedA] <;> exact hn _

theorem seedPhiReg_abs_le {n : E3} (hn : ∀ j, |n j| ≤ 1) (i : Fin 4) (k : Fin 3) : |seedPhiReg n i k| ≤ 1 := by
  fin_cases i <;> fin_cases k <;> simp [seedPhiReg] <;> exact hn _

theorem seedPhiSing_abs_le {n : E3} (hn : ∀ j, |n j| ≤ 1) (i : Fin 4) (k : Fin 3) : |seedPhiSing n i k| ≤ 1 := by
  fin_cases i <;> fin_cases k <;> simp [seedPhiSing] <;> exact hn _

/-- `cK = Σ_j 8·entrySum (K j)`, `cN = Σ_i 8·entrySum (N i)`: explicit finite constants of the frozen tables. -/
noncomputable def cK : ℝ := ∑ j : Fin 3, 8 * entrySum (K j)
noncomputable def cN : ℝ := ∑ i : Fin 4, 8 * entrySum (N i)

theorem cK_nonneg : 0 ≤ cK := Finset.sum_nonneg (fun j _ => mul_nonneg (by norm_num) (entrySum_nonneg _))
theorem cN_nonneg : 0 ≤ cN := Finset.sum_nonneg (fun i _ => mul_nonneg (by norm_num) (entrySum_nonneg _))

theorem abs_gammaFiber_apply_le {n : E3} (hn : ∀ j, |n j| ≤ 1) (z : ValueVec) (s : Slot) :
    |gammaFiber n z s| ≤ cK * ‖z‖ := by
  rw [gammaFiber, PiLp_sum_apply, cK, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
  rw [PiLp.smul_apply, smul_eq_mul, abs_mul]
  calc |n j| * |formAct (K j) z s| ≤ 1 * (8 * entrySum (K j) * ‖z‖) :=
        mul_le_mul (hn j) (abs_formAct_apply_le _ _ _) (abs_nonneg _) zero_le_one
    _ = 8 * entrySum (K j) * ‖z‖ := one_mul _

theorem abs_tangentialTerm_apply_le (y : AngularValue) (s : Slot) :
    |tangentialTerm y s| ≤ cK * (5 * ‖y‖) := by
  rw [tangentialTerm, PiLp_sum_apply, cK, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
  exact (abs_formAct_apply_le _ _ _).trans
    (mul_le_mul_of_nonneg_left (norm_derivPart_le y j) (mul_nonneg (by norm_num) (entrySum_nonneg _)))

theorem abs_potentialTerm_apply_le {n : E3} (hn : ∀ j, |n j| ≤ 1) (x : ValueVec) (y : AngularValue) (s : Slot) :
    |potentialTerm n x y s| ≤ cK * (10 * ‖x‖) + cN * (10 * ‖x‖) + cN * (10 * (5 * ‖y‖)) := by
  rw [potentialTerm, PiLp.add_apply, PiLp.add_apply, PiLp_sum_apply, PiLp_sum_apply, PiLp_sum_apply,
    cK, cN, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine (abs_add _ _).trans (add_le_add ((abs_add _ _).trans (add_le_add ?_ ?_)) ?_)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
    exact (abs_formAct_apply_le _ _ _).trans (mul_le_mul_of_nonneg_left
      (norm_lieAct_le (seedA_abs_le hn (spatialConnectionIndex j)) x) (mul_nonneg (by norm_num) (entrySum_nonneg _)))
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
    exact (abs_formAct_apply_le _ _ _).trans (mul_le_mul_of_nonneg_left
      (norm_lieAct_le (seedPhiReg_abs_le hn i) x) (mul_nonneg (by norm_num) (entrySum_nonneg _)))
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
    refine (abs_formAct_apply_le _ _ _).trans (mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (by norm_num) (entrySum_nonneg _)))
    exact (norm_lieAct_le (seedPhiSing_abs_le hn i) _).trans
      (mul_le_mul_of_nonneg_left (norm_hardyPart_le y) (by norm_num))

theorem abs_bFiber_apply_le {n : E3} (hn : ∀ j, |n j| ≤ 1) (x : ValueVec) (y : AngularValue) (s : Slot) :
    |bFiber n x y s| ≤ cK * ‖tangentialTerm y + potentialTerm n x y‖ + ‖x‖ := by
  rw [bFiber, PiLp.sub_apply, PiLp.neg_apply, sub_eq_add_neg]
  refine (abs_add _ _).trans (add_le_add ?_ ?_)
  · rw [abs_neg]; exact abs_gammaFiber_apply_le hn _ s
  · rw [abs_neg]; exact abs_apply_le_norm x s

/-- The explicit constant: `C = 5 * (cK * (75 * cK + 300 * cN) + 1)`. -/
noncomputable def bBound : ℝ := 5 * (cK * (75 * cK + 300 * cN) + 1)

theorem bBound_nonneg : 0 ≤ bBound := by
  unfold bBound; have := cK_nonneg; have := cN_nonneg; positivity

/-- **Explicit uniform bound of the frozen fiber map on the whole sphere** (direction: `B` bounded by the
value and angular slots; this is the opposite direction to `AngularGraphBound`). -/
theorem bFiber_bound_explicit (u : sphere (0 : E3) 1) (x : ValueVec) (y : AngularValue) :
    ‖bFiber (u : E3) x y‖ ≤ bBound * (‖x‖ + ‖y‖) := by
  have hn : ∀ j, |(u : E3) j| ≤ 1 := sphere_abs_coord_le_one u
  have hK := cK_nonneg; have hN := cN_nonneg
  have hX := norm_nonneg x; have hY := norm_nonneg y
  have hT : ‖tangentialTerm y‖ ≤ 5 * (cK * (5 * ‖y‖)) :=
    norm_le_of_abs_apply_le _ (by positivity) (abs_tangentialTerm_apply_le y)
  have hV : ‖potentialTerm (u : E3) x y‖ ≤ 5 * (cK * (10 * ‖x‖) + cN * (10 * ‖x‖) + cN * (10 * (5 * ‖y‖))) :=
    norm_le_of_abs_apply_le _ (by positivity) (abs_potentialTerm_apply_le hn x y)
  have hTV := (norm_add_le (tangentialTerm y) (potentialTerm (u : E3) x y)).trans (add_le_add hT hV)
  have hslot : ∀ s, |bFiber (u : E3) x y s| ≤ (cK * (75 * cK + 300 * cN) + 1) * (‖x‖ + ‖y‖) := by
    intro s
    refine (abs_bFiber_apply_le hn x y s).trans ?_
    have h1 := mul_le_mul_of_nonneg_left hTV hK
    nlinarith [mul_nonneg (mul_nonneg hK hK) hX, mul_nonneg (mul_nonneg hK hK) hY,
      mul_nonneg (mul_nonneg hK hN) hX, mul_nonneg (mul_nonneg hK hN) hY]
  have := norm_le_of_abs_apply_le _ (by positivity) hslot
  unfold bBound; linarith

theorem bFiber_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : sphere (0 : E3) 1) (x : ValueVec) (y : AngularValue),
    ‖bFiber (u : E3) x y‖ ≤ C * (‖x‖ + ‖y‖) :=
  ⟨bBound, bBound_nonneg, bFiber_bound_explicit⟩

/-! ## 4. Measurability and `L²` membership of the composed fiber map -/

theorem bracket_eq_cyclic (φ w : Fin 3 → ℝ) (k : Fin 3) :
    bracket φ w k = φ (k + 1) * w (k + 2) - φ (k + 2) * w (k + 1) := by
  fin_cases k <;> simp [bracket]

/-- Direction-only section of the accepted joint coordinate measurability. -/
theorem coord_measurable_dir (i : Fin 3) : Measurable (fun u : sphere (0 : E3) 1 => (u : E3) i) :=
  ((KWCReview008Completion.sphere_coord_measurable i).comp measurable_prodMk_left : Measurable
    (fun u : sphere (0 : E3) 1 => (((0 : ℝ), u).2 : E3) i))

theorem measurable_slot {F : sphere (0 : E3) 1 → ValueVec} (hF : Measurable F) (s : Slot) :
    Measurable (fun u : sphere (0 : E3) 1 => F u s) :=
  (measurable_pi_apply s).comp ((EuclideanSpace.measurableEquiv Slot).measurable.comp hF)

theorem measurable_aslot {F : sphere (0 : E3) 1 → AngularValue} (hF : Measurable F) (i : (Slot × Fin 3) ⊕ Slot) :
    Measurable (fun u : sphere (0 : E3) 1 => F u i) :=
  (measurable_pi_apply i).comp ((EuclideanSpace.measurableEquiv _).measurable.comp hF)

theorem measurable_of_slots {F : sphere (0 : E3) 1 → ValueVec} (h : ∀ s, Measurable (fun u : sphere (0 : E3) 1 => F u s)) :
    Measurable F :=
  (EuclideanSpace.measurableEquiv Slot).symm.measurable.comp (measurable_pi_lambda _ h)

theorem measurable_formAct (M : Fin 8 → Fin 8 → ℝ) {F : sphere (0 : E3) 1 → ValueVec} (hF : Measurable F) :
    Measurable (fun u : sphere (0 : E3) 1 => formAct M (F u)) :=
  measurable_of_slots (fun s => by
    simp only [formAct_apply]
    exact Finset.measurable_sum _ (fun f _ => measurable_const.mul (measurable_slot hF _)))

theorem measurable_lieAct {φ : sphere (0 : E3) 1 → Fin 3 → ℝ} (hφ : ∀ k, Measurable (fun u : sphere (0 : E3) 1 => φ u k))
    {F : sphere (0 : E3) 1 → ValueVec} (hF : Measurable F) :
    Measurable (fun u : sphere (0 : E3) 1 => lieAct (φ u) (F u)) :=
  measurable_of_slots (fun s => by
    simp only [lieAct_apply, bracket_eq_cyclic]
    exact ((hφ _).mul (measurable_slot hF _)).sub ((hφ _).mul (measurable_slot hF _)))

theorem measurable_vsum {ι : Type*} (t : Finset ι) {V : ι → sphere (0 : E3) 1 → ValueVec}
    (h : ∀ i, Measurable (V i)) : Measurable (fun u : sphere (0 : E3) 1 => ∑ i ∈ t, V i u) :=
  measurable_of_slots (fun s => by
    simp only [PiLp_sum_apply]
    exact Finset.measurable_sum _ (fun i _ => measurable_slot (h i) s))

theorem measurable_vadd {F G : sphere (0 : E3) 1 → ValueVec} (hF : Measurable F) (hG : Measurable G) :
    Measurable (fun u : sphere (0 : E3) 1 => F u + G u) :=
  measurable_of_slots (fun s => by
    simp only [PiLp.add_apply]
    exact (measurable_slot hF s).add (measurable_slot hG s))

theorem measurable_derivPart {G : sphere (0 : E3) 1 → AngularValue} (hG : Measurable G) (j : Fin 3) :
    Measurable (fun u : sphere (0 : E3) 1 => derivPart (G u) j) :=
  measurable_of_slots (fun s => by simp only [derivPart_apply]; exact measurable_aslot hG _)

theorem measurable_hardyPart {G : sphere (0 : E3) 1 → AngularValue} (hG : Measurable G) :
    Measurable (fun u : sphere (0 : E3) 1 => hardyPart (G u)) :=
  measurable_of_slots (fun s => by simp only [hardyPart_apply]; exact measurable_aslot hG _)

theorem measurable_seedA (i : Fin 4) (k : Fin 3) : Measurable (fun u : sphere (0 : E3) 1 => seedA (u : E3) i k) := by
  fin_cases i <;> fin_cases k <;> simp [seedA] <;>
    first | exact measurable_const | exact coord_measurable_dir _ | exact (coord_measurable_dir _).neg

theorem measurable_seedPhiReg (i : Fin 4) (k : Fin 3) :
    Measurable (fun u : sphere (0 : E3) 1 => seedPhiReg (u : E3) i k) := by
  fin_cases i <;> fin_cases k <;> simp [seedPhiReg] <;>
    first | exact measurable_const | exact coord_measurable_dir _ | exact (coord_measurable_dir _).neg

theorem measurable_seedPhiSing (i : Fin 4) (k : Fin 3) :
    Measurable (fun u : sphere (0 : E3) 1 => seedPhiSing (u : E3) i k) := by
  fin_cases i <;> fin_cases k <;> simp [seedPhiSing] <;>
    first | exact measurable_const | exact coord_measurable_dir _ | exact (coord_measurable_dir _).neg

theorem measurable_gammaFiber {F : sphere (0 : E3) 1 → ValueVec} (hF : Measurable F) :
    Measurable (fun u : sphere (0 : E3) 1 => gammaFiber (u : E3) (F u)) :=
  measurable_of_slots (fun s => by
    simp only [gammaFiber, PiLp_sum_apply, PiLp.smul_apply, smul_eq_mul]
    exact Finset.measurable_sum _ (fun j _ =>
      (coord_measurable_dir j).mul (measurable_slot (measurable_formAct (K j) hF) s)))

theorem measurable_tangentialTerm {G : sphere (0 : E3) 1 → AngularValue} (hG : Measurable G) :
    Measurable (fun u : sphere (0 : E3) 1 => tangentialTerm (G u)) :=
  measurable_vsum _ (fun j => measurable_formAct (K j) (measurable_derivPart hG j))

theorem measurable_potentialTerm {F : sphere (0 : E3) 1 → ValueVec} (hF : Measurable F)
    {G : sphere (0 : E3) 1 → AngularValue} (hG : Measurable G) :
    Measurable (fun u : sphere (0 : E3) 1 => potentialTerm (u : E3) (F u) (G u)) := by
  unfold potentialTerm
  refine measurable_vadd (measurable_vadd ?_ ?_) ?_
  · exact measurable_vsum _ (fun j => measurable_formAct (K j) (measurable_lieAct (measurable_seedA (spatialConnectionIndex j)) hF))
  · exact measurable_vsum _ (fun i => measurable_formAct (N i) (measurable_lieAct (measurable_seedPhiReg i) hF))
  · exact measurable_vsum _ (fun i => measurable_formAct (N i)
      (measurable_lieAct (measurable_seedPhiSing i) (measurable_hardyPart hG)))

/-- **Measurability of the composed fiber map** for measurable value/angular profiles. -/
theorem measurable_bFiber {F : sphere (0 : E3) 1 → ValueVec} (hF : Measurable F)
    {G : sphere (0 : E3) 1 → AngularValue} (hG : Measurable G) :
    Measurable (fun u : sphere (0 : E3) 1 => bFiber (u : E3) (F u) (G u)) :=
  measurable_of_slots (fun s => by
    simp only [bFiber, PiLp.sub_apply, PiLp.neg_apply]
    exact (measurable_slot (measurable_gammaFiber
      (measurable_vadd (measurable_tangentialTerm hG) (measurable_potentialTerm hF hG))) s).neg.sub
      (measurable_slot hF s))

theorem bFiber_aestronglyMeasurable (f : ValueL2) (g : AngularL2) :
    AEStronglyMeasurable (fun u : sphere (0 : E3) 1 => bFiber (u : E3) (f u) (g u)) σplus :=
  (measurable_bFiber (Lp.stronglyMeasurable f).measurable (Lp.stronglyMeasurable g).measurable).aestronglyMeasurable

/-- **`L²` membership of the composed fiber map**, from the explicit uniform bound. -/
theorem bFiber_memLp (f : ValueL2) (g : AngularL2) :
    MemLp (fun u : sphere (0 : E3) 1 => bFiber (u : E3) (f u) (g u)) 2 σplus := by
  have hdom : MemLp (fun u : sphere (0 : E3) 1 => bBound * (‖f u‖ + ‖g u‖)) 2 σplus :=
    ((Lp.memLp f).norm.add (Lp.memLp g).norm).const_mul bBound
  refine MemLp.of_le hdom (bFiber_aestronglyMeasurable f g) (Filter.Eventually.of_forall (fun u : sphere (0 : E3) 1 => ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg bBound_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)))]
  exact bFiber_bound_explicit u (f u) (g u)

end KWAngularOperator

#print axioms KWAngularOperator.measurable_bFiber
#print axioms KWAngularOperator.bFiber_memLp

#print axioms KWAngularOperator.bFiber_bound
#print axioms KWAngularOperator.bFiber_bound_explicit

#print axioms KWAngularOperator.bFiber_add
#print axioms KWAngularOperator.bFiber_smul
#print axioms KWAngularOperator.bFiberL
#print axioms KWAngularOperator.norm_le_of_abs_apply_le
