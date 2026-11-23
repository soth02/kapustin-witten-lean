import CapFirst333

set_option autoImplicit false
noncomputable section
open KWStaticKWAlgebra KWOperatorConjugation KWPrincipalSymbol
open KWAlignedAugmentedSource KWA3StaticSlices KWA3OutputL2
open KWA3TransverseSymmetry

namespace KWCapBound333

theorem linearC_zero_smul (A P a b : Fields) (c : ℝ) (i j : Fin 4) :
    linearC A P (c • a) (c • b) 0 i j = c • linearC A P a b 0 i j := by
  simp only [linearC, cov_zero_smul, Pi.smul_apply,
    bracket_smul_left, bracket_smul_right, smul_sub]

theorem linearB_zero_smul (A P a b : Fields) (c : ℝ) (i j : Fin 4) :
    linearB A P (c • a) (c • b) 0 i j = c • linearB A P a b 0 i j := by
  simp only [linearB, cov_zero_smul, Pi.smul_apply,
    bracket_smul_left, smul_sub, smul_add]

theorem hodge_smul (B : Fin 4 → Fin 4 → Vec) (c : ℝ) (i j : Fin 4) :
    hodge (c • B) i j = c • hodge B i j := by
  fin_cases i <;> fin_cases j <;>
    simp [hodge, Pi.smul_apply, smul_neg]

theorem linearQ_zero_smul (A P a b : Fields) (c : ℝ) (i j : Fin 4) :
    linearQ A P (c • a) (c • b) 0 0 i j = c • linearQ A P a b 0 0 i j := by
  have hb : linearB A P (c • a) (c • b) 0 = c • linearB A P a b 0 := by
    funext i j
    exact linearB_zero_smul A P a b c i j
  simp only [linearQ, linearC_zero_smul, hb, hodge_smul, smul_add]

theorem linearG_zero_smul (A P a b : Fields) (c : ℝ) :
    linearG A P (c • a) (c • b) 0 = c • linearG A P a b 0 := by
  simp only [linearG, cov_zero_smul, Pi.smul_apply,
    bracket_smul_left, smul_add, smul_neg]

theorem orderedRows_zero_smul (A P a b : Fields) (c : ℝ) :
    orderedRows A P (c • a) (c • b) 0 0 = c • orderedRows A P a b 0 0 := by
  funext r
  fin_cases r <;> simp [orderedRows, Pi.smul_apply,
    linearQ_zero_smul, linearG_zero_smul, gaugeS_zero_smul]

theorem normalize_smul (v : Value) (c : ℝ) :
    KWA3StaticTimeSplit.normalize (c • v) = c • KWA3StaticTimeSplit.normalize v := by
  funext r
  fin_cases r <;> simp [KWA3StaticTimeSplit.normalize, Pi.smul_apply, smul_neg]

theorem fibre_smul (A P : Fields) (c : ℝ) (u : Value) :
    fibre A P (c • u) = c • fibre A P u := by
  simp only [fibre, connection_smul, higgs_smul, orderedRows_zero_smul, normalize_smul]

/-- The row equality is Vec-valued; only the final projection is real-valued. -/
theorem fibre_smul_row (A P : Fields) (c : ℝ) (u : Value) (r : Fin 8) :
    fibre A P (c • u) r = c • fibre A P u r := congrFun (fibre_smul A P c u) r

theorem fibre_smul_coordinate (A P : Fields) (c : ℝ) (u : Value)
    (r : Fin 8) (k : Fin 3) :
    fibre A P (c • u) r k = c * fibre A P u r k :=
  congrFun (fibre_smul_row A P c u r) k

/-- Small continuous leaf, used before any background substitution. -/
theorem bracket_continuous {X : Type*} [TopologicalSpace X]
    (a b : X → Vec) (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun x => bracket (a x) (b x)) := by
  apply continuous_pi
  intro k
  fin_cases k <;> simp only [bracket, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two] <;>
    exact ((continuous_apply _).comp ha |>.mul ((continuous_apply _).comp hb)).sub
      (((continuous_apply _).comp ha).mul ((continuous_apply _).comp hb))

theorem cov_zero_continuous {X : Type*} [TopologicalSpace X]
    (A a : X → Fields) (hA : Continuous A) (ha : Continuous a) (i j : Fin 4) :
    Continuous (fun x => cov (A x) (a x) 0 i j) := by
  simp only [cov, Pi.zero_apply, zero_add]
  exact bracket_continuous _ _ ((continuous_apply i).comp hA) ((continuous_apply j).comp ha)

theorem linearC_zero_continuous {X : Type*} [TopologicalSpace X]
    (A P a b : X → Fields) (hA : Continuous A) (hP : Continuous P)
    (ha : Continuous a) (hb : Continuous b) (i j : Fin 4) :
    Continuous (fun x => linearC (A x) (P x) (a x) (b x) 0 i j) := by
  exact (((cov_zero_continuous A a hA ha i j).sub (cov_zero_continuous A a hA ha j i)).sub
    (bracket_continuous _ _ ((continuous_apply i).comp hb) ((continuous_apply j).comp hP))).sub
    (bracket_continuous _ _ ((continuous_apply i).comp hP) ((continuous_apply j).comp hb))

theorem linearB_zero_continuous {X : Type*} [TopologicalSpace X]
    (A P a b : X → Fields) (hA : Continuous A) (hP : Continuous P)
    (ha : Continuous a) (hb : Continuous b) (i j : Fin 4) :
    Continuous (fun x => linearB (A x) (P x) (a x) (b x) 0 i j) := by
  exact (((cov_zero_continuous A b hA hb i j).sub (cov_zero_continuous A b hA hb j i)).add
    (bracket_continuous _ _ ((continuous_apply i).comp ha) ((continuous_apply j).comp hP))).sub
    (bracket_continuous _ _ ((continuous_apply j).comp ha) ((continuous_apply i).comp hP))

theorem hodge_continuous {X : Type*} [TopologicalSpace X]
    (B : X → Fin 4 → Fin 4 → Vec) (hB : ∀ i j, Continuous (fun x => B x i j))
    (i j : Fin 4) : Continuous (fun x => hodge (B x) i j) := by
  fin_cases i <;> fin_cases j <;> simp only [hodge, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] <;>
    first | exact continuous_const | exact hB _ _ | exact (hB _ _).neg

theorem linearQ_zero_continuous {X : Type*} [TopologicalSpace X]
    (A P a b : X → Fields) (hA : Continuous A) (hP : Continuous P)
    (ha : Continuous a) (hb : Continuous b) (i j : Fin 4) :
    Continuous (fun x => linearQ (A x) (P x) (a x) (b x) 0 0 i j) :=
  (linearC_zero_continuous A P a b hA hP ha hb i j).add
    (hodge_continuous _ (linearB_zero_continuous A P a b hA hP ha hb) i j)

theorem gaugeS_zero_continuous {X : Type*} [TopologicalSpace X]
    (A P a b : X → Fields) (hA : Continuous A) (hP : Continuous P)
    (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun x => gaugeS (A x) (P x) (a x) (b x) 0) := by
  have hc := cov_zero_continuous A a hA ha
  have hbP (i : Fin 4) := bracket_continuous (fun x => P x i) (fun x => b x i)
    ((continuous_apply i).comp hP) ((continuous_apply i).comp hb)
  exact (((hc 0 0).add (hbP 0)).add ((hc 1 1).add (hbP 1))).add
    ((hc 2 2).add (hbP 2)) |>.add ((hc 3 3).add (hbP 3))

theorem linearG_zero_continuous {X : Type*} [TopologicalSpace X]
    (A P a b : X → Fields) (hA : Continuous A) (hP : Continuous P)
    (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun x => linearG (A x) (P x) (a x) (b x) 0) := by
  have hc := cov_zero_continuous A b hA hb
  have haP (i : Fin 4) := bracket_continuous (fun x => a x i) (fun x => P x i)
    ((continuous_apply i).comp ha) ((continuous_apply i).comp hP)
  exact ((((hc 0 0).add (haP 0)).add ((hc 1 1).add (haP 1))).add
    ((hc 2 2).add (haP 2)) |>.add ((hc 3 3).add (haP 3))).neg

theorem fibre_continuous :
    Continuous (fun p : (Fields × Fields) × Value => fibre p.1.1 p.1.2 p.2) := by
  have hA : Continuous (fun p : (Fields × Fields) × Value => p.1.1) :=
    continuous_fst.comp continuous_fst
  have hP : Continuous (fun p : (Fields × Fields) × Value => p.1.2) :=
    continuous_snd.comp continuous_fst
  have ha : Continuous (fun p : (Fields × Fields) × Value => connectionValue p.2) := by
    apply continuous_pi
    intro i
    exact (continuous_apply (Fin.castAdd 4 i)).comp continuous_snd
  have hb : Continuous (fun p : (Fields × Fields) × Value => higgsValue p.2) := by
    apply continuous_pi
    intro i
    exact (continuous_apply (Fin.natAdd 4 i)).comp continuous_snd
  have hq := linearQ_zero_continuous _ _ _ _ hA hP ha hb
  have hg := linearG_zero_continuous _ _ _ _ hA hP ha hb
  have hs := gaugeS_zero_continuous _ _ _ _ hA hP ha hb
  apply continuous_pi
  intro r
  fin_cases r
  · exact hs
  · exact hq 0 1
  · exact hq 0 2
  · exact hq 0 3
  · exact hg.neg
  · exact hq 2 3
  · exact (hq 1 3).neg
  · exact hq 1 2

end KWCapBound333
