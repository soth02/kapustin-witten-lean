import TransposeTest1562
import AngularOperator718
import Mathlib.Analysis.Matrix
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff BigOperators
namespace Input1ActualSmooth1565
open KWKerRealSourceBindCore717 KWKerRealRadialBind718 RegularDistribution1545 TransposeTest1562
abbrev M := Matrix I I ℝ
noncomputable def idM : M := 1
noncomputable def coordVec (c : Fin 3 → ℝ) : Space :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm c
noncomputable def unitV (j : I) : V := EuclideanSpace.single j 1
noncomputable def mat (T : V → V) : M := fun i j => T (unitV j) i
noncomputable def frameM (e : ℝ) (q : Space) : M := mat (frame e q)
noncomputable def adM (q : Space) : M := mat (diagonalAd q)
noncomputable def G (j : Fin 3) : M := ![mat gamma1, mat gamma2, idM] j
noncomputable def rhoM (j : Fin 3) : M := ![mat rho1, mat rho2, mat rho3] j
noncomputable def P (q : Space) (j : Fin 3) : Space := sigma j - q j • q
noncomputable def R (q : Space) : M := frameM (-1) q
noncomputable def S (q : Space) (j : Fin 3) : M := frameM (-1) (P q j)
noncomputable def den (q : Space) : ℝ := 1 + q 2 ^ 2 / 3
noncomputable def conn (q : Space) (j : Fin 3) : Space :=
  ((q 0 * (if j = 1 then 1 else 0) -
    q 1 * (if j = 0 then 1 else 0)) / den q) • sigma 2
noncomputable def higgsNum (q : Space) (j : Fin 3) : Space :=
  ![-(q 0 ^ 2 - q 1 ^ 2) • sigma 0 - (2*q 0*q 1) • sigma 1,
    (2*q 0*q 1) • sigma 0 - (q 0 ^ 2 - q 1 ^ 2) • sigma 1,
    -(q 0 ^ 2 + q 1 ^ 2 + 4*q 2 ^ 2) • sigma 2] j
noncomputable def higgs (q : Space) (j : Fin 3) : Space := (2 * den q)⁻¹ • higgsNum q j
noncomputable def C (q : Space) (j : Fin 3) : M := frameM 1 (P q j) * R q
noncomputable def A (q : Space) : M :=
  (∑ j : Fin 3, G j * (S q j + adM (conn q j) * R q)) +
  (q 2)⁻¹ • (∑ j : Fin 3, rhoM j * adM (higgs q j) * R q)

-- Entrywise ambient derivative, used only tangent to the unit sphere.
-- Ambient extensions C,A above are explicit; their normal derivatives are
-- never used to define a sphere derivative. Upper is contained in {q 2 ≠ 0}.
noncomputable def tangentDiff (F : Space → M) (q : Space) (i : Fin 3) : M :=
  fun r s => fderiv ℝ (fun y => F y r s) q (P q i)
noncomputable def K (q : Space) (i j : Fin 3) : M := tangentDiff (fun y => C y j) q i
noncomputable def L (q : Space) (i : Fin 3) : M := tangentDiff A q i
noncomputable def J (q : Space) (l : Fin 3) : M :=
  (1/4 : ℝ) • (∑ i : Fin 3, ∑ j : Fin 3,
    (q i * (if j = l then 1 else 0) - q j * (if i = l then 1 else 0)) •
      (C q i * C q j - C q j * C q i))
noncomputable def Bfirst (q : Space) (j : Fin 3) : M :=
  (∑ i : Fin 3, C q i * K q i j) + C q j * A q + A q * C q j + J q j
noncomputable def Bzero (q : Space) : M := (∑ i : Fin 3, C q i * L q i) + A q * A q

-- Total formulas outside B are conventions only. No smoothness there asserted.
noncomputable def height (z : E) : ℝ := Real.sqrt (1 - z 0 ^ 2 - z 1 ^ 2)
noncomputable def graphVec (z : E) : Space := coordVec ![z 0, z 1, height z]
noncomputable def v (z : E) (j : Fin 3) (b : Fin 2) : ℝ :=
  ![![(1-z 0^2), -z 0*z 1], ![-z 0*z 1, (1-z 1^2)],
    ![-height z*z 0, -height z*z 1]] j b
noncomputable def H (z : E) (j : Fin 3) : M := (Bfirst (graphVec z) j).transpose
noncomputable def Z (z : E) : M := (Bzero (graphVec z)).transpose
noncomputable def dH (b : Fin 2) (z : E) (j : Fin 3) : M :=
  fun r s => fderiv ℝ (fun y => H y j r s) z (basis b)
noncomputable def realCoeff (lambda : ℝ) (k : Fin 6) (z : E) : M :=
  ![-(∑ j : Fin 3, ∑ b : Fin 2, v z j b • dH b z j) +
      (∑ j : Fin 3, (2 * graphVec z j) • H z j) + Z z - (lambda^2) • idM,
    (2*z 0) • idM - ∑ j : Fin 3, v z j 0 • H z j,
    (2*z 1) • idM - ∑ j : Fin 3, v z j 1 • H z j,
    -(1-z 0^2) • idM, (2*z 0*z 1) • idM, -(1-z 1^2) • idM] k
noncomputable def actualCoeff (lambda : ℝ) : Coefficients :=
  fun k z r s => (realCoeff lambda k z r s : ℂ)


-- Smoothness is entrywise; no matrix norm convention is introduced.
def U : Set Space := {q | 0 < q 2}
def MSmooth (F : Space → M) : Prop := ∀ r s, ContDiffOn ℝ ∞ (fun q => F q r s) U

theorem U_open : IsOpen U := isOpen_lt continuous_const (EuclideanSpace.proj 2).continuous

theorem coordinate_smooth (i : Fin 3) : ContDiff ℝ ∞ (fun q : Space => q i) :=
  (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff

theorem den_ge_one (q : Space) : 1 ≤ den q := by
  dsimp [den]; linarith [sq_nonneg (q 2)]

theorem den_ne_zero (q : Space) : den q ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (den_ge_one q))

theorem P_smooth (j : Fin 3) : ContDiff ℝ ∞ (fun q => P q j) :=
  contDiff_const.sub ((coordinate_smooth j).smul contDiff_id)

theorem frameM_smooth (e : ℝ) {F : Space → Space} (hF : ContDiff ℝ ∞ F) :
    MSmooth (fun q => frameM e (F q)) := by
  intro r s
  unfold frameM mat frame
  change ContDiffOn ℝ ∞ (fun q => F q 2 * unitV s r +
    (e * F q 0) * gamma1 (unitV s) r + (e * F q 1) * gamma2 (unitV s) r) U
  exact (((coordinate_smooth 2).comp hF).mul contDiff_const |>.add
    ((contDiff_const.mul ((coordinate_smooth 0).comp hF)).mul contDiff_const) |>.add
    ((contDiff_const.mul ((coordinate_smooth 1).comp hF)).mul contDiff_const)).contDiffOn

theorem MSmooth.add {F H : Space → M} (hf : MSmooth F) (hh : MSmooth H) :
    MSmooth (fun q => F q + H q) := fun r s => (hf r s).add (hh r s)
theorem MSmooth.mul {F H : Space → M} (hf : MSmooth F) (hh : MSmooth H) :
    MSmooth (fun q => F q * H q) := by
  intro r s
  simpa only [Matrix.mul_apply] using (ContDiffOn.sum (s := Finset.univ) (fun k _ => (hf r k).mul (hh k s)))
theorem MSmooth.smul {c : Space → ℝ} {F : Space → M}
    (hc : ContDiffOn ℝ ∞ c U) (hf : MSmooth F) :
    MSmooth (fun q => c q • F q) := fun r s => hc.mul (hf r s)
theorem MSmooth.sum {T : Type*} [Fintype T] {F : T → Space → M}
    (hf : ∀ t, MSmooth (F t)) : MSmooth (fun q => ∑ t, F t q) := by
  intro r s
  simpa only [Matrix.sum_apply] using ContDiffOn.sum (s := Finset.univ) (fun t _ => hf t r s)
theorem MSmooth.const (m : M) : MSmooth (fun _ => m) := fun _ _ => contDiffOn_const

theorem adM_smooth {F : Space → Space} (hF : ContDiffOn ℝ ∞ F U) :
    MSmooth (fun q => adM (F q)) := by
  intro r s
  have hc' (j : Fin 3) : ContDiffOn ℝ ∞ (fun q => F q j) U :=
    ((coordinate_smooth j).comp_contDiffOn hF)
  rcases r with ⟨r,i⟩
  fin_cases i <;> dsimp [adM, mat, diagonalAd, taubesBracket] <;>
    exact contDiffOn_const.mul ((hc' _).mul contDiffOn_const |>.sub ((hc' _).mul contDiffOn_const))

theorem conn_smooth (j : Fin 3) : ContDiffOn ℝ ∞ (fun q => conn q j) U := by
  have hd : ContDiffOn ℝ ∞ den U := by
    exact contDiffOn_const.add (((coordinate_smooth 2).contDiffOn.pow 2).div_const 3)
  exact (((coordinate_smooth 0).contDiffOn.mul contDiffOn_const).sub
    ((coordinate_smooth 1).contDiffOn.mul contDiffOn_const) |>.div hd
      (fun q _ => den_ne_zero q)).smul contDiffOn_const

theorem higgsNum_smooth (j : Fin 3) : ContDiff ℝ ∞ (fun q => higgsNum q j) := by
  have h0 := coordinate_smooth 0
  have h1 := coordinate_smooth 1
  have h2 := coordinate_smooth 2
  fin_cases j <;> dsimp [higgsNum]
  · exact (((h0.pow 2).sub (h1.pow 2)).neg.smul contDiff_const).sub
      (((contDiff_const.mul h0).mul h1).smul contDiff_const)
  · exact (((contDiff_const.mul h0).mul h1).smul contDiff_const).sub
      (((h0.pow 2).sub (h1.pow 2)).smul contDiff_const)
  · exact ((((h0.pow 2).add (h1.pow 2)).add (contDiff_const.mul (h2.pow 2))).neg.smul contDiff_const)

theorem higgs_smooth (j : Fin 3) : ContDiffOn ℝ ∞ (fun q => higgs q j) U := by
  have hd : ContDiffOn ℝ ∞ (fun q => 2 * den q) U := by
    exact contDiffOn_const.mul (contDiffOn_const.add (((coordinate_smooth 2).contDiffOn.pow 2).div_const 3))
  exact (hd.inv (fun q _ => mul_ne_zero (by norm_num) (den_ne_zero q))).smul
    (higgsNum_smooth j).contDiffOn

theorem C_smooth (j : Fin 3) : MSmooth (fun q => C q j) :=
  (frameM_smooth 1 (P_smooth j)).mul (frameM_smooth (-1) contDiff_id)

theorem A_smooth : MSmooth A := by
  unfold A
  apply MSmooth.add
  · exact MSmooth.sum (fun j => (MSmooth.const (G j)).mul
      ((frameM_smooth (-1) (P_smooth j)).add
        ((adM_smooth (conn_smooth j)).mul (frameM_smooth (-1) contDiff_id))))
  · exact MSmooth.smul ((coordinate_smooth 2).contDiffOn.inv (fun q hq => ne_of_gt hq))
      (MSmooth.sum (fun j => ((MSmooth.const (rhoM j)).mul
        (adM_smooth (higgs_smooth j))).mul (frameM_smooth (-1) contDiff_id)))

theorem tangentDiff_smooth {F : Space → M} (hf : MSmooth F) (i : Fin 3) :
    MSmooth (fun q => tangentDiff F q i) := by
  intro r s q hq
  exact (((hf r s).contDiffAt (U_open.mem_nhds hq)).fderiv_right (by simp)).clm_apply
    (P_smooth i).contDiffAt |>.contDiffWithinAt

theorem K_smooth (i j : Fin 3) : MSmooth (fun q => K q i j) :=
  tangentDiff_smooth (C_smooth j) i
theorem L_smooth (i : Fin 3) : MSmooth (fun q => L q i) :=
  tangentDiff_smooth A_smooth i

theorem J_smooth (l : Fin 3) : MSmooth (fun q => J q l) := by
  unfold J
  apply MSmooth.smul contDiffOn_const
  apply MSmooth.sum; intro i
  apply MSmooth.sum; intro j
  intro r s
  exact (((coordinate_smooth i).contDiffOn.mul contDiffOn_const).sub
    ((coordinate_smooth j).contDiffOn.mul contDiffOn_const)).mul
    (((C_smooth i).mul (C_smooth j) r s).sub ((C_smooth j).mul (C_smooth i) r s))

theorem Bfirst_smooth (j : Fin 3) : MSmooth (fun q => Bfirst q j) :=
  ((MSmooth.sum (fun i => (C_smooth i).mul (K_smooth i j))).add
    ((C_smooth j).mul A_smooth) |>.add (A_smooth.mul (C_smooth j))).add (J_smooth j)
theorem Bzero_smooth : MSmooth Bzero :=
  (MSmooth.sum (fun i => (C_smooth i).mul (L_smooth i))).add (A_smooth.mul A_smooth)
theorem disk_coordinate_smooth (i : Fin 2) : ContDiff ℝ ∞ (fun z : E => z i) :=
  (EuclideanSpace.proj i : E →L[ℝ] ℝ).contDiff

theorem disk_rad_positive (z : E) (hz : z ∈ B) : 0 < 1-z 0^2-z 1^2 := by
  have hb : z ∈ Metric.ball (0 : E) 1 := by simpa [B, Metric.mem_ball, dist_zero_right] using hz
  rw [EuclideanSpace.ball_zero_eq 1 (by norm_num)] at hb
  simp only [mem_setOf_eq, Fin.sum_univ_two, one_pow] at hb
  linarith

theorem height_positive (z : E) (hz : z ∈ B) : 0 < height z :=
  Real.sqrt_pos.2 (disk_rad_positive z hz)

theorem height_smooth : ContDiffOn ℝ ∞ height B :=
  (contDiffOn_const.sub ((disk_coordinate_smooth 0).contDiffOn.pow 2) |>.sub
    ((disk_coordinate_smooth 1).contDiffOn.pow 2)).sqrt
      (fun z hz => ne_of_gt (disk_rad_positive z hz))

theorem graphVec_smooth : ContDiffOn ℝ ∞ graphVec B := by
  apply (contDiffOn_piLp _).2
  intro i
  fin_cases i
  · exact (disk_coordinate_smooth 0).contDiffOn
  · exact (disk_coordinate_smooth 1).contDiffOn
  · exact height_smooth

theorem graphVec_maps : MapsTo graphVec B U := fun z hz => height_positive z hz

theorem H_entry_smooth (j : Fin 3) (r s : I) : ContDiffOn ℝ ∞ (fun z => H z j r s) B :=
  (Bfirst_smooth j s r).comp graphVec_smooth graphVec_maps

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem H_smooth (j : Fin 3) : ContDiffOn ℝ ∞ (fun z => H z j) B :=
  contDiffOn_pi.2 (fun r => contDiffOn_pi.2 (fun s => H_entry_smooth j r s))

theorem Z_smooth : ContDiffOn ℝ ∞ Z B :=
  contDiffOn_pi.2 (fun r => contDiffOn_pi.2 (fun s =>
    (Bzero_smooth s r).comp graphVec_smooth graphVec_maps))

theorem dH_smooth (b : Fin 2) (j : Fin 3) : ContDiffOn ℝ ∞ (fun z => dH b z j) B := by
  apply contDiffOn_pi.2; intro r
  apply contDiffOn_pi.2; intro s z hz
  exact (((H_entry_smooth j r s).contDiffAt (B_open.mem_nhds hz)).fderiv_right
    (by simp)).clm_apply contDiffAt_const |>.contDiffWithinAt

theorem v_smooth (j : Fin 3) (b : Fin 2) : ContDiffOn ℝ ∞ (fun z => v z j b) B := by
  have h0 : ContDiffOn ℝ ∞ (fun z : E => z 0) B := (disk_coordinate_smooth 0).contDiffOn
  have h1 : ContDiffOn ℝ ∞ (fun z : E => z 1) B := (disk_coordinate_smooth 1).contDiffOn
  fin_cases j <;> fin_cases b <;> dsimp [v]
  · exact contDiffOn_const.sub (h0.pow 2)
  · exact h0.neg.mul h1
  · exact h0.neg.mul h1
  · exact contDiffOn_const.sub (h1.pow 2)
  · exact height_smooth.neg.mul h0
  · exact height_smooth.neg.mul h1

theorem realCoeff_smooth (lambda : ℝ) (k : Fin 6) :
    ContDiffOn ℝ ∞ (fun z => realCoeff lambda k z) B := by
  have hd : ContDiffOn ℝ ∞ (fun z => ∑ j : Fin 3, ∑ b : Fin 2, v z j b • dH b z j) B :=
    ContDiffOn.sum (s := Finset.univ) (fun j _ =>
      ContDiffOn.sum (s := Finset.univ) (fun b _ => (v_smooth j b).smul (dH_smooth b j)))
  have hh : ContDiffOn ℝ ∞ (fun z => ∑ j : Fin 3, (2 * graphVec z j) • H z j) B :=
    ContDiffOn.sum (s := Finset.univ) (fun j _ =>
      (contDiffOn_const.mul ((coordinate_smooth j).comp_contDiffOn graphVec_smooth)).smul (H_smooth j))
  have hv (b : Fin 2) : ContDiffOn ℝ ∞ (fun z => ∑ j : Fin 3, v z j b • H z j) B :=
    ContDiffOn.sum (s := Finset.univ) (fun j _ => (v_smooth j b).smul (H_smooth j))
  have h0 : ContDiffOn ℝ ∞ (fun z : E => z 0) B := (disk_coordinate_smooth 0).contDiffOn
  have h1 : ContDiffOn ℝ ∞ (fun z : E => z 1) B := (disk_coordinate_smooth 1).contDiffOn
  fin_cases k <;> dsimp only [realCoeff, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.head_cons]
  · exact ((hd.neg.add hh).add Z_smooth).sub (contDiffOn_const.smul contDiffOn_const)
  · exact ((contDiffOn_const.mul h0).smul contDiffOn_const).sub (hv 0)
  · exact ((contDiffOn_const.mul h1).smul contDiffOn_const).sub (hv 1)
  · exact (contDiffOn_const.sub (h0.pow 2)).neg.smul contDiffOn_const
  · exact ((contDiffOn_const.mul h0).mul h1).smul contDiffOn_const
  · exact (contDiffOn_const.sub (h1.pow 2)).neg.smul contDiffOn_const

theorem actualCoeff_smooth (lambda : ℝ) : SmoothCoefficients (actualCoeff lambda) := by
  intro k r s
  exact Complex.ofRealCLM.contDiff.comp_contDiffOn
    ((contDiffOn_pi.1 (contDiffOn_pi.1 (realCoeff_smooth lambda k) r)) s)
end Input1ActualSmooth1565
