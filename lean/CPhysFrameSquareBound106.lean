import CPhysData
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false
open scoped BigOperators Matrix
namespace CPhysFrameSquareBound106

/-! Helper lemmas (job fourier-gsb107-525-8992a5). The two exported theorems at the end keep
the planner telescope of STATEMENT.lean byte for byte; only their `sorry` is replaced. -/

open KWCPhys363 in
/-- Coordinate reindexing `(slot, fibre)`: `e (a, f) = 3a + f`, inverse `(slot, fibre)`. -/
noncomputable def e : Fin 8 × Fin 3 ≃ Fin 24 where
  toFun x := ⟨3 * x.1.val + x.2.val, by omega⟩
  invFun k := (slot k, fibre k)
  left_inv x := by
    rcases x with ⟨a, f⟩
    ext <;> simp [slot, fibre] <;> omega
  right_inv k := by
    ext; simp [slot, fibre]; omega

open KWCPhys363 in
theorem slot_e (a : Fin 8) (f : Fin 3) : slot (e (a, f)) = a := by
  ext; simp [e, slot]; omega

open KWCPhys363 in
theorem fibre_e (a : Fin 8) (f : Fin 3) : fibre (e (a, f)) = f := by
  ext; simp [e, fibre]

open KWCPhys363 in
theorem mv_kr_e (B : Mat8) (D : Mat3) (u : C24) (a : Fin 8) (f : Fin 3) :
    mv (kr B D) u (e (a, f)) = ∑ b : Fin 8, ∑ g : Fin 3, ((B a b * D f g : ℝ) : ℂ) * u (e (b, g)) := by
  unfold mv
  rw [← e.sum_comp, Fintype.sum_prod_type]
  simp only [kr, slot_e, fibre_e]

open KWCPhys363 in
theorem square_e (v : C24) : square v = ∑ a : Fin 8, ∑ f : Fin 3, ‖v (e (a, f))‖ ^ 2 := by
  unfold square
  rw [← e.sum_comp, Fintype.sum_prod_type]

open KWCPhys363 in
/-- The literal `j = (1/2)(Nx Nw - K0 K1)`: nonzero only at (2,7)=1, (3,6)=-1, (6,3)=1, (7,2)=-1. -/
theorem j_eq : j = Matrix.of ![![0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,1],
    ![0,0,0,0,0,0,-1,0],![0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0],![0,0,0,1,0,0,0,0],
    ![0,0,-1,0,0,0,0,0]] := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [j, Nx, Nw, Kmat0, Kmat1, signedMatrix, Matrix.mul_apply, Fin.sum_univ_eight] <;> norm_num

open KWCPhys363 in
theorem mv_J_e (u : C24) (a : Fin 8) (f : Fin 3) :
    mv (kr j 1) u (e (a, f)) = ∑ b : Fin 8, ((j a b : ℝ) : ℂ) * u (e (b, f)) := by
  rw [mv_kr_e]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single f]
  · simp [Matrix.one_apply]
  · intro g _ hg; simp [Matrix.one_apply, Ne.symm hg]
  · simp

open KWCPhys363 in
theorem mv_L_e (u : C24) (a : Fin 8) (f : Fin 3) :
    mv L u (e (a, f)) = ∑ g : Fin 3, ((adT f g : ℝ) : ℂ) * u (e (a, g)) := by
  rw [L, mv_kr_e, Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [Matrix.one_apply, Ne.symm hb]
  · simp

open KWCPhys363 in
/-- `kr j 1` is a coordinate contraction for the finite square. -/
theorem square_J_le (u : C24) : square (mv (kr j 1) u) ≤ square u := by
  rw [square_e, square_e, Finset.sum_comm, Finset.sum_comm (f := fun a f => ‖u (e (a, f))‖ ^ 2)]
  refine Finset.sum_le_sum fun f _ => ?_
  simp only [mv_J_e]
  simp only [j_eq, Fin.sum_univ_eight]
  simp
  have h := fun a : Fin 8 => sq_nonneg ‖u (e (a, f))‖
  linarith [h 0, h 1, h 4, h 5]

open KWCPhys363 in
/-- `L = kr 1 adT` is a coordinate contraction for the finite square. -/
theorem square_L_le (u : C24) : square (mv L u) ≤ square u := by
  rw [square_e, square_e]
  refine Finset.sum_le_sum fun a _ => ?_
  simp only [mv_L_e, Fin.sum_univ_three, adT]
  simp
  have h := fun f : Fin 3 => sq_nonneg ‖u (e (a, f))‖
  linarith [h 0]

open KWCPhys363 in
/-- Coordinate regrouping `αG + βL = α (j ⊗ 1) + (α+β) L`. -/
theorem mv_comb (α β : ℝ) (u : C24) :
    mv (α • G + β • L) u =
      fun k => (α : ℂ) * mv (kr j 1) u k + ((α + β : ℝ) : ℂ) * mv L u k := by
  funext k
  simp only [mv, G, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast; ring

theorem norm_real_mul (a : ℝ) (z : ℂ) : ‖(a : ℂ) * z‖ = |a| * ‖z‖ := by
  simp

open KWCPhys363 in
theorem comb_square (a b : ℝ) (x y u : C24) (hx : square x ≤ square u) (hy : square y ≤ square u) :
    square (fun k => (a : ℂ) * x k + (b : ℂ) * y k) ≤ (|a| + |b|) ^ 2 * square u := by
  have hk : ∀ k : Fin 24, ‖(a : ℂ) * x k + (b : ℂ) * y k‖ ^ 2 ≤
      |a| ^ 2 * ‖x k‖ ^ 2 + (|a| * |b|) * (‖x k‖ ^ 2 + ‖y k‖ ^ 2) + |b| ^ 2 * ‖y k‖ ^ 2 := by
    intro k
    have h1 : ‖(a : ℂ) * x k + (b : ℂ) * y k‖ ≤ |a| * ‖x k‖ + |b| * ‖y k‖ := by
      calc _ ≤ ‖(a : ℂ) * x k‖ + ‖(b : ℂ) * y k‖ := norm_add_le _ _
        _ = _ := by rw [norm_real_mul, norm_real_mul]
    have h0 := norm_nonneg ((a : ℂ) * x k + (b : ℂ) * y k)
    have ha := abs_nonneg a
    have hb := abs_nonneg b
    have hab := mul_nonneg ha hb
    nlinarith [mul_nonneg hab (sq_nonneg (‖x k‖ - ‖y k‖)), norm_nonneg (x k), norm_nonneg (y k)]
  have hsum : square (fun k => (a : ℂ) * x k + (b : ℂ) * y k) ≤
      |a| ^ 2 * square x + (|a| * |b|) * (square x + square y) + |b| ^ 2 * square y := by
    calc _ ≤ ∑ k : Fin 24, (|a| ^ 2 * ‖x k‖ ^ 2 + (|a| * |b|) * (‖x k‖ ^ 2 + ‖y k‖ ^ 2) +
          |b| ^ 2 * ‖y k‖ ^ 2) := Finset.sum_le_sum fun k _ => hk k
      _ = _ := by simp only [square, Finset.sum_add_distrib, Finset.mul_sum, mul_add]
  have ha := sq_nonneg |a|
  have hb := sq_nonneg |b|
  have hab := mul_nonneg (abs_nonneg a) (abs_nonneg b)
  nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb,
    mul_le_mul_of_nonneg_left hx hab, mul_le_mul_of_nonneg_left hy hab]

open KWCPhys363 in
theorem comb_pairing (a b : ℝ) (x y u : C24) (hx : square x ≤ square u) (hy : square y ≤ square u) :
    ‖∑ k : Fin 24, starRingEnd ℂ (u k) * ((a : ℂ) * x k + (b : ℂ) * y k)‖ ≤
      (|a| + |b|) * square u := by
  have hk : ∀ k : Fin 24, ‖starRingEnd ℂ (u k) * ((a : ℂ) * x k + (b : ℂ) * y k)‖ ≤
      |a| / 2 * (‖u k‖ ^ 2 + ‖x k‖ ^ 2) + |b| / 2 * (‖u k‖ ^ 2 + ‖y k‖ ^ 2) := by
    intro k
    have h1 : ‖(a : ℂ) * x k + (b : ℂ) * y k‖ ≤ |a| * ‖x k‖ + |b| * ‖y k‖ := by
      calc _ ≤ ‖(a : ℂ) * x k‖ + ‖(b : ℂ) * y k‖ := norm_add_le _ _
        _ = _ := by rw [norm_real_mul, norm_real_mul]
    rw [norm_mul, Complex.norm_conj]
    have hu := norm_nonneg (u k)
    have ha := abs_nonneg a
    have hb := abs_nonneg b
    nlinarith [mul_le_mul_of_nonneg_left h1 hu, mul_nonneg ha (sq_nonneg (‖u k‖ - ‖x k‖)),
      mul_nonneg hb (sq_nonneg (‖u k‖ - ‖y k‖))]
  have hsum : ‖∑ k : Fin 24, starRingEnd ℂ (u k) * ((a : ℂ) * x k + (b : ℂ) * y k)‖ ≤
      |a| / 2 * (square u + square x) + |b| / 2 * (square u + square y) := by
    calc _ ≤ ∑ k : Fin 24, ‖starRingEnd ℂ (u k) * ((a : ℂ) * x k + (b : ℂ) * y k)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k : Fin 24, (|a| / 2 * (‖u k‖ ^ 2 + ‖x k‖ ^ 2) + |b| / 2 * (‖u k‖ ^ 2 + ‖y k‖ ^ 2)) :=
          Finset.sum_le_sum fun k _ => hk k
      _ = _ := by simp only [square, Finset.sum_add_distrib, Finset.mul_sum, mul_add]
  have ha := abs_nonneg a
  have hb := abs_nonneg b
  nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]

theorem frame_combination_square_bound
    (α β : ℝ) (u : KWCPhys363.C24) :
    KWCPhys363.square
        (KWCPhys363.mv (α • KWCPhys363.G + β • KWCPhys363.L) u) ≤
      (|α| + |α + β|)^2 * KWCPhys363.square u := by
  rw [mv_comb]
  exact comb_square α (α + β) _ _ u (square_J_le u) (square_L_le u)
theorem frame_combination_pairing_bound
    (α β : ℝ) (u : KWCPhys363.C24) :
    ‖∑ k : Fin 24, starRingEnd ℂ (u k) *
      KWCPhys363.mv (α • KWCPhys363.G + β • KWCPhys363.L) u k‖ ≤
      (|α| + |α + β|) * KWCPhys363.square u := by
  rw [mv_comb]
  exact comb_pairing α (α + β) _ _ u (square_J_le u) (square_L_le u)
end CPhysFrameSquareBound106
