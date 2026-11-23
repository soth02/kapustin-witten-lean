/-
Branch actual-current-calculus-009, part 2: the ACTUAL boundary current and its
genuine derivative on the original domain.

  J(t) = Q(u(t), B096 t, u(t)) + Q(v(t), B096 t, v(t)) + 2 n Q(v(t), X096 t, u(t))

with u = uMer086 q r ., v = vMer086 q r ., and the literal actual coefficient
derivatives `Bp009 h i j = deriv (fun t => B096 t i j) h`,
`Xp009 h i j = deriv (fun t => X096 t i j) h`.

Every differentiability and structural hypothesis is DISCHARGED here:
 * profile regularity from accepted `KWHeightM086.hasDerivAt_u/vMer086` (0<h<1);
 * coefficient differentiability from accepted `KWLaneB1098.hasDerivAt_Btab098`
   (0<h<1) and `KWXDAll098.hasDerivAt_Xtab097` (-1<h<1), transported to the
   ACTUAL entries along the accepted universal correspondences on an interior
   neighbourhood, so the derivative values are the literal `deriv`s;
 * B symmetry / X skewness from this branch's `KWStruct009`.
-/
import Struct009
import LaneB1098
import XDAll098
import IntegerHeight086
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

namespace KWCurrent009

open Finset Set
open KWPhysK2096 KWSparse097 KWInteger084 KWIntPhys085 KWData086

/-! ### Literal objects -/

/-- `Q(x,M,y) = ∑_i ∑_j x_i M_ij y_j`, the INTERFACES.md pairing. -/
noncomputable def Qf009 (x : Fin 24 → ℝ) (M : Fin 24 → Fin 24 → ℝ) (y : Fin 24 → ℝ) : ℝ :=
  ∑ i : Fin 24, ∑ j : Fin 24, x i * M i j * y j

/-- `B'`, the literal actual height derivative of the actual `B` entry. -/
noncomputable def Bp009 (h : ℝ) (i j : Fin 24) : ℝ := deriv (fun t : ℝ => B096 t i j) h

/-- `X'`, the literal actual height derivative of the actual `X` entry. -/
noncomputable def Xp009 (h : ℝ) (i j : Fin 24) : ℝ := deriv (fun t : ℝ => X096 t i j) h

/-- The LITERAL actual boundary current `J = JB + JX` of INTERFACES.md Child D. -/
noncomputable def current009 (n : ℤ) (q : Pair084) (r t : ℝ) : ℝ :=
  Qf009 (uMer086 q r t) (B096 t) (uMer086 q r t)
    + Qf009 (vMer086 q r t) (B096 t) (vMer086 q r t)
    + 2 * (n : ℝ) * Qf009 (vMer086 q r t) (X096 t) (uMer086 q r t)

/-! ### Transpose laws for the pairing -/

theorem Qf_transpose009 (x y : Fin 24 → ℝ) (M : Fin 24 → Fin 24 → ℝ) :
    Qf009 x M y = ∑ i : Fin 24, ∑ j : Fin 24, y i * M j i * x j := by
  unfold Qf009
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem Qf_symm009 {M : Fin 24 → Fin 24 → ℝ} (hM : ∀ i j, M i j = M j i)
    (x y : Fin 24 → ℝ) : Qf009 x M y = Qf009 y M x := by
  rw [Qf_transpose009]
  unfold Qf009
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hM b a]

theorem Qf_skew009 {M : Fin 24 → Fin 24 → ℝ} (hM : ∀ i j, M i j = -M j i)
    (x y : Fin 24 → ℝ) : Qf009 x M y = -Qf009 y M x := by
  have hneg : ∀ g : Fin 24 → ℝ, -(∑ i : Fin 24, g i) = ∑ i : Fin 24, -g i := by
    intro g; simp
  rw [Qf_transpose009]
  unfold Qf009
  rw [hneg]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hneg]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hM b a]; ring

/-! ### Discharged differentiability interfaces -/

theorem hasDerivAt_u009 (q : Pair084) (hq : PairCore084 q) (r : ℝ) {h : ℝ}
    (h0 : 0 < h) (h1 : h < 1) (i : Fin 24) :
    HasDerivAt (fun t : ℝ => uMer086 q r t i) (du086 q r h i) h :=
  KWHeightM086.hasDerivAt_uMer086 q hq r h0 h1 i

theorem hasDerivAt_v009 (q : Pair084) (hq : PairCore084 q) (r : ℝ) {h : ℝ}
    (h0 : 0 < h) (h1 : h < 1) (i : Fin 24) :
    HasDerivAt (fun t : ℝ => vMer086 q r t i) (dv086 q r h i) h :=
  KWHeightM086.hasDerivAt_vMer086 q hq r h0 h1 i

/-- The ACTUAL `B` entry is differentiable at every interior height, with the
literal `deriv` as its derivative. -/
theorem hasDerivAt_B009 {h : ℝ} (h0 : 0 < h) (h1 : h < 1) (i j : Fin 24) :
    HasDerivAt (fun t : ℝ => B096 t i j) (Bp009 h i j) h := by
  have hEq : (fun t : ℝ => B096 t i j) =ᶠ[nhds h] (fun t : ℝ => Btab097 t i j) :=
    Filter.eventuallyEq_of_mem (Ioo_mem_nhds h0 h1)
      (fun t ht => KWDiagAll098.B096_eq_Btab097 ht.1 ht.2 i j)
  have hd : HasDerivAt (fun t : ℝ => B096 t i j) (dBtab097 h i j) h :=
    (KWLaneB1098.hasDerivAt_Btab098 h0 h1 i j).congr_of_eventuallyEq hEq
  have hv : Bp009 h i j = dBtab097 h i j := hd.deriv
  rw [hv]; exact hd

/-- The ACTUAL `X` entry is differentiable at every interior height, with the
literal `deriv` as its derivative. -/
theorem hasDerivAt_X009 {h : ℝ} (h0 : -1 < h) (h1 : h < 1) (i j : Fin 24) :
    HasDerivAt (fun t : ℝ => X096 t i j) (Xp009 h i j) h := by
  have hEq : (fun t : ℝ => X096 t i j) =ᶠ[nhds h] (fun t : ℝ => Xtab097 t i j) :=
    Filter.eventuallyEq_of_mem (Ioo_mem_nhds h0 h1)
      (fun t ht => KWCoupAll097X.X096_eq_Xtab097 ht.1 ht.2 i j)
  have hd : HasDerivAt (fun t : ℝ => X096 t i j) (dXtab097 h i j) h :=
    (KWXDAll098.hasDerivAt_Xtab097 h0 h1 i j).congr_of_eventuallyEq hEq
  have hv : Xp009 h i j = dXtab097 h i j := hd.deriv
  rw [hv]; exact hd

/-! ### The finite bilinear product rule -/

theorem hasDerivAt_bil009 {h : ℝ}
    (f k : Fin 24 → ℝ → ℝ) (g : Fin 24 → Fin 24 → ℝ → ℝ)
    (f' k' : Fin 24 → ℝ) (g' : Fin 24 → Fin 24 → ℝ)
    (hf : ∀ i, HasDerivAt (f i) (f' i) h)
    (hk : ∀ j, HasDerivAt (k j) (k' j) h)
    (hg : ∀ i j, HasDerivAt (g i j) (g' i j) h) :
    HasDerivAt (fun t : ℝ => ∑ i : Fin 24, ∑ j : Fin 24, f i t * g i j t * k j t)
      (∑ i : Fin 24, ∑ j : Fin 24,
        (f' i * g i j h * k j h + f i h * g' i j * k j h + f i h * g i j h * k' j)) h := by
  refine HasDerivAt.sum (fun i _ => HasDerivAt.sum (fun j _ => ?_))
  have H := ((hf i).mul (hg i j)).mul (hk j)
  convert H using 1
  ring

theorem sum3_split009 (F G K : Fin 24 → Fin 24 → ℝ) :
    (∑ i : Fin 24, ∑ j : Fin 24, (F i j + G i j + K i j))
      = (∑ i : Fin 24, ∑ j : Fin 24, F i j) + (∑ i : Fin 24, ∑ j : Fin 24, G i j)
        + (∑ i : Fin 24, ∑ j : Fin 24, K i j) := by
  simp [Finset.sum_add_distrib]

/-! ### The three differentiated blocks -/

theorem hasDerivAt_JBu009 (q : Pair084) (hq : PairCore084 q) (r : ℝ) {h : ℝ}
    (h0 : 0 < h) (h1 : h < 1) :
    HasDerivAt (fun t : ℝ => Qf009 (uMer086 q r t) (B096 t) (uMer086 q r t))
      (2 * Qf009 (du086 q r h) (B096 h) (uMer086 q r h)
        + Qf009 (uMer086 q r h) (Bp009 h) (uMer086 q r h)) h := by
  have hu := fun i => hasDerivAt_u009 q hq r h0 h1 i
  have hB := fun i j => hasDerivAt_B009 h0 h1 i j
  have H := hasDerivAt_bil009 (fun i t => uMer086 q r t i) (fun j t => uMer086 q r t j)
      (fun i j t => B096 t i j) (du086 q r h) (du086 q r h) (Bp009 h) hu hu hB
  have hsym : Qf009 (uMer086 q r h) (B096 h) (du086 q r h)
      = Qf009 (du086 q r h) (B096 h) (uMer086 q r h) :=
    Qf_symm009 (fun i j => KWStruct009.actual_B_symm009 h0 h1 i j) _ _
  have hval : (∑ i : Fin 24, ∑ j : Fin 24,
        (du086 q r h i * B096 h i j * uMer086 q r h j
          + uMer086 q r h i * Bp009 h i j * uMer086 q r h j
          + uMer086 q r h i * B096 h i j * du086 q r h j))
      = 2 * Qf009 (du086 q r h) (B096 h) (uMer086 q r h)
        + Qf009 (uMer086 q r h) (Bp009 h) (uMer086 q r h) := by
    rw [sum3_split009]
    show Qf009 (du086 q r h) (B096 h) (uMer086 q r h)
        + Qf009 (uMer086 q r h) (Bp009 h) (uMer086 q r h)
        + Qf009 (uMer086 q r h) (B096 h) (du086 q r h) = _
    rw [hsym]; ring
  rw [← hval]
  exact H

theorem hasDerivAt_JBv009 (q : Pair084) (hq : PairCore084 q) (r : ℝ) {h : ℝ}
    (h0 : 0 < h) (h1 : h < 1) :
    HasDerivAt (fun t : ℝ => Qf009 (vMer086 q r t) (B096 t) (vMer086 q r t))
      (2 * Qf009 (dv086 q r h) (B096 h) (vMer086 q r h)
        + Qf009 (vMer086 q r h) (Bp009 h) (vMer086 q r h)) h := by
  have hv := fun i => hasDerivAt_v009 q hq r h0 h1 i
  have hB := fun i j => hasDerivAt_B009 h0 h1 i j
  have H := hasDerivAt_bil009 (fun i t => vMer086 q r t i) (fun j t => vMer086 q r t j)
      (fun i j t => B096 t i j) (dv086 q r h) (dv086 q r h) (Bp009 h) hv hv hB
  have hsym : Qf009 (vMer086 q r h) (B096 h) (dv086 q r h)
      = Qf009 (dv086 q r h) (B096 h) (vMer086 q r h) :=
    Qf_symm009 (fun i j => KWStruct009.actual_B_symm009 h0 h1 i j) _ _
  have hval : (∑ i : Fin 24, ∑ j : Fin 24,
        (dv086 q r h i * B096 h i j * vMer086 q r h j
          + vMer086 q r h i * Bp009 h i j * vMer086 q r h j
          + vMer086 q r h i * B096 h i j * dv086 q r h j))
      = 2 * Qf009 (dv086 q r h) (B096 h) (vMer086 q r h)
        + Qf009 (vMer086 q r h) (Bp009 h) (vMer086 q r h) := by
    rw [sum3_split009]
    show Qf009 (dv086 q r h) (B096 h) (vMer086 q r h)
        + Qf009 (vMer086 q r h) (Bp009 h) (vMer086 q r h)
        + Qf009 (vMer086 q r h) (B096 h) (dv086 q r h) = _
    rw [hsym]; ring
  rw [← hval]
  exact H

theorem hasDerivAt_JX009 (q : Pair084) (hq : PairCore084 q) (r : ℝ) {h : ℝ}
    (h0 : 0 < h) (h1 : h < 1) :
    HasDerivAt (fun t : ℝ => Qf009 (vMer086 q r t) (X096 t) (uMer086 q r t))
      (Qf009 (dv086 q r h) (X096 h) (uMer086 q r h)
        - Qf009 (du086 q r h) (X096 h) (vMer086 q r h)
        + Qf009 (vMer086 q r h) (Xp009 h) (uMer086 q r h)) h := by
  have hm1 : (-1 : ℝ) < h := by linarith
  have hu := fun i => hasDerivAt_u009 q hq r h0 h1 i
  have hv := fun i => hasDerivAt_v009 q hq r h0 h1 i
  have hX := fun i j => hasDerivAt_X009 hm1 h1 i j
  have H := hasDerivAt_bil009 (fun i t => vMer086 q r t i) (fun j t => uMer086 q r t j)
      (fun i j t => X096 t i j) (dv086 q r h) (du086 q r h) (Xp009 h) hv hu hX
  have hskew : Qf009 (vMer086 q r h) (X096 h) (du086 q r h)
      = -Qf009 (du086 q r h) (X096 h) (vMer086 q r h) :=
    Qf_skew009 (fun i j => KWStruct009.actual_X_skew009 h0 h1 i j) _ _
  have hval : (∑ i : Fin 24, ∑ j : Fin 24,
        (dv086 q r h i * X096 h i j * uMer086 q r h j
          + vMer086 q r h i * Xp009 h i j * uMer086 q r h j
          + vMer086 q r h i * X096 h i j * du086 q r h j))
      = Qf009 (dv086 q r h) (X096 h) (uMer086 q r h)
        - Qf009 (du086 q r h) (X096 h) (vMer086 q r h)
        + Qf009 (vMer086 q r h) (Xp009 h) (uMer086 q r h) := by
    rw [sum3_split009]
    show Qf009 (dv086 q r h) (X096 h) (uMer086 q r h)
        + Qf009 (vMer086 q r h) (Xp009 h) (uMer086 q r h)
        + Qf009 (vMer086 q r h) (X096 h) (du086 q r h) = _
    rw [hskew]; ring
  rw [← hval]
  exact H

/-! ### The Child D consumer -/

/-- **B4-D.**  The literal actual boundary current is differentiable at every
interior height of the ORIGINAL domain, with exactly the INTERFACES.md Child D
derivative.  No structural, profile-regularity or coefficient-differentiability
hypothesis is supplied. -/
theorem actual_current_hasDeriv009 (n : ℤ) (q : Pair084) (r h : ℝ)
    (hq : PairCore084 q) (hr : 0 < r) (hn : 2 ≤ n) (hmode : Mode084 n q r)
    (h0 : 0 < h) (h1 : h < 1) :
    HasDerivAt (fun t : ℝ => current009 n q r t)
      (2 * Qf009 (du086 q r h) (B096 h) (uMer086 q r h)
        + 2 * Qf009 (dv086 q r h) (B096 h) (vMer086 q r h)
        + 2 * (n : ℝ) * (Qf009 (dv086 q r h) (X096 h) (uMer086 q r h)
            - Qf009 (du086 q r h) (X096 h) (vMer086 q r h))
        + Qf009 (uMer086 q r h) (Bp009 h) (uMer086 q r h)
        + Qf009 (vMer086 q r h) (Bp009 h) (vMer086 q r h)
        + 2 * (n : ℝ) * Qf009 (vMer086 q r h) (Xp009 h) (uMer086 q r h)) h := by
  have HBu := hasDerivAt_JBu009 q hq r h0 h1
  have HBv := hasDerivAt_JBv009 q hq r h0 h1
  have HX := (hasDerivAt_JX009 q hq r h0 h1).const_mul (2 * (n : ℝ))
  have H := (HBu.add HBv).add HX
  have hval :
      (2 * Qf009 (du086 q r h) (B096 h) (uMer086 q r h)
          + Qf009 (uMer086 q r h) (Bp009 h) (uMer086 q r h))
        + (2 * Qf009 (dv086 q r h) (B096 h) (vMer086 q r h)
          + Qf009 (vMer086 q r h) (Bp009 h) (vMer086 q r h))
        + 2 * (n : ℝ) * (Qf009 (dv086 q r h) (X096 h) (uMer086 q r h)
            - Qf009 (du086 q r h) (X096 h) (vMer086 q r h)
            + Qf009 (vMer086 q r h) (Xp009 h) (uMer086 q r h))
      = 2 * Qf009 (du086 q r h) (B096 h) (uMer086 q r h)
        + 2 * Qf009 (dv086 q r h) (B096 h) (vMer086 q r h)
        + 2 * (n : ℝ) * (Qf009 (dv086 q r h) (X096 h) (uMer086 q r h)
            - Qf009 (du086 q r h) (X096 h) (vMer086 q r h))
        + Qf009 (uMer086 q r h) (Bp009 h) (uMer086 q r h)
        + Qf009 (vMer086 q r h) (Bp009 h) (vMer086 q r h)
        + 2 * (n : ℝ) * Qf009 (vMer086 q r h) (Xp009 h) (uMer086 q r h) := by
    ring
  rw [← hval]
  exact H

end KWCurrent009
