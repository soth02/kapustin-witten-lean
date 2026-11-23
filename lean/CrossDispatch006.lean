/-
Branch finite-block-sparse-006 -- universal cross-block vanishing of the
structural table `KtabAsm097`.  Two-level dispatch: 48 row lemmas, each a
single 48-argument application of the accepted `fin48_forall062`, then one
48-argument row assembly.  No giant match, no symmetry assumption: all 2096
ordered cross pairs are supplied individually (2020 accepted review-097 facts
plus the 76 proved in `MissingCross006`), and the 208 in-block ordered pairs
are discharged by the `rfl` contradiction branch.
-/
import MissingCross006
import CrossZero0097
import CrossZero1097
import CrossZero2097
import CrossZero3097
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace KWFinite006
open Finset KWMatrix062 KWCoords096 KWSparse097 KWPhysK2096 KWJoin097

theorem row_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    ∀ b : Fin 48, blockOf062 (0 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (0 : Fin 48) b = 0 :=
  fin48_forall062 (P := fun b : Fin 48 => blockOf062 (0 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (0 : Fin 48) b = 0)
    (fun hab => absurd rfl hab) (fun _ => KWCross097p0.xzero_0_1 h h0 h1) (fun _ => KWCross097p1.xzero_0_2 h h0 h1) (fun _ => KWCross097p2.xzero_0_3 h h0 h1) (fun _ => KWCross097p3.xzero_0_4 h h0 h1) (fun _ => KWCross097p0.xzero_0_5 h h0 h1)
    (fun _ => KWCross097p1.xzero_0_6 h h0 h1) (fun _ => KWCross097p2.xzero_0_7 h h0 h1) (fun _ => KWCross097p3.xzero_0_8 h h0 h1) (fun _ => KWCross097p0.xzero_0_9 h h0 h1) (fun _ => KWCross097p1.xzero_0_10 h h0 h1) (fun _ => KWCross097p2.xzero_0_11 h h0 h1)
    (fun _ => KWCross097p3.xzero_0_12 h h0 h1) (fun _ => KWCross097p0.xzero_0_13 h h0 h1) (fun _ => KWCross097p1.xzero_0_14 h h0 h1) (fun _ => KWCross097p2.xzero_0_15 h h0 h1) (fun _ => xz_0_16 h h0 h1) (fun _ => KWCross097p0.xzero_0_17 h h0 h1)
    (fun _ => xz_0_18 h h0 h1) (fun _ => KWCross097p2.xzero_0_19 h h0 h1) (fun _ => KWCross097p3.xzero_0_20 h h0 h1) (fun _ => KWCross097p0.xzero_0_21 h h0 h1) (fun _ => KWCross097p1.xzero_0_22 h h0 h1) (fun _ => KWCross097p2.xzero_0_23 h h0 h1)
    (fun _ => KWCross097p3.xzero_0_24 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p0.xzero_0_26 h h0 h1) (fun _ => KWCross097p1.xzero_0_27 h h0 h1) (fun _ => KWCross097p2.xzero_0_28 h h0 h1) (fun _ => KWCross097p3.xzero_0_29 h h0 h1)
    (fun _ => KWCross097p0.xzero_0_30 h h0 h1) (fun _ => xz_0_31 h h0 h1) (fun _ => KWCross097p2.xzero_0_32 h h0 h1) (fun _ => KWCross097p3.xzero_0_33 h h0 h1) (fun _ => KWCross097p0.xzero_0_34 h h0 h1) (fun _ => KWCross097p1.xzero_0_35 h h0 h1)
    (fun _ => KWCross097p2.xzero_0_36 h h0 h1) (fun _ => KWCross097p3.xzero_0_37 h h0 h1) (fun _ => KWCross097p0.xzero_0_38 h h0 h1) (fun _ => KWCross097p1.xzero_0_39 h h0 h1) (fun _ => KWCross097p2.xzero_0_40 h h0 h1) (fun _ => KWCross097p3.xzero_0_41 h h0 h1)
    (fun _ => KWCross097p0.xzero_0_42 h h0 h1) (fun _ => KWCross097p1.xzero_0_43 h h0 h1) (fun _ => KWCross097p2.xzero_0_44 h h0 h1) (fun _ => KWCross097p3.xzero_0_45 h h0 h1) (fun _ => KWCross097p0.xzero_0_46 h h0 h1) (fun _ => KWCross097p1.xzero_0_47 h h0 h1)

theorem row_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    ∀ b : Fin 48, blockOf062 (1 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (1 : Fin 48) b = 0 :=
  fin48_forall062 (P := fun b : Fin 48 => blockOf062 (1 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (1 : Fin 48) b = 0)
    (fun _ => KWCross097p2.xzero_1_0 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p3.xzero_1_2 h h0 h1) (fun _ => KWCross097p0.xzero_1_3 h h0 h1) (fun _ => KWCross097p1.xzero_1_4 h h0 h1) (fun _ => KWCross097p2.xzero_1_5 h h0 h1)
    (fun _ => KWCross097p3.xzero_1_6 h h0 h1) (fun _ => KWCross097p0.xzero_1_7 h h0 h1) (fun _ => KWCross097p1.xzero_1_8 h h0 h1) (fun _ => KWCross097p2.xzero_1_9 h h0 h1) (fun _ => KWCross097p3.xzero_1_10 h h0 h1) (fun _ => KWCross097p0.xzero_1_11 h h0 h1)
    (fun _ => KWCross097p1.xzero_1_12 h h0 h1) (fun _ => KWCross097p2.xzero_1_13 h h0 h1) (fun _ => KWCross097p3.xzero_1_14 h h0 h1) (fun _ => KWCross097p0.xzero_1_15 h h0 h1) (fun _ => KWCross097p1.xzero_1_16 h h0 h1) (fun _ => KWCross097p2.xzero_1_17 h h0 h1)
    (fun _ => KWCross097p3.xzero_1_18 h h0 h1) (fun _ => KWCross097p0.xzero_1_19 h h0 h1) (fun _ => xz_1_20 h h0 h1) (fun _ => KWCross097p2.xzero_1_21 h h0 h1) (fun _ => xz_1_22 h h0 h1) (fun _ => KWCross097p0.xzero_1_23 h h0 h1)
    (fun hab => absurd rfl hab) (fun _ => KWCross097p1.xzero_1_25 h h0 h1) (fun _ => KWCross097p2.xzero_1_26 h h0 h1) (fun _ => KWCross097p3.xzero_1_27 h h0 h1) (fun _ => KWCross097p0.xzero_1_28 h h0 h1) (fun _ => KWCross097p1.xzero_1_29 h h0 h1)
    (fun _ => xz_1_30 h h0 h1) (fun _ => KWCross097p3.xzero_1_31 h h0 h1) (fun _ => KWCross097p0.xzero_1_32 h h0 h1) (fun _ => KWCross097p1.xzero_1_33 h h0 h1) (fun _ => KWCross097p2.xzero_1_34 h h0 h1) (fun _ => KWCross097p3.xzero_1_35 h h0 h1)
    (fun _ => KWCross097p0.xzero_1_36 h h0 h1) (fun _ => KWCross097p1.xzero_1_37 h h0 h1) (fun _ => KWCross097p2.xzero_1_38 h h0 h1) (fun _ => KWCross097p3.xzero_1_39 h h0 h1) (fun _ => KWCross097p0.xzero_1_40 h h0 h1) (fun _ => KWCross097p1.xzero_1_41 h h0 h1)
    (fun _ => KWCross097p2.xzero_1_42 h h0 h1) (fun _ => KWCross097p3.xzero_1_43 h h0 h1) (fun _ => KWCross097p0.xzero_1_44 h h0 h1) (fun _ => KWCross097p1.xzero_1_45 h h0 h1) (fun _ => KWCross097p2.xzero_1_46 h h0 h1) (fun _ => KWCross097p3.xzero_1_47 h h0 h1)

theorem row_2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    ∀ b : Fin 48, blockOf062 (2 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (2 : Fin 48) b = 0 :=
  fin48_forall062 (P := fun b : Fin 48 => blockOf062 (2 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (2 : Fin 48) b = 0)
    (fun _ => KWCross097p0.xzero_2_0 h h0 h1) (fun _ => KWCross097p1.xzero_2_1 h h0 h1) (fun hab => absurd rfl hab) (fun hab => absurd rfl hab) (fun _ => KWCross097p2.xzero_2_4 h h0 h1) (fun _ => KWCross097p3.xzero_2_5 h h0 h1)
    (fun _ => KWCross097p0.xzero_2_6 h h0 h1) (fun _ => KWCross097p1.xzero_2_7 h h0 h1) (fun _ => xz_2_8 h h0 h1) (fun _ => KWCross097p3.xzero_2_9 h h0 h1) (fun _ => KWCross097p0.xzero_2_10 h h0 h1) (fun _ => KWCross097p1.xzero_2_11 h h0 h1)
    (fun hab => absurd rfl hab) (fun _ => KWCross097p2.xzero_2_13 h h0 h1) (fun _ => KWCross097p3.xzero_2_14 h h0 h1) (fun _ => KWCross097p0.xzero_2_15 h h0 h1) (fun _ => KWCross097p1.xzero_2_16 h h0 h1) (fun _ => KWCross097p2.xzero_2_17 h h0 h1)
    (fun _ => KWCross097p3.xzero_2_18 h h0 h1) (fun _ => KWCross097p0.xzero_2_19 h h0 h1) (fun _ => KWCross097p1.xzero_2_20 h h0 h1) (fun _ => KWCross097p2.xzero_2_21 h h0 h1) (fun _ => KWCross097p3.xzero_2_22 h h0 h1) (fun _ => KWCross097p0.xzero_2_23 h h0 h1)
    (fun _ => KWCross097p1.xzero_2_24 h h0 h1) (fun _ => KWCross097p2.xzero_2_25 h h0 h1) (fun _ => KWCross097p3.xzero_2_26 h h0 h1) (fun _ => KWCross097p0.xzero_2_27 h h0 h1) (fun hab => absurd rfl hab) (fun hab => absurd rfl hab)
    (fun _ => KWCross097p1.xzero_2_30 h h0 h1) (fun _ => KWCross097p2.xzero_2_31 h h0 h1) (fun _ => KWCross097p3.xzero_2_32 h h0 h1) (fun _ => KWCross097p0.xzero_2_33 h h0 h1) (fun _ => KWCross097p1.xzero_2_34 h h0 h1) (fun _ => KWCross097p2.xzero_2_35 h h0 h1)
    (fun _ => KWCross097p3.xzero_2_36 h h0 h1) (fun _ => KWCross097p0.xzero_2_37 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p1.xzero_2_39 h h0 h1) (fun _ => KWCross097p2.xzero_2_40 h h0 h1) (fun _ => KWCross097p3.xzero_2_41 h h0 h1)
    (fun _ => KWCross097p0.xzero_2_42 h h0 h1) (fun _ => KWCross097p1.xzero_2_43 h h0 h1) (fun _ => KWCross097p2.xzero_2_44 h h0 h1) (fun _ => KWCross097p3.xzero_2_45 h h0 h1) (fun _ => KWCross097p0.xzero_2_46 h h0 h1) (fun _ => KWCross097p1.xzero_2_47 h h0 h1)

theorem row_3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    ∀ b : Fin 48, blockOf062 (3 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (3 : Fin 48) b = 0 :=
  fin48_forall062 (P := fun b : Fin 48 => blockOf062 (3 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (3 : Fin 48) b = 0)
    (fun _ => KWCross097p2.xzero_3_0 h h0 h1) (fun _ => KWCross097p3.xzero_3_1 h h0 h1) (fun hab => absurd rfl hab) (fun hab => absurd rfl hab) (fun _ => KWCross097p0.xzero_3_4 h h0 h1) (fun _ => KWCross097p1.xzero_3_5 h h0 h1)
    (fun _ => KWCross097p2.xzero_3_6 h h0 h1) (fun _ => KWCross097p3.xzero_3_7 h h0 h1) (fun _ => xz_3_8 h h0 h1) (fun _ => KWCross097p1.xzero_3_9 h h0 h1) (fun _ => KWCross097p2.xzero_3_10 h h0 h1) (fun _ => KWCross097p3.xzero_3_11 h h0 h1)
    (fun hab => absurd rfl hab) (fun _ => KWCross097p0.xzero_3_13 h h0 h1) (fun _ => KWCross097p1.xzero_3_14 h h0 h1) (fun _ => KWCross097p2.xzero_3_15 h h0 h1) (fun _ => KWCross097p3.xzero_3_16 h h0 h1) (fun _ => KWCross097p0.xzero_3_17 h h0 h1)
    (fun _ => KWCross097p1.xzero_3_18 h h0 h1) (fun _ => KWCross097p2.xzero_3_19 h h0 h1) (fun _ => KWCross097p3.xzero_3_20 h h0 h1) (fun _ => KWCross097p0.xzero_3_21 h h0 h1) (fun _ => KWCross097p1.xzero_3_22 h h0 h1) (fun _ => KWCross097p2.xzero_3_23 h h0 h1)
    (fun _ => KWCross097p3.xzero_3_24 h h0 h1) (fun _ => KWCross097p0.xzero_3_25 h h0 h1) (fun _ => KWCross097p1.xzero_3_26 h h0 h1) (fun _ => KWCross097p2.xzero_3_27 h h0 h1) (fun hab => absurd rfl hab) (fun hab => absurd rfl hab)
    (fun _ => KWCross097p3.xzero_3_30 h h0 h1) (fun _ => KWCross097p0.xzero_3_31 h h0 h1) (fun _ => KWCross097p1.xzero_3_32 h h0 h1) (fun _ => KWCross097p2.xzero_3_33 h h0 h1) (fun _ => KWCross097p3.xzero_3_34 h h0 h1) (fun _ => KWCross097p0.xzero_3_35 h h0 h1)
    (fun _ => KWCross097p1.xzero_3_36 h h0 h1) (fun _ => KWCross097p2.xzero_3_37 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p3.xzero_3_39 h h0 h1) (fun _ => KWCross097p0.xzero_3_40 h h0 h1) (fun _ => KWCross097p1.xzero_3_41 h h0 h1)
    (fun _ => KWCross097p2.xzero_3_42 h h0 h1) (fun _ => KWCross097p3.xzero_3_43 h h0 h1) (fun _ => KWCross097p0.xzero_3_44 h h0 h1) (fun _ => KWCross097p1.xzero_3_45 h h0 h1) (fun _ => KWCross097p2.xzero_3_46 h h0 h1) (fun _ => KWCross097p3.xzero_3_47 h h0 h1)

theorem row_4 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    ∀ b : Fin 48, blockOf062 (4 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (4 : Fin 48) b = 0 :=
  fin48_forall062 (P := fun b : Fin 48 => blockOf062 (4 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (4 : Fin 48) b = 0)
    (fun _ => KWCross097p0.xzero_4_0 h h0 h1) (fun _ => KWCross097p1.xzero_4_1 h h0 h1) (fun _ => KWCross097p2.xzero_4_2 h h0 h1) (fun _ => KWCross097p3.xzero_4_3 h h0 h1) (fun hab => absurd rfl hab) (fun hab => absurd rfl hab)
    (fun _ => KWCross097p0.xzero_4_6 h h0 h1) (fun _ => KWCross097p1.xzero_4_7 h h0 h1) (fun _ => KWCross097p2.xzero_4_8 h h0 h1) (fun _ => KWCross097p3.xzero_4_9 h h0 h1) (fun _ => KWCross097p0.xzero_4_10 h h0 h1) (fun _ => xz_4_11 h h0 h1)
    (fun _ => KWCross097p2.xzero_4_12 h h0 h1) (fun _ => KWCross097p3.xzero_4_13 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p0.xzero_4_15 h h0 h1) (fun _ => KWCross097p1.xzero_4_16 h h0 h1) (fun _ => KWCross097p2.xzero_4_17 h h0 h1)
    (fun _ => KWCross097p3.xzero_4_18 h h0 h1) (fun _ => KWCross097p0.xzero_4_19 h h0 h1) (fun _ => KWCross097p1.xzero_4_20 h h0 h1) (fun _ => KWCross097p2.xzero_4_21 h h0 h1) (fun _ => KWCross097p3.xzero_4_22 h h0 h1) (fun _ => KWCross097p0.xzero_4_23 h h0 h1)
    (fun _ => KWCross097p1.xzero_4_24 h h0 h1) (fun _ => KWCross097p2.xzero_4_25 h h0 h1) (fun hab => absurd rfl hab) (fun hab => absurd rfl hab) (fun _ => KWCross097p3.xzero_4_28 h h0 h1) (fun _ => KWCross097p0.xzero_4_29 h h0 h1)
    (fun _ => KWCross097p1.xzero_4_30 h h0 h1) (fun _ => KWCross097p2.xzero_4_31 h h0 h1) (fun _ => KWCross097p3.xzero_4_32 h h0 h1) (fun _ => KWCross097p0.xzero_4_33 h h0 h1) (fun _ => KWCross097p1.xzero_4_34 h h0 h1) (fun _ => KWCross097p2.xzero_4_35 h h0 h1)
    (fun hab => absurd rfl hab) (fun _ => KWCross097p3.xzero_4_37 h h0 h1) (fun _ => KWCross097p0.xzero_4_38 h h0 h1) (fun _ => KWCross097p1.xzero_4_39 h h0 h1) (fun _ => KWCross097p2.xzero_4_40 h h0 h1) (fun _ => KWCross097p3.xzero_4_41 h h0 h1)
    (fun _ => KWCross097p0.xzero_4_42 h h0 h1) (fun _ => KWCross097p1.xzero_4_43 h h0 h1) (fun _ => KWCross097p2.xzero_4_44 h h0 h1) (fun _ => KWCross097p3.xzero_4_45 h h0 h1) (fun _ => KWCross097p0.xzero_4_46 h h0 h1) (fun _ => KWCross097p1.xzero_4_47 h h0 h1)

theorem row_5 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    ∀ b : Fin 48, blockOf062 (5 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (5 : Fin 48) b = 0 :=
  fin48_forall062 (P := fun b : Fin 48 => blockOf062 (5 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (5 : Fin 48) b = 0)
    (fun _ => KWCross097p2.xzero_5_0 h h0 h1) (fun _ => KWCross097p3.xzero_5_1 h h0 h1) (fun _ => KWCross097p0.xzero_5_2 h h0 h1) (fun _ => KWCross097p1.xzero_5_3 h h0 h1) (fun hab => absurd rfl hab) (fun hab => absurd rfl hab)
    (fun _ => KWCross097p2.xzero_5_6 h h0 h1) (fun _ => KWCross097p3.xzero_5_7 h h0 h1) (fun _ => KWCross097p0.xzero_5_8 h h0 h1) (fun _ => KWCross097p1.xzero_5_9 h h0 h1) (fun _ => KWCross097p2.xzero_5_10 h h0 h1) (fun _ => xz_5_11 h h0 h1)
    (fun _ => KWCross097p0.xzero_5_12 h h0 h1) (fun _ => KWCross097p1.xzero_5_13 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p2.xzero_5_15 h h0 h1) (fun _ => KWCross097p3.xzero_5_16 h h0 h1) (fun _ => KWCross097p0.xzero_5_17 h h0 h1)
    (fun _ => KWCross097p1.xzero_5_18 h h0 h1) (fun _ => KWCross097p2.xzero_5_19 h h0 h1) (fun _ => KWCross097p3.xzero_5_20 h h0 h1) (fun _ => KWCross097p0.xzero_5_21 h h0 h1) (fun _ => KWCross097p1.xzero_5_22 h h0 h1) (fun _ => KWCross097p2.xzero_5_23 h h0 h1)
    (fun _ => KWCross097p3.xzero_5_24 h h0 h1) (fun _ => KWCross097p0.xzero_5_25 h h0 h1) (fun hab => absurd rfl hab) (fun hab => absurd rfl hab) (fun _ => KWCross097p1.xzero_5_28 h h0 h1) (fun _ => KWCross097p2.xzero_5_29 h h0 h1)
    (fun _ => KWCross097p3.xzero_5_30 h h0 h1) (fun _ => KWCross097p0.xzero_5_31 h h0 h1) (fun _ => KWCross097p1.xzero_5_32 h h0 h1) (fun _ => KWCross097p2.xzero_5_33 h h0 h1) (fun _ => KWCross097p3.xzero_5_34 h h0 h1) (fun _ => KWCross097p0.xzero_5_35 h h0 h1)
    (fun hab => absurd rfl hab) (fun _ => KWCross097p1.xzero_5_37 h h0 h1) (fun _ => KWCross097p2.xzero_5_38 h h0 h1) (fun _ => KWCross097p3.xzero_5_39 h h0 h1) (fun _ => KWCross097p0.xzero_5_40 h h0 h1) (fun _ => KWCross097p1.xzero_5_41 h h0 h1)
    (fun _ => KWCross097p2.xzero_5_42 h h0 h1) (fun _ => KWCross097p3.xzero_5_43 h h0 h1) (fun _ => KWCross097p0.xzero_5_44 h h0 h1) (fun _ => KWCross097p1.xzero_5_45 h h0 h1) (fun _ => KWCross097p2.xzero_5_46 h h0 h1) (fun _ => KWCross097p3.xzero_5_47 h h0 h1)

theorem row_6 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    ∀ b : Fin 48, blockOf062 (6 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (6 : Fin 48) b = 0 :=
  fin48_forall062 (P := fun b : Fin 48 => blockOf062 (6 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (6 : Fin 48) b = 0)
    (fun _ => xz_6_0 h h0 h1) (fun _ => KWCross097p1.xzero_6_1 h h0 h1) (fun _ => KWCross097p2.xzero_6_2 h h0 h1) (fun _ => KWCross097p3.xzero_6_3 h h0 h1) (fun _ => KWCross097p0.xzero_6_4 h h0 h1) (fun _ => KWCross097p1.xzero_6_5 h h0 h1)
    (fun hab => absurd rfl hab) (fun _ => KWCross097p2.xzero_6_7 h h0 h1) (fun _ => KWCross097p3.xzero_6_8 h h0 h1) (fun _ => KWCross097p0.xzero_6_9 h h0 h1) (fun _ => KWCross097p1.xzero_6_10 h h0 h1) (fun _ => KWCross097p2.xzero_6_11 h h0 h1)
    (fun _ => KWCross097p3.xzero_6_12 h h0 h1) (fun _ => KWCross097p0.xzero_6_13 h h0 h1) (fun _ => KWCross097p1.xzero_6_14 h h0 h1) (fun _ => KWCross097p2.xzero_6_15 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p3.xzero_6_17 h h0 h1)
    (fun hab => absurd rfl hab) (fun _ => KWCross097p0.xzero_6_19 h h0 h1) (fun _ => KWCross097p1.xzero_6_20 h h0 h1) (fun _ => KWCross097p2.xzero_6_21 h h0 h1) (fun _ => KWCross097p3.xzero_6_22 h h0 h1) (fun _ => KWCross097p0.xzero_6_23 h h0 h1)
    (fun _ => KWCross097p1.xzero_6_24 h h0 h1) (fun _ => xz_6_25 h h0 h1) (fun _ => KWCross097p3.xzero_6_26 h h0 h1) (fun _ => KWCross097p0.xzero_6_27 h h0 h1) (fun _ => KWCross097p1.xzero_6_28 h h0 h1) (fun _ => KWCross097p2.xzero_6_29 h h0 h1)
    (fun _ => KWCross097p3.xzero_6_30 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p0.xzero_6_32 h h0 h1) (fun _ => KWCross097p1.xzero_6_33 h h0 h1) (fun _ => KWCross097p2.xzero_6_34 h h0 h1) (fun _ => KWCross097p3.xzero_6_35 h h0 h1)
    (fun _ => KWCross097p0.xzero_6_36 h h0 h1) (fun _ => KWCross097p1.xzero_6_37 h h0 h1) (fun _ => KWCross097p2.xzero_6_38 h h0 h1) (fun _ => KWCross097p3.xzero_6_39 h h0 h1) (fun _ => KWCross097p0.xzero_6_40 h h0 h1) (fun _ => KWCross097p1.xzero_6_41 h h0 h1)
    (fun _ => KWCross097p2.xzero_6_42 h h0 h1) (fun _ => KWCross097p3.xzero_6_43 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p0.xzero_6_45 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p1.xzero_6_47 h h0 h1)

theorem row_7 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    ∀ b : Fin 48, blockOf062 (7 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (7 : Fin 48) b = 0 :=
  fin48_forall062 (P := fun b : Fin 48 => blockOf062 (7 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (7 : Fin 48) b = 0)
    (fun _ => KWCross097p2.xzero_7_0 h h0 h1) (fun _ => xz_7_1 h h0 h1) (fun _ => KWCross097p0.xzero_7_2 h h0 h1) (fun _ => KWCross097p1.xzero_7_3 h h0 h1) (fun _ => KWCross097p2.xzero_7_4 h h0 h1) (fun _ => KWCross097p3.xzero_7_5 h h0 h1)
    (fun _ => KWCross097p0.xzero_7_6 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p1.xzero_7_8 h h0 h1) (fun _ => KWCross097p2.xzero_7_9 h h0 h1) (fun _ => KWCross097p3.xzero_7_10 h h0 h1) (fun _ => KWCross097p0.xzero_7_11 h h0 h1)
    (fun _ => KWCross097p1.xzero_7_12 h h0 h1) (fun _ => KWCross097p2.xzero_7_13 h h0 h1) (fun _ => KWCross097p3.xzero_7_14 h h0 h1) (fun _ => KWCross097p0.xzero_7_15 h h0 h1) (fun _ => KWCross097p1.xzero_7_16 h h0 h1) (fun _ => KWCross097p2.xzero_7_17 h h0 h1)
    (fun _ => KWCross097p3.xzero_7_18 h h0 h1) (fun _ => KWCross097p0.xzero_7_19 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p1.xzero_7_21 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p2.xzero_7_23 h h0 h1)
    (fun _ => xz_7_24 h h0 h1) (fun _ => KWCross097p0.xzero_7_25 h h0 h1) (fun _ => KWCross097p1.xzero_7_26 h h0 h1) (fun _ => KWCross097p2.xzero_7_27 h h0 h1) (fun _ => KWCross097p3.xzero_7_28 h h0 h1) (fun _ => KWCross097p0.xzero_7_29 h h0 h1)
    (fun hab => absurd rfl hab) (fun _ => KWCross097p1.xzero_7_31 h h0 h1) (fun _ => KWCross097p2.xzero_7_32 h h0 h1) (fun _ => KWCross097p3.xzero_7_33 h h0 h1) (fun _ => KWCross097p0.xzero_7_34 h h0 h1) (fun _ => KWCross097p1.xzero_7_35 h h0 h1)
    (fun _ => KWCross097p2.xzero_7_36 h h0 h1) (fun _ => KWCross097p3.xzero_7_37 h h0 h1) (fun _ => KWCross097p0.xzero_7_38 h h0 h1) (fun _ => KWCross097p1.xzero_7_39 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p2.xzero_7_41 h h0 h1)
    (fun hab => absurd rfl hab) (fun _ => KWCross097p3.xzero_7_43 h h0 h1) (fun _ => KWCross097p0.xzero_7_44 h h0 h1) (fun _ => KWCross097p1.xzero_7_45 h h0 h1) (fun _ => KWCross097p2.xzero_7_46 h h0 h1) (fun _ => KWCross097p3.xzero_7_47 h h0 h1)

theorem row_8 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    ∀ b : Fin 48, blockOf062 (8 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (8 : Fin 48) b = 0 :=
  fin48_forall062 (P := fun b : Fin 48 => blockOf062 (8 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (8 : Fin 48) b = 0)
    (fun _ => KWCross097p0.xzero_8_0 h h0 h1) (fun _ => KWCross097p1.xzero_8_1 h h0 h1) (fun _ => xz_8_2 h h0 h1) (fun _ => xz_8_3 h h0 h1) (fun _ => KWCross097p0.xzero_8_4 h h0 h1) (fun _ => KWCross097p1.xzero_8_5 h h0 h1)
    (fun _ => KWCross097p2.xzero_8_6 h h0 h1) (fun _ => KWCross097p3.xzero_8_7 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p0.xzero_8_9 h h0 h1) (fun _ => KWCross097p1.xzero_8_10 h h0 h1) (fun _ => KWCross097p2.xzero_8_11 h h0 h1)
    (fun _ => xz_8_12 h h0 h1) (fun _ => KWCross097p0.xzero_8_13 h h0 h1) (fun _ => KWCross097p1.xzero_8_14 h h0 h1) (fun _ => KWCross097p2.xzero_8_15 h h0 h1) (fun _ => KWCross097p3.xzero_8_16 h h0 h1) (fun _ => KWCross097p0.xzero_8_17 h h0 h1)
    (fun _ => KWCross097p1.xzero_8_18 h h0 h1) (fun _ => KWCross097p2.xzero_8_19 h h0 h1) (fun _ => KWCross097p3.xzero_8_20 h h0 h1) (fun _ => KWCross097p0.xzero_8_21 h h0 h1) (fun _ => KWCross097p1.xzero_8_22 h h0 h1) (fun _ => KWCross097p2.xzero_8_23 h h0 h1)
    (fun _ => KWCross097p3.xzero_8_24 h h0 h1) (fun _ => KWCross097p0.xzero_8_25 h h0 h1) (fun _ => KWCross097p1.xzero_8_26 h h0 h1) (fun _ => KWCross097p2.xzero_8_27 h h0 h1) (fun _ => KWCross097p3.xzero_8_28 h h0 h1) (fun _ => KWCross097p0.xzero_8_29 h h0 h1)
    (fun _ => KWCross097p1.xzero_8_30 h h0 h1) (fun _ => KWCross097p2.xzero_8_31 h h0 h1) (fun _ => KWCross097p3.xzero_8_32 h h0 h1) (fun _ => KWCross097p0.xzero_8_33 h h0 h1) (fun _ => KWCross097p1.xzero_8_34 h h0 h1) (fun hab => absurd rfl hab)
    (fun _ => KWCross097p2.xzero_8_36 h h0 h1) (fun _ => KWCross097p3.xzero_8_37 h h0 h1) (fun _ => xz_8_38 h h0 h1) (fun _ => KWCross097p1.xzero_8_39 h h0 h1) (fun _ => KWCross097p2.xzero_8_40 h h0 h1) (fun _ => KWCross097p3.xzero_8_41 h h0 h1)
    (fun _ => KWCross097p0.xzero_8_42 h h0 h1) (fun _ => KWCross097p1.xzero_8_43 h h0 h1) (fun _ => KWCross097p2.xzero_8_44 h h0 h1) (fun _ => KWCross097p3.xzero_8_45 h h0 h1) (fun _ => KWCross097p0.xzero_8_46 h h0 h1) (fun _ => KWCross097p1.xzero_8_47 h h0 h1)

theorem row_9 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    ∀ b : Fin 48, blockOf062 (9 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (9 : Fin 48) b = 0 :=
  fin48_forall062 (P := fun b : Fin 48 => blockOf062 (9 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (9 : Fin 48) b = 0)
    (fun _ => KWCross097p2.xzero_9_0 h h0 h1) (fun _ => KWCross097p3.xzero_9_1 h h0 h1) (fun _ => KWCross097p0.xzero_9_2 h h0 h1) (fun _ => KWCross097p1.xzero_9_3 h h0 h1) (fun _ => KWCross097p2.xzero_9_4 h h0 h1) (fun _ => KWCross097p3.xzero_9_5 h h0 h1)
    (fun _ => KWCross097p0.xzero_9_6 h h0 h1) (fun _ => KWCross097p1.xzero_9_7 h h0 h1) (fun _ => KWCross097p2.xzero_9_8 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p3.xzero_9_10 h h0 h1) (fun _ => KWCross097p0.xzero_9_11 h h0 h1)
    (fun _ => KWCross097p1.xzero_9_12 h h0 h1) (fun _ => xz_9_13 h h0 h1) (fun _ => KWCross097p3.xzero_9_14 h h0 h1) (fun _ => KWCross097p0.xzero_9_15 h h0 h1) (fun _ => KWCross097p1.xzero_9_16 h h0 h1) (fun _ => KWCross097p2.xzero_9_17 h h0 h1)
    (fun _ => KWCross097p3.xzero_9_18 h h0 h1) (fun _ => KWCross097p0.xzero_9_19 h h0 h1) (fun _ => KWCross097p1.xzero_9_20 h h0 h1) (fun _ => KWCross097p2.xzero_9_21 h h0 h1) (fun _ => KWCross097p3.xzero_9_22 h h0 h1) (fun _ => KWCross097p0.xzero_9_23 h h0 h1)
    (fun _ => KWCross097p1.xzero_9_24 h h0 h1) (fun _ => KWCross097p2.xzero_9_25 h h0 h1) (fun _ => KWCross097p3.xzero_9_26 h h0 h1) (fun _ => KWCross097p0.xzero_9_27 h h0 h1) (fun _ => KWCross097p1.xzero_9_28 h h0 h1) (fun _ => KWCross097p2.xzero_9_29 h h0 h1)
    (fun _ => KWCross097p3.xzero_9_30 h h0 h1) (fun _ => KWCross097p0.xzero_9_31 h h0 h1) (fun _ => KWCross097p1.xzero_9_32 h h0 h1) (fun _ => KWCross097p2.xzero_9_33 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p3.xzero_9_35 h h0 h1)
    (fun _ => KWCross097p0.xzero_9_36 h h0 h1) (fun _ => KWCross097p1.xzero_9_37 h h0 h1) (fun _ => KWCross097p2.xzero_9_38 h h0 h1) (fun _ => xz_9_39 h h0 h1) (fun _ => KWCross097p0.xzero_9_40 h h0 h1) (fun _ => KWCross097p1.xzero_9_41 h h0 h1)
    (fun _ => KWCross097p2.xzero_9_42 h h0 h1) (fun _ => KWCross097p3.xzero_9_43 h h0 h1) (fun _ => KWCross097p0.xzero_9_44 h h0 h1) (fun _ => KWCross097p1.xzero_9_45 h h0 h1) (fun _ => KWCross097p2.xzero_9_46 h h0 h1) (fun _ => KWCross097p3.xzero_9_47 h h0 h1)

theorem row_10 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    ∀ b : Fin 48, blockOf062 (10 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (10 : Fin 48) b = 0 :=
  fin48_forall062 (P := fun b : Fin 48 => blockOf062 (10 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (10 : Fin 48) b = 0)
    (fun _ => KWCross097p0.xzero_10_0 h h0 h1) (fun _ => KWCross097p1.xzero_10_1 h h0 h1) (fun _ => KWCross097p2.xzero_10_2 h h0 h1) (fun _ => KWCross097p3.xzero_10_3 h h0 h1) (fun _ => KWCross097p0.xzero_10_4 h h0 h1) (fun _ => KWCross097p1.xzero_10_5 h h0 h1)
    (fun _ => KWCross097p2.xzero_10_6 h h0 h1) (fun _ => KWCross097p3.xzero_10_7 h h0 h1) (fun _ => KWCross097p0.xzero_10_8 h h0 h1) (fun _ => KWCross097p1.xzero_10_9 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p2.xzero_10_11 h h0 h1)
    (fun _ => KWCross097p3.xzero_10_12 h h0 h1) (fun _ => KWCross097p0.xzero_10_13 h h0 h1) (fun _ => KWCross097p1.xzero_10_14 h h0 h1) (fun _ => xz_10_15 h h0 h1) (fun _ => KWCross097p3.xzero_10_16 h h0 h1) (fun _ => KWCross097p0.xzero_10_17 h h0 h1)
    (fun _ => KWCross097p1.xzero_10_18 h h0 h1) (fun _ => KWCross097p2.xzero_10_19 h h0 h1) (fun _ => KWCross097p3.xzero_10_20 h h0 h1) (fun _ => KWCross097p0.xzero_10_21 h h0 h1) (fun _ => KWCross097p1.xzero_10_22 h h0 h1) (fun _ => KWCross097p2.xzero_10_23 h h0 h1)
    (fun _ => KWCross097p3.xzero_10_24 h h0 h1) (fun _ => KWCross097p0.xzero_10_25 h h0 h1) (fun _ => KWCross097p1.xzero_10_26 h h0 h1) (fun _ => KWCross097p2.xzero_10_27 h h0 h1) (fun _ => KWCross097p3.xzero_10_28 h h0 h1) (fun _ => KWCross097p0.xzero_10_29 h h0 h1)
    (fun _ => KWCross097p1.xzero_10_30 h h0 h1) (fun _ => KWCross097p2.xzero_10_31 h h0 h1) (fun _ => KWCross097p3.xzero_10_32 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p0.xzero_10_34 h h0 h1) (fun _ => KWCross097p1.xzero_10_35 h h0 h1)
    (fun _ => KWCross097p2.xzero_10_36 h h0 h1) (fun _ => xz_10_37 h h0 h1) (fun _ => KWCross097p0.xzero_10_38 h h0 h1) (fun _ => KWCross097p1.xzero_10_39 h h0 h1) (fun _ => KWCross097p2.xzero_10_40 h h0 h1) (fun _ => KWCross097p3.xzero_10_41 h h0 h1)
    (fun _ => KWCross097p0.xzero_10_42 h h0 h1) (fun _ => KWCross097p1.xzero_10_43 h h0 h1) (fun _ => KWCross097p2.xzero_10_44 h h0 h1) (fun _ => KWCross097p3.xzero_10_45 h h0 h1) (fun _ => KWCross097p0.xzero_10_46 h h0 h1) (fun _ => KWCross097p1.xzero_10_47 h h0 h1)

theorem row_11 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    ∀ b : Fin 48, blockOf062 (11 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (11 : Fin 48) b = 0 :=
  fin48_forall062 (P := fun b : Fin 48 => blockOf062 (11 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (11 : Fin 48) b = 0)
    (fun _ => KWCross097p2.xzero_11_0 h h0 h1) (fun _ => KWCross097p3.xzero_11_1 h h0 h1) (fun _ => KWCross097p0.xzero_11_2 h h0 h1) (fun _ => KWCross097p1.xzero_11_3 h h0 h1) (fun _ => xz_11_4 h h0 h1) (fun _ => xz_11_5 h h0 h1)
    (fun _ => KWCross097p0.xzero_11_6 h h0 h1) (fun _ => KWCross097p1.xzero_11_7 h h0 h1) (fun _ => KWCross097p2.xzero_11_8 h h0 h1) (fun _ => KWCross097p3.xzero_11_9 h h0 h1) (fun _ => KWCross097p0.xzero_11_10 h h0 h1) (fun hab => absurd rfl hab)
    (fun _ => KWCross097p1.xzero_11_12 h h0 h1) (fun _ => KWCross097p2.xzero_11_13 h h0 h1) (fun _ => xz_11_14 h h0 h1) (fun _ => KWCross097p0.xzero_11_15 h h0 h1) (fun _ => KWCross097p1.xzero_11_16 h h0 h1) (fun _ => KWCross097p2.xzero_11_17 h h0 h1)
    (fun _ => KWCross097p3.xzero_11_18 h h0 h1) (fun _ => KWCross097p0.xzero_11_19 h h0 h1) (fun _ => KWCross097p1.xzero_11_20 h h0 h1) (fun _ => KWCross097p2.xzero_11_21 h h0 h1) (fun _ => KWCross097p3.xzero_11_22 h h0 h1) (fun _ => KWCross097p0.xzero_11_23 h h0 h1)
    (fun _ => KWCross097p1.xzero_11_24 h h0 h1) (fun _ => KWCross097p2.xzero_11_25 h h0 h1) (fun _ => KWCross097p3.xzero_11_26 h h0 h1) (fun _ => KWCross097p0.xzero_11_27 h h0 h1) (fun _ => KWCross097p1.xzero_11_28 h h0 h1) (fun _ => KWCross097p2.xzero_11_29 h h0 h1)
    (fun _ => KWCross097p3.xzero_11_30 h h0 h1) (fun _ => KWCross097p0.xzero_11_31 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p1.xzero_11_33 h h0 h1) (fun _ => KWCross097p2.xzero_11_34 h h0 h1) (fun _ => KWCross097p3.xzero_11_35 h h0 h1)
    (fun _ => xz_11_36 h h0 h1) (fun _ => KWCross097p1.xzero_11_37 h h0 h1) (fun _ => KWCross097p2.xzero_11_38 h h0 h1) (fun _ => KWCross097p3.xzero_11_39 h h0 h1) (fun _ => KWCross097p0.xzero_11_40 h h0 h1) (fun _ => KWCross097p1.xzero_11_41 h h0 h1)
    (fun _ => KWCross097p2.xzero_11_42 h h0 h1) (fun _ => KWCross097p3.xzero_11_43 h h0 h1) (fun _ => KWCross097p0.xzero_11_44 h h0 h1) (fun _ => KWCross097p1.xzero_11_45 h h0 h1) (fun _ => KWCross097p2.xzero_11_46 h h0 h1) (fun _ => KWCross097p3.xzero_11_47 h h0 h1)

theorem row_12 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    ∀ b : Fin 48, blockOf062 (12 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (12 : Fin 48) b = 0 :=
  fin48_forall062 (P := fun b : Fin 48 => blockOf062 (12 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (12 : Fin 48) b = 0)
    (fun _ => KWCross097p0.xzero_12_0 h h0 h1) (fun _ => KWCross097p1.xzero_12_1 h h0 h1) (fun hab => absurd rfl hab) (fun hab => absurd rfl hab) (fun _ => KWCross097p2.xzero_12_4 h h0 h1) (fun _ => KWCross097p3.xzero_12_5 h h0 h1)
    (fun _ => KWCross097p0.xzero_12_6 h h0 h1) (fun _ => KWCross097p1.xzero_12_7 h h0 h1) (fun _ => xz_12_8 h h0 h1) (fun _ => KWCross097p3.xzero_12_9 h h0 h1) (fun _ => KWCross097p0.xzero_12_10 h h0 h1) (fun _ => KWCross097p1.xzero_12_11 h h0 h1)
    (fun hab => absurd rfl hab) (fun _ => KWCross097p2.xzero_12_13 h h0 h1) (fun _ => KWCross097p3.xzero_12_14 h h0 h1) (fun _ => KWCross097p0.xzero_12_15 h h0 h1) (fun _ => KWCross097p1.xzero_12_16 h h0 h1) (fun _ => KWCross097p2.xzero_12_17 h h0 h1)
    (fun _ => KWCross097p3.xzero_12_18 h h0 h1) (fun _ => KWCross097p0.xzero_12_19 h h0 h1) (fun _ => KWCross097p1.xzero_12_20 h h0 h1) (fun _ => KWCross097p2.xzero_12_21 h h0 h1) (fun _ => KWCross097p3.xzero_12_22 h h0 h1) (fun _ => KWCross097p0.xzero_12_23 h h0 h1)
    (fun _ => KWCross097p1.xzero_12_24 h h0 h1) (fun _ => KWCross097p2.xzero_12_25 h h0 h1) (fun _ => KWCross097p3.xzero_12_26 h h0 h1) (fun _ => KWCross097p0.xzero_12_27 h h0 h1) (fun hab => absurd rfl hab) (fun hab => absurd rfl hab)
    (fun _ => KWCross097p1.xzero_12_30 h h0 h1) (fun _ => KWCross097p2.xzero_12_31 h h0 h1) (fun _ => KWCross097p3.xzero_12_32 h h0 h1) (fun _ => KWCross097p0.xzero_12_33 h h0 h1) (fun _ => KWCross097p1.xzero_12_34 h h0 h1) (fun _ => xz_12_35 h h0 h1)
    (fun _ => KWCross097p3.xzero_12_36 h h0 h1) (fun _ => KWCross097p0.xzero_12_37 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p1.xzero_12_39 h h0 h1) (fun _ => KWCross097p2.xzero_12_40 h h0 h1) (fun _ => KWCross097p3.xzero_12_41 h h0 h1)
    (fun _ => KWCross097p0.xzero_12_42 h h0 h1) (fun _ => KWCross097p1.xzero_12_43 h h0 h1) (fun _ => KWCross097p2.xzero_12_44 h h0 h1) (fun _ => KWCross097p3.xzero_12_45 h h0 h1) (fun _ => KWCross097p0.xzero_12_46 h h0 h1) (fun _ => KWCross097p1.xzero_12_47 h h0 h1)

theorem row_13 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    ∀ b : Fin 48, blockOf062 (13 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (13 : Fin 48) b = 0 :=
  fin48_forall062 (P := fun b : Fin 48 => blockOf062 (13 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (13 : Fin 48) b = 0)
    (fun _ => KWCross097p2.xzero_13_0 h h0 h1) (fun _ => KWCross097p3.xzero_13_1 h h0 h1) (fun _ => KWCross097p0.xzero_13_2 h h0 h1) (fun _ => KWCross097p1.xzero_13_3 h h0 h1) (fun _ => KWCross097p2.xzero_13_4 h h0 h1) (fun _ => KWCross097p3.xzero_13_5 h h0 h1)
    (fun _ => KWCross097p0.xzero_13_6 h h0 h1) (fun _ => KWCross097p1.xzero_13_7 h h0 h1) (fun _ => KWCross097p2.xzero_13_8 h h0 h1) (fun _ => xz_13_9 h h0 h1) (fun _ => KWCross097p0.xzero_13_10 h h0 h1) (fun _ => KWCross097p1.xzero_13_11 h h0 h1)
    (fun _ => KWCross097p2.xzero_13_12 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p3.xzero_13_14 h h0 h1) (fun _ => KWCross097p0.xzero_13_15 h h0 h1) (fun _ => KWCross097p1.xzero_13_16 h h0 h1) (fun _ => KWCross097p2.xzero_13_17 h h0 h1)
    (fun _ => KWCross097p3.xzero_13_18 h h0 h1) (fun _ => KWCross097p0.xzero_13_19 h h0 h1) (fun _ => KWCross097p1.xzero_13_20 h h0 h1) (fun _ => KWCross097p2.xzero_13_21 h h0 h1) (fun _ => KWCross097p3.xzero_13_22 h h0 h1) (fun _ => KWCross097p0.xzero_13_23 h h0 h1)
    (fun _ => KWCross097p1.xzero_13_24 h h0 h1) (fun _ => KWCross097p2.xzero_13_25 h h0 h1) (fun _ => KWCross097p3.xzero_13_26 h h0 h1) (fun _ => KWCross097p0.xzero_13_27 h h0 h1) (fun _ => KWCross097p1.xzero_13_28 h h0 h1) (fun _ => KWCross097p2.xzero_13_29 h h0 h1)
    (fun _ => KWCross097p3.xzero_13_30 h h0 h1) (fun _ => KWCross097p0.xzero_13_31 h h0 h1) (fun _ => KWCross097p1.xzero_13_32 h h0 h1) (fun _ => KWCross097p2.xzero_13_33 h h0 h1) (fun _ => xz_13_34 h h0 h1) (fun _ => KWCross097p0.xzero_13_35 h h0 h1)
    (fun _ => KWCross097p1.xzero_13_36 h h0 h1) (fun _ => KWCross097p2.xzero_13_37 h h0 h1) (fun _ => KWCross097p3.xzero_13_38 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p0.xzero_13_40 h h0 h1) (fun _ => KWCross097p1.xzero_13_41 h h0 h1)
    (fun _ => KWCross097p2.xzero_13_42 h h0 h1) (fun _ => KWCross097p3.xzero_13_43 h h0 h1) (fun _ => KWCross097p0.xzero_13_44 h h0 h1) (fun _ => KWCross097p1.xzero_13_45 h h0 h1) (fun _ => KWCross097p2.xzero_13_46 h h0 h1) (fun _ => KWCross097p3.xzero_13_47 h h0 h1)

theorem row_14 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    ∀ b : Fin 48, blockOf062 (14 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (14 : Fin 48) b = 0 :=
  fin48_forall062 (P := fun b : Fin 48 => blockOf062 (14 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (14 : Fin 48) b = 0)
    (fun _ => KWCross097p0.xzero_14_0 h h0 h1) (fun _ => KWCross097p1.xzero_14_1 h h0 h1) (fun _ => KWCross097p2.xzero_14_2 h h0 h1) (fun _ => KWCross097p3.xzero_14_3 h h0 h1) (fun hab => absurd rfl hab) (fun hab => absurd rfl hab)
    (fun _ => KWCross097p0.xzero_14_6 h h0 h1) (fun _ => KWCross097p1.xzero_14_7 h h0 h1) (fun _ => KWCross097p2.xzero_14_8 h h0 h1) (fun _ => KWCross097p3.xzero_14_9 h h0 h1) (fun _ => KWCross097p0.xzero_14_10 h h0 h1) (fun _ => xz_14_11 h h0 h1)
    (fun _ => KWCross097p2.xzero_14_12 h h0 h1) (fun _ => KWCross097p3.xzero_14_13 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p0.xzero_14_15 h h0 h1) (fun _ => KWCross097p1.xzero_14_16 h h0 h1) (fun _ => KWCross097p2.xzero_14_17 h h0 h1)
    (fun _ => KWCross097p3.xzero_14_18 h h0 h1) (fun _ => KWCross097p0.xzero_14_19 h h0 h1) (fun _ => KWCross097p1.xzero_14_20 h h0 h1) (fun _ => KWCross097p2.xzero_14_21 h h0 h1) (fun _ => KWCross097p3.xzero_14_22 h h0 h1) (fun _ => KWCross097p0.xzero_14_23 h h0 h1)
    (fun _ => KWCross097p1.xzero_14_24 h h0 h1) (fun _ => KWCross097p2.xzero_14_25 h h0 h1) (fun hab => absurd rfl hab) (fun hab => absurd rfl hab) (fun _ => KWCross097p3.xzero_14_28 h h0 h1) (fun _ => KWCross097p0.xzero_14_29 h h0 h1)
    (fun _ => KWCross097p1.xzero_14_30 h h0 h1) (fun _ => KWCross097p2.xzero_14_31 h h0 h1) (fun _ => xz_14_32 h h0 h1) (fun _ => KWCross097p0.xzero_14_33 h h0 h1) (fun _ => KWCross097p1.xzero_14_34 h h0 h1) (fun _ => KWCross097p2.xzero_14_35 h h0 h1)
    (fun hab => absurd rfl hab) (fun _ => KWCross097p3.xzero_14_37 h h0 h1) (fun _ => KWCross097p0.xzero_14_38 h h0 h1) (fun _ => KWCross097p1.xzero_14_39 h h0 h1) (fun _ => KWCross097p2.xzero_14_40 h h0 h1) (fun _ => KWCross097p3.xzero_14_41 h h0 h1)
    (fun _ => KWCross097p0.xzero_14_42 h h0 h1) (fun _ => KWCross097p1.xzero_14_43 h h0 h1) (fun _ => KWCross097p2.xzero_14_44 h h0 h1) (fun _ => KWCross097p3.xzero_14_45 h h0 h1) (fun _ => KWCross097p0.xzero_14_46 h h0 h1) (fun _ => KWCross097p1.xzero_14_47 h h0 h1)

theorem row_15 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    ∀ b : Fin 48, blockOf062 (15 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (15 : Fin 48) b = 0 :=
  fin48_forall062 (P := fun b : Fin 48 => blockOf062 (15 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (15 : Fin 48) b = 0)
    (fun _ => KWCross097p2.xzero_15_0 h h0 h1) (fun _ => KWCross097p3.xzero_15_1 h h0 h1) (fun _ => KWCross097p0.xzero_15_2 h h0 h1) (fun _ => KWCross097p1.xzero_15_3 h h0 h1) (fun _ => KWCross097p2.xzero_15_4 h h0 h1) (fun _ => KWCross097p3.xzero_15_5 h h0 h1)
    (fun _ => KWCross097p0.xzero_15_6 h h0 h1) (fun _ => KWCross097p1.xzero_15_7 h h0 h1) (fun _ => KWCross097p2.xzero_15_8 h h0 h1) (fun _ => KWCross097p3.xzero_15_9 h h0 h1) (fun _ => xz_15_10 h h0 h1) (fun _ => KWCross097p1.xzero_15_11 h h0 h1)
    (fun _ => KWCross097p2.xzero_15_12 h h0 h1) (fun _ => KWCross097p3.xzero_15_13 h h0 h1) (fun _ => KWCross097p0.xzero_15_14 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p1.xzero_15_16 h h0 h1) (fun _ => KWCross097p2.xzero_15_17 h h0 h1)
    (fun _ => KWCross097p3.xzero_15_18 h h0 h1) (fun _ => KWCross097p0.xzero_15_19 h h0 h1) (fun _ => KWCross097p1.xzero_15_20 h h0 h1) (fun _ => KWCross097p2.xzero_15_21 h h0 h1) (fun _ => KWCross097p3.xzero_15_22 h h0 h1) (fun _ => KWCross097p0.xzero_15_23 h h0 h1)
    (fun _ => KWCross097p1.xzero_15_24 h h0 h1) (fun _ => KWCross097p2.xzero_15_25 h h0 h1) (fun _ => KWCross097p3.xzero_15_26 h h0 h1) (fun _ => KWCross097p0.xzero_15_27 h h0 h1) (fun _ => KWCross097p1.xzero_15_28 h h0 h1) (fun _ => KWCross097p2.xzero_15_29 h h0 h1)
    (fun _ => KWCross097p3.xzero_15_30 h h0 h1) (fun _ => KWCross097p0.xzero_15_31 h h0 h1) (fun _ => KWCross097p1.xzero_15_32 h h0 h1) (fun _ => xz_15_33 h h0 h1) (fun _ => KWCross097p3.xzero_15_34 h h0 h1) (fun _ => KWCross097p0.xzero_15_35 h h0 h1)
    (fun _ => KWCross097p1.xzero_15_36 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p2.xzero_15_38 h h0 h1) (fun _ => KWCross097p3.xzero_15_39 h h0 h1) (fun _ => KWCross097p0.xzero_15_40 h h0 h1) (fun _ => KWCross097p1.xzero_15_41 h h0 h1)
    (fun _ => KWCross097p2.xzero_15_42 h h0 h1) (fun _ => KWCross097p3.xzero_15_43 h h0 h1) (fun _ => KWCross097p0.xzero_15_44 h h0 h1) (fun _ => KWCross097p1.xzero_15_45 h h0 h1) (fun _ => KWCross097p2.xzero_15_46 h h0 h1) (fun _ => KWCross097p3.xzero_15_47 h h0 h1)

theorem row_16 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    ∀ b : Fin 48, blockOf062 (16 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (16 : Fin 48) b = 0 :=
  fin48_forall062 (P := fun b : Fin 48 => blockOf062 (16 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (16 : Fin 48) b = 0)
    (fun _ => xz_16_0 h h0 h1) (fun _ => KWCross097p1.xzero_16_1 h h0 h1) (fun _ => KWCross097p2.xzero_16_2 h h0 h1) (fun _ => KWCross097p3.xzero_16_3 h h0 h1) (fun _ => KWCross097p0.xzero_16_4 h h0 h1) (fun _ => KWCross097p1.xzero_16_5 h h0 h1)
    (fun hab => absurd rfl hab) (fun _ => KWCross097p2.xzero_16_7 h h0 h1) (fun _ => KWCross097p3.xzero_16_8 h h0 h1) (fun _ => KWCross097p0.xzero_16_9 h h0 h1) (fun _ => KWCross097p1.xzero_16_10 h h0 h1) (fun _ => KWCross097p2.xzero_16_11 h h0 h1)
    (fun _ => KWCross097p3.xzero_16_12 h h0 h1) (fun _ => KWCross097p0.xzero_16_13 h h0 h1) (fun _ => KWCross097p1.xzero_16_14 h h0 h1) (fun _ => KWCross097p2.xzero_16_15 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p3.xzero_16_17 h h0 h1)
    (fun hab => absurd rfl hab) (fun _ => KWCross097p0.xzero_16_19 h h0 h1) (fun _ => KWCross097p1.xzero_16_20 h h0 h1) (fun _ => KWCross097p2.xzero_16_21 h h0 h1) (fun _ => KWCross097p3.xzero_16_22 h h0 h1) (fun _ => KWCross097p0.xzero_16_23 h h0 h1)
    (fun _ => KWCross097p1.xzero_16_24 h h0 h1) (fun _ => KWCross097p2.xzero_16_25 h h0 h1) (fun _ => KWCross097p3.xzero_16_26 h h0 h1) (fun _ => KWCross097p0.xzero_16_27 h h0 h1) (fun _ => KWCross097p1.xzero_16_28 h h0 h1) (fun _ => KWCross097p2.xzero_16_29 h h0 h1)
    (fun _ => KWCross097p3.xzero_16_30 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p0.xzero_16_32 h h0 h1) (fun _ => KWCross097p1.xzero_16_33 h h0 h1) (fun _ => KWCross097p2.xzero_16_34 h h0 h1) (fun _ => KWCross097p3.xzero_16_35 h h0 h1)
    (fun _ => KWCross097p0.xzero_16_36 h h0 h1) (fun _ => KWCross097p1.xzero_16_37 h h0 h1) (fun _ => KWCross097p2.xzero_16_38 h h0 h1) (fun _ => KWCross097p3.xzero_16_39 h h0 h1) (fun _ => KWCross097p0.xzero_16_40 h h0 h1) (fun _ => KWCross097p1.xzero_16_41 h h0 h1)
    (fun _ => KWCross097p2.xzero_16_42 h h0 h1) (fun _ => KWCross097p3.xzero_16_43 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p0.xzero_16_45 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p1.xzero_16_47 h h0 h1)

theorem row_17 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    ∀ b : Fin 48, blockOf062 (17 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (17 : Fin 48) b = 0 :=
  fin48_forall062 (P := fun b : Fin 48 => blockOf062 (17 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (17 : Fin 48) b = 0)
    (fun _ => KWCross097p2.xzero_17_0 h h0 h1) (fun _ => KWCross097p3.xzero_17_1 h h0 h1) (fun _ => KWCross097p0.xzero_17_2 h h0 h1) (fun _ => KWCross097p1.xzero_17_3 h h0 h1) (fun _ => KWCross097p2.xzero_17_4 h h0 h1) (fun _ => KWCross097p3.xzero_17_5 h h0 h1)
    (fun _ => KWCross097p0.xzero_17_6 h h0 h1) (fun _ => KWCross097p1.xzero_17_7 h h0 h1) (fun _ => KWCross097p2.xzero_17_8 h h0 h1) (fun _ => KWCross097p3.xzero_17_9 h h0 h1) (fun _ => KWCross097p0.xzero_17_10 h h0 h1) (fun _ => KWCross097p1.xzero_17_11 h h0 h1)
    (fun _ => KWCross097p2.xzero_17_12 h h0 h1) (fun _ => KWCross097p3.xzero_17_13 h h0 h1) (fun _ => KWCross097p0.xzero_17_14 h h0 h1) (fun _ => KWCross097p1.xzero_17_15 h h0 h1) (fun _ => KWCross097p2.xzero_17_16 h h0 h1) (fun hab => absurd rfl hab)
    (fun _ => KWCross097p3.xzero_17_18 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p0.xzero_17_20 h h0 h1) (fun _ => KWCross097p1.xzero_17_21 h h0 h1) (fun _ => KWCross097p2.xzero_17_22 h h0 h1) (fun _ => KWCross097p3.xzero_17_23 h h0 h1)
    (fun _ => KWCross097p0.xzero_17_24 h h0 h1) (fun _ => KWCross097p1.xzero_17_25 h h0 h1) (fun _ => KWCross097p2.xzero_17_26 h h0 h1) (fun _ => KWCross097p3.xzero_17_27 h h0 h1) (fun _ => KWCross097p0.xzero_17_28 h h0 h1) (fun _ => KWCross097p1.xzero_17_29 h h0 h1)
    (fun _ => KWCross097p2.xzero_17_30 h h0 h1) (fun _ => KWCross097p3.xzero_17_31 h h0 h1) (fun _ => KWCross097p0.xzero_17_32 h h0 h1) (fun _ => KWCross097p1.xzero_17_33 h h0 h1) (fun _ => KWCross097p2.xzero_17_34 h h0 h1) (fun _ => KWCross097p3.xzero_17_35 h h0 h1)
    (fun _ => KWCross097p0.xzero_17_36 h h0 h1) (fun _ => KWCross097p1.xzero_17_37 h h0 h1) (fun _ => KWCross097p2.xzero_17_38 h h0 h1) (fun _ => KWCross097p3.xzero_17_39 h h0 h1) (fun _ => KWCross097p0.xzero_17_40 h h0 h1) (fun _ => KWCross097p1.xzero_17_41 h h0 h1)
    (fun _ => KWCross097p2.xzero_17_42 h h0 h1) (fun _ => KWCross097p3.xzero_17_43 h h0 h1) (fun _ => KWCross097p0.xzero_17_44 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p1.xzero_17_46 h h0 h1) (fun hab => absurd rfl hab)

theorem row_18 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    ∀ b : Fin 48, blockOf062 (18 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (18 : Fin 48) b = 0 :=
  fin48_forall062 (P := fun b : Fin 48 => blockOf062 (18 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (18 : Fin 48) b = 0)
    (fun _ => xz_18_0 h h0 h1) (fun _ => KWCross097p3.xzero_18_1 h h0 h1) (fun _ => KWCross097p0.xzero_18_2 h h0 h1) (fun _ => KWCross097p1.xzero_18_3 h h0 h1) (fun _ => KWCross097p2.xzero_18_4 h h0 h1) (fun _ => KWCross097p3.xzero_18_5 h h0 h1)
    (fun hab => absurd rfl hab) (fun _ => KWCross097p0.xzero_18_7 h h0 h1) (fun _ => KWCross097p1.xzero_18_8 h h0 h1) (fun _ => KWCross097p2.xzero_18_9 h h0 h1) (fun _ => KWCross097p3.xzero_18_10 h h0 h1) (fun _ => KWCross097p0.xzero_18_11 h h0 h1)
    (fun _ => KWCross097p1.xzero_18_12 h h0 h1) (fun _ => KWCross097p2.xzero_18_13 h h0 h1) (fun _ => KWCross097p3.xzero_18_14 h h0 h1) (fun _ => KWCross097p0.xzero_18_15 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p1.xzero_18_17 h h0 h1)
    (fun hab => absurd rfl hab) (fun _ => KWCross097p2.xzero_18_19 h h0 h1) (fun _ => KWCross097p3.xzero_18_20 h h0 h1) (fun _ => KWCross097p0.xzero_18_21 h h0 h1) (fun _ => KWCross097p1.xzero_18_22 h h0 h1) (fun _ => KWCross097p2.xzero_18_23 h h0 h1)
    (fun _ => KWCross097p3.xzero_18_24 h h0 h1) (fun _ => KWCross097p0.xzero_18_25 h h0 h1) (fun _ => KWCross097p1.xzero_18_26 h h0 h1) (fun _ => KWCross097p2.xzero_18_27 h h0 h1) (fun _ => KWCross097p3.xzero_18_28 h h0 h1) (fun _ => KWCross097p0.xzero_18_29 h h0 h1)
    (fun _ => KWCross097p1.xzero_18_30 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p2.xzero_18_32 h h0 h1) (fun _ => KWCross097p3.xzero_18_33 h h0 h1) (fun _ => KWCross097p0.xzero_18_34 h h0 h1) (fun _ => KWCross097p1.xzero_18_35 h h0 h1)
    (fun _ => KWCross097p2.xzero_18_36 h h0 h1) (fun _ => KWCross097p3.xzero_18_37 h h0 h1) (fun _ => KWCross097p0.xzero_18_38 h h0 h1) (fun _ => KWCross097p1.xzero_18_39 h h0 h1) (fun _ => KWCross097p2.xzero_18_40 h h0 h1) (fun _ => KWCross097p3.xzero_18_41 h h0 h1)
    (fun _ => KWCross097p0.xzero_18_42 h h0 h1) (fun _ => KWCross097p1.xzero_18_43 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p2.xzero_18_45 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p3.xzero_18_47 h h0 h1)

theorem row_19 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    ∀ b : Fin 48, blockOf062 (19 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (19 : Fin 48) b = 0 :=
  fin48_forall062 (P := fun b : Fin 48 => blockOf062 (19 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (19 : Fin 48) b = 0)
    (fun _ => KWCross097p0.xzero_19_0 h h0 h1) (fun _ => KWCross097p1.xzero_19_1 h h0 h1) (fun _ => KWCross097p2.xzero_19_2 h h0 h1) (fun _ => KWCross097p3.xzero_19_3 h h0 h1) (fun _ => KWCross097p0.xzero_19_4 h h0 h1) (fun _ => KWCross097p1.xzero_19_5 h h0 h1)
    (fun _ => KWCross097p2.xzero_19_6 h h0 h1) (fun _ => KWCross097p3.xzero_19_7 h h0 h1) (fun _ => KWCross097p0.xzero_19_8 h h0 h1) (fun _ => KWCross097p1.xzero_19_9 h h0 h1) (fun _ => KWCross097p2.xzero_19_10 h h0 h1) (fun _ => KWCross097p3.xzero_19_11 h h0 h1)
    (fun _ => KWCross097p0.xzero_19_12 h h0 h1) (fun _ => KWCross097p1.xzero_19_13 h h0 h1) (fun _ => KWCross097p2.xzero_19_14 h h0 h1) (fun _ => KWCross097p3.xzero_19_15 h h0 h1) (fun _ => KWCross097p0.xzero_19_16 h h0 h1) (fun hab => absurd rfl hab)
    (fun _ => KWCross097p1.xzero_19_18 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p2.xzero_19_20 h h0 h1) (fun _ => KWCross097p3.xzero_19_21 h h0 h1) (fun _ => KWCross097p0.xzero_19_22 h h0 h1) (fun _ => KWCross097p1.xzero_19_23 h h0 h1)
    (fun _ => KWCross097p2.xzero_19_24 h h0 h1) (fun _ => KWCross097p3.xzero_19_25 h h0 h1) (fun _ => KWCross097p0.xzero_19_26 h h0 h1) (fun _ => KWCross097p1.xzero_19_27 h h0 h1) (fun _ => KWCross097p2.xzero_19_28 h h0 h1) (fun _ => KWCross097p3.xzero_19_29 h h0 h1)
    (fun _ => KWCross097p0.xzero_19_30 h h0 h1) (fun _ => KWCross097p1.xzero_19_31 h h0 h1) (fun _ => KWCross097p2.xzero_19_32 h h0 h1) (fun _ => KWCross097p3.xzero_19_33 h h0 h1) (fun _ => KWCross097p0.xzero_19_34 h h0 h1) (fun _ => KWCross097p1.xzero_19_35 h h0 h1)
    (fun _ => KWCross097p2.xzero_19_36 h h0 h1) (fun _ => KWCross097p3.xzero_19_37 h h0 h1) (fun _ => KWCross097p0.xzero_19_38 h h0 h1) (fun _ => KWCross097p1.xzero_19_39 h h0 h1) (fun _ => KWCross097p2.xzero_19_40 h h0 h1) (fun _ => KWCross097p3.xzero_19_41 h h0 h1)
    (fun _ => KWCross097p0.xzero_19_42 h h0 h1) (fun _ => KWCross097p1.xzero_19_43 h h0 h1) (fun _ => KWCross097p2.xzero_19_44 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p3.xzero_19_46 h h0 h1) (fun hab => absurd rfl hab)

theorem row_20 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    ∀ b : Fin 48, blockOf062 (20 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (20 : Fin 48) b = 0 :=
  fin48_forall062 (P := fun b : Fin 48 => blockOf062 (20 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (20 : Fin 48) b = 0)
    (fun _ => KWCross097p0.xzero_20_0 h h0 h1) (fun _ => xz_20_1 h h0 h1) (fun _ => KWCross097p2.xzero_20_2 h h0 h1) (fun _ => KWCross097p3.xzero_20_3 h h0 h1) (fun _ => KWCross097p0.xzero_20_4 h h0 h1) (fun _ => KWCross097p1.xzero_20_5 h h0 h1)
    (fun _ => KWCross097p2.xzero_20_6 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p3.xzero_20_8 h h0 h1) (fun _ => KWCross097p0.xzero_20_9 h h0 h1) (fun _ => KWCross097p1.xzero_20_10 h h0 h1) (fun _ => KWCross097p2.xzero_20_11 h h0 h1)
    (fun _ => KWCross097p3.xzero_20_12 h h0 h1) (fun _ => KWCross097p0.xzero_20_13 h h0 h1) (fun _ => KWCross097p1.xzero_20_14 h h0 h1) (fun _ => KWCross097p2.xzero_20_15 h h0 h1) (fun _ => KWCross097p3.xzero_20_16 h h0 h1) (fun _ => KWCross097p0.xzero_20_17 h h0 h1)
    (fun _ => KWCross097p1.xzero_20_18 h h0 h1) (fun _ => KWCross097p2.xzero_20_19 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p3.xzero_20_21 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p0.xzero_20_23 h h0 h1)
    (fun _ => KWCross097p1.xzero_20_24 h h0 h1) (fun _ => KWCross097p2.xzero_20_25 h h0 h1) (fun _ => KWCross097p3.xzero_20_26 h h0 h1) (fun _ => KWCross097p0.xzero_20_27 h h0 h1) (fun _ => KWCross097p1.xzero_20_28 h h0 h1) (fun _ => KWCross097p2.xzero_20_29 h h0 h1)
    (fun hab => absurd rfl hab) (fun _ => KWCross097p3.xzero_20_31 h h0 h1) (fun _ => KWCross097p0.xzero_20_32 h h0 h1) (fun _ => KWCross097p1.xzero_20_33 h h0 h1) (fun _ => KWCross097p2.xzero_20_34 h h0 h1) (fun _ => KWCross097p3.xzero_20_35 h h0 h1)
    (fun _ => KWCross097p0.xzero_20_36 h h0 h1) (fun _ => KWCross097p1.xzero_20_37 h h0 h1) (fun _ => KWCross097p2.xzero_20_38 h h0 h1) (fun _ => KWCross097p3.xzero_20_39 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p0.xzero_20_41 h h0 h1)
    (fun hab => absurd rfl hab) (fun _ => KWCross097p1.xzero_20_43 h h0 h1) (fun _ => KWCross097p2.xzero_20_44 h h0 h1) (fun _ => KWCross097p3.xzero_20_45 h h0 h1) (fun _ => KWCross097p0.xzero_20_46 h h0 h1) (fun _ => KWCross097p1.xzero_20_47 h h0 h1)

theorem row_21 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    ∀ b : Fin 48, blockOf062 (21 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (21 : Fin 48) b = 0 :=
  fin48_forall062 (P := fun b : Fin 48 => blockOf062 (21 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (21 : Fin 48) b = 0)
    (fun _ => KWCross097p2.xzero_21_0 h h0 h1) (fun _ => KWCross097p3.xzero_21_1 h h0 h1) (fun _ => KWCross097p0.xzero_21_2 h h0 h1) (fun _ => KWCross097p1.xzero_21_3 h h0 h1) (fun _ => KWCross097p2.xzero_21_4 h h0 h1) (fun _ => KWCross097p3.xzero_21_5 h h0 h1)
    (fun _ => KWCross097p0.xzero_21_6 h h0 h1) (fun _ => KWCross097p1.xzero_21_7 h h0 h1) (fun _ => KWCross097p2.xzero_21_8 h h0 h1) (fun _ => KWCross097p3.xzero_21_9 h h0 h1) (fun _ => KWCross097p0.xzero_21_10 h h0 h1) (fun _ => KWCross097p1.xzero_21_11 h h0 h1)
    (fun _ => KWCross097p2.xzero_21_12 h h0 h1) (fun _ => KWCross097p3.xzero_21_13 h h0 h1) (fun _ => KWCross097p0.xzero_21_14 h h0 h1) (fun _ => KWCross097p1.xzero_21_15 h h0 h1) (fun _ => KWCross097p2.xzero_21_16 h h0 h1) (fun _ => KWCross097p3.xzero_21_17 h h0 h1)
    (fun _ => KWCross097p0.xzero_21_18 h h0 h1) (fun _ => KWCross097p1.xzero_21_19 h h0 h1) (fun _ => KWCross097p2.xzero_21_20 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p3.xzero_21_22 h h0 h1) (fun hab => absurd rfl hab)
    (fun _ => KWCross097p0.xzero_21_24 h h0 h1) (fun _ => KWCross097p1.xzero_21_25 h h0 h1) (fun _ => KWCross097p2.xzero_21_26 h h0 h1) (fun _ => KWCross097p3.xzero_21_27 h h0 h1) (fun _ => KWCross097p0.xzero_21_28 h h0 h1) (fun _ => KWCross097p1.xzero_21_29 h h0 h1)
    (fun _ => KWCross097p2.xzero_21_30 h h0 h1) (fun _ => KWCross097p3.xzero_21_31 h h0 h1) (fun _ => KWCross097p0.xzero_21_32 h h0 h1) (fun _ => KWCross097p1.xzero_21_33 h h0 h1) (fun _ => KWCross097p2.xzero_21_34 h h0 h1) (fun _ => KWCross097p3.xzero_21_35 h h0 h1)
    (fun _ => KWCross097p0.xzero_21_36 h h0 h1) (fun _ => KWCross097p1.xzero_21_37 h h0 h1) (fun _ => KWCross097p2.xzero_21_38 h h0 h1) (fun _ => KWCross097p3.xzero_21_39 h h0 h1) (fun _ => KWCross097p0.xzero_21_40 h h0 h1) (fun hab => absurd rfl hab)
    (fun _ => KWCross097p1.xzero_21_42 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p2.xzero_21_44 h h0 h1) (fun _ => KWCross097p3.xzero_21_45 h h0 h1) (fun _ => KWCross097p0.xzero_21_46 h h0 h1) (fun _ => KWCross097p1.xzero_21_47 h h0 h1)

theorem row_22 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    ∀ b : Fin 48, blockOf062 (22 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (22 : Fin 48) b = 0 :=
  fin48_forall062 (P := fun b : Fin 48 => blockOf062 (22 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (22 : Fin 48) b = 0)
    (fun _ => KWCross097p2.xzero_22_0 h h0 h1) (fun _ => xz_22_1 h h0 h1) (fun _ => KWCross097p0.xzero_22_2 h h0 h1) (fun _ => KWCross097p1.xzero_22_3 h h0 h1) (fun _ => KWCross097p2.xzero_22_4 h h0 h1) (fun _ => KWCross097p3.xzero_22_5 h h0 h1)
    (fun _ => KWCross097p0.xzero_22_6 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p1.xzero_22_8 h h0 h1) (fun _ => KWCross097p2.xzero_22_9 h h0 h1) (fun _ => KWCross097p3.xzero_22_10 h h0 h1) (fun _ => KWCross097p0.xzero_22_11 h h0 h1)
    (fun _ => KWCross097p1.xzero_22_12 h h0 h1) (fun _ => KWCross097p2.xzero_22_13 h h0 h1) (fun _ => KWCross097p3.xzero_22_14 h h0 h1) (fun _ => KWCross097p0.xzero_22_15 h h0 h1) (fun _ => KWCross097p1.xzero_22_16 h h0 h1) (fun _ => KWCross097p2.xzero_22_17 h h0 h1)
    (fun _ => KWCross097p3.xzero_22_18 h h0 h1) (fun _ => KWCross097p0.xzero_22_19 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p1.xzero_22_21 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p2.xzero_22_23 h h0 h1)
    (fun _ => KWCross097p3.xzero_22_24 h h0 h1) (fun _ => KWCross097p0.xzero_22_25 h h0 h1) (fun _ => KWCross097p1.xzero_22_26 h h0 h1) (fun _ => KWCross097p2.xzero_22_27 h h0 h1) (fun _ => KWCross097p3.xzero_22_28 h h0 h1) (fun _ => KWCross097p0.xzero_22_29 h h0 h1)
    (fun hab => absurd rfl hab) (fun _ => KWCross097p1.xzero_22_31 h h0 h1) (fun _ => KWCross097p2.xzero_22_32 h h0 h1) (fun _ => KWCross097p3.xzero_22_33 h h0 h1) (fun _ => KWCross097p0.xzero_22_34 h h0 h1) (fun _ => KWCross097p1.xzero_22_35 h h0 h1)
    (fun _ => KWCross097p2.xzero_22_36 h h0 h1) (fun _ => KWCross097p3.xzero_22_37 h h0 h1) (fun _ => KWCross097p0.xzero_22_38 h h0 h1) (fun _ => KWCross097p1.xzero_22_39 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p2.xzero_22_41 h h0 h1)
    (fun hab => absurd rfl hab) (fun _ => KWCross097p3.xzero_22_43 h h0 h1) (fun _ => KWCross097p0.xzero_22_44 h h0 h1) (fun _ => KWCross097p1.xzero_22_45 h h0 h1) (fun _ => KWCross097p2.xzero_22_46 h h0 h1) (fun _ => KWCross097p3.xzero_22_47 h h0 h1)

theorem row_23 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    ∀ b : Fin 48, blockOf062 (23 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (23 : Fin 48) b = 0 :=
  fin48_forall062 (P := fun b : Fin 48 => blockOf062 (23 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (23 : Fin 48) b = 0)
    (fun _ => KWCross097p0.xzero_23_0 h h0 h1) (fun _ => KWCross097p1.xzero_23_1 h h0 h1) (fun _ => KWCross097p2.xzero_23_2 h h0 h1) (fun _ => KWCross097p3.xzero_23_3 h h0 h1) (fun _ => KWCross097p0.xzero_23_4 h h0 h1) (fun _ => KWCross097p1.xzero_23_5 h h0 h1)
    (fun _ => KWCross097p2.xzero_23_6 h h0 h1) (fun _ => KWCross097p3.xzero_23_7 h h0 h1) (fun _ => KWCross097p0.xzero_23_8 h h0 h1) (fun _ => KWCross097p1.xzero_23_9 h h0 h1) (fun _ => KWCross097p2.xzero_23_10 h h0 h1) (fun _ => KWCross097p3.xzero_23_11 h h0 h1)
    (fun _ => KWCross097p0.xzero_23_12 h h0 h1) (fun _ => KWCross097p1.xzero_23_13 h h0 h1) (fun _ => KWCross097p2.xzero_23_14 h h0 h1) (fun _ => KWCross097p3.xzero_23_15 h h0 h1) (fun _ => KWCross097p0.xzero_23_16 h h0 h1) (fun _ => KWCross097p1.xzero_23_17 h h0 h1)
    (fun _ => KWCross097p2.xzero_23_18 h h0 h1) (fun _ => KWCross097p3.xzero_23_19 h h0 h1) (fun _ => KWCross097p0.xzero_23_20 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p1.xzero_23_22 h h0 h1) (fun hab => absurd rfl hab)
    (fun _ => KWCross097p2.xzero_23_24 h h0 h1) (fun _ => KWCross097p3.xzero_23_25 h h0 h1) (fun _ => KWCross097p0.xzero_23_26 h h0 h1) (fun _ => KWCross097p1.xzero_23_27 h h0 h1) (fun _ => KWCross097p2.xzero_23_28 h h0 h1) (fun _ => KWCross097p3.xzero_23_29 h h0 h1)
    (fun _ => KWCross097p0.xzero_23_30 h h0 h1) (fun _ => KWCross097p1.xzero_23_31 h h0 h1) (fun _ => KWCross097p2.xzero_23_32 h h0 h1) (fun _ => KWCross097p3.xzero_23_33 h h0 h1) (fun _ => KWCross097p0.xzero_23_34 h h0 h1) (fun _ => KWCross097p1.xzero_23_35 h h0 h1)
    (fun _ => KWCross097p2.xzero_23_36 h h0 h1) (fun _ => KWCross097p3.xzero_23_37 h h0 h1) (fun _ => KWCross097p0.xzero_23_38 h h0 h1) (fun _ => KWCross097p1.xzero_23_39 h h0 h1) (fun _ => KWCross097p2.xzero_23_40 h h0 h1) (fun hab => absurd rfl hab)
    (fun _ => KWCross097p3.xzero_23_42 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p0.xzero_23_44 h h0 h1) (fun _ => KWCross097p1.xzero_23_45 h h0 h1) (fun _ => KWCross097p2.xzero_23_46 h h0 h1) (fun _ => KWCross097p3.xzero_23_47 h h0 h1)

theorem row_24 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    ∀ b : Fin 48, blockOf062 (24 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (24 : Fin 48) b = 0 :=
  fin48_forall062 (P := fun b : Fin 48 => blockOf062 (24 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (24 : Fin 48) b = 0)
    (fun _ => KWCross097p0.xzero_24_0 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p1.xzero_24_2 h h0 h1) (fun _ => KWCross097p2.xzero_24_3 h h0 h1) (fun _ => KWCross097p3.xzero_24_4 h h0 h1) (fun _ => KWCross097p0.xzero_24_5 h h0 h1)
    (fun _ => KWCross097p1.xzero_24_6 h h0 h1) (fun _ => xz_24_7 h h0 h1) (fun _ => KWCross097p3.xzero_24_8 h h0 h1) (fun _ => KWCross097p0.xzero_24_9 h h0 h1) (fun _ => KWCross097p1.xzero_24_10 h h0 h1) (fun _ => KWCross097p2.xzero_24_11 h h0 h1)
    (fun _ => KWCross097p3.xzero_24_12 h h0 h1) (fun _ => KWCross097p0.xzero_24_13 h h0 h1) (fun _ => KWCross097p1.xzero_24_14 h h0 h1) (fun _ => KWCross097p2.xzero_24_15 h h0 h1) (fun _ => KWCross097p3.xzero_24_16 h h0 h1) (fun _ => KWCross097p0.xzero_24_17 h h0 h1)
    (fun _ => KWCross097p1.xzero_24_18 h h0 h1) (fun _ => KWCross097p2.xzero_24_19 h h0 h1) (fun _ => KWCross097p3.xzero_24_20 h h0 h1) (fun _ => KWCross097p0.xzero_24_21 h h0 h1) (fun _ => KWCross097p1.xzero_24_22 h h0 h1) (fun _ => KWCross097p2.xzero_24_23 h h0 h1)
    (fun hab => absurd rfl hab) (fun _ => KWCross097p3.xzero_24_25 h h0 h1) (fun _ => KWCross097p0.xzero_24_26 h h0 h1) (fun _ => KWCross097p1.xzero_24_27 h h0 h1) (fun _ => KWCross097p2.xzero_24_28 h h0 h1) (fun _ => KWCross097p3.xzero_24_29 h h0 h1)
    (fun _ => KWCross097p0.xzero_24_30 h h0 h1) (fun _ => KWCross097p1.xzero_24_31 h h0 h1) (fun _ => KWCross097p2.xzero_24_32 h h0 h1) (fun _ => KWCross097p3.xzero_24_33 h h0 h1) (fun _ => KWCross097p0.xzero_24_34 h h0 h1) (fun _ => KWCross097p1.xzero_24_35 h h0 h1)
    (fun _ => KWCross097p2.xzero_24_36 h h0 h1) (fun _ => KWCross097p3.xzero_24_37 h h0 h1) (fun _ => KWCross097p0.xzero_24_38 h h0 h1) (fun _ => KWCross097p1.xzero_24_39 h h0 h1) (fun _ => xz_24_40 h h0 h1) (fun _ => KWCross097p3.xzero_24_41 h h0 h1)
    (fun _ => xz_24_42 h h0 h1) (fun _ => KWCross097p1.xzero_24_43 h h0 h1) (fun _ => KWCross097p2.xzero_24_44 h h0 h1) (fun _ => KWCross097p3.xzero_24_45 h h0 h1) (fun _ => KWCross097p0.xzero_24_46 h h0 h1) (fun _ => KWCross097p1.xzero_24_47 h h0 h1)

theorem row_25 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    ∀ b : Fin 48, blockOf062 (25 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (25 : Fin 48) b = 0 :=
  fin48_forall062 (P := fun b : Fin 48 => blockOf062 (25 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (25 : Fin 48) b = 0)
    (fun hab => absurd rfl hab) (fun _ => KWCross097p2.xzero_25_1 h h0 h1) (fun _ => KWCross097p3.xzero_25_2 h h0 h1) (fun _ => KWCross097p0.xzero_25_3 h h0 h1) (fun _ => KWCross097p1.xzero_25_4 h h0 h1) (fun _ => KWCross097p2.xzero_25_5 h h0 h1)
    (fun _ => xz_25_6 h h0 h1) (fun _ => KWCross097p0.xzero_25_7 h h0 h1) (fun _ => KWCross097p1.xzero_25_8 h h0 h1) (fun _ => KWCross097p2.xzero_25_9 h h0 h1) (fun _ => KWCross097p3.xzero_25_10 h h0 h1) (fun _ => KWCross097p0.xzero_25_11 h h0 h1)
    (fun _ => KWCross097p1.xzero_25_12 h h0 h1) (fun _ => KWCross097p2.xzero_25_13 h h0 h1) (fun _ => KWCross097p3.xzero_25_14 h h0 h1) (fun _ => KWCross097p0.xzero_25_15 h h0 h1) (fun _ => KWCross097p1.xzero_25_16 h h0 h1) (fun _ => KWCross097p2.xzero_25_17 h h0 h1)
    (fun _ => KWCross097p3.xzero_25_18 h h0 h1) (fun _ => KWCross097p0.xzero_25_19 h h0 h1) (fun _ => KWCross097p1.xzero_25_20 h h0 h1) (fun _ => KWCross097p2.xzero_25_21 h h0 h1) (fun _ => KWCross097p3.xzero_25_22 h h0 h1) (fun _ => KWCross097p0.xzero_25_23 h h0 h1)
    (fun _ => KWCross097p1.xzero_25_24 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p2.xzero_25_26 h h0 h1) (fun _ => KWCross097p3.xzero_25_27 h h0 h1) (fun _ => KWCross097p0.xzero_25_28 h h0 h1) (fun _ => KWCross097p1.xzero_25_29 h h0 h1)
    (fun _ => KWCross097p2.xzero_25_30 h h0 h1) (fun _ => KWCross097p3.xzero_25_31 h h0 h1) (fun _ => KWCross097p0.xzero_25_32 h h0 h1) (fun _ => KWCross097p1.xzero_25_33 h h0 h1) (fun _ => KWCross097p2.xzero_25_34 h h0 h1) (fun _ => KWCross097p3.xzero_25_35 h h0 h1)
    (fun _ => KWCross097p0.xzero_25_36 h h0 h1) (fun _ => KWCross097p1.xzero_25_37 h h0 h1) (fun _ => KWCross097p2.xzero_25_38 h h0 h1) (fun _ => KWCross097p3.xzero_25_39 h h0 h1) (fun _ => KWCross097p0.xzero_25_40 h h0 h1) (fun _ => KWCross097p1.xzero_25_41 h h0 h1)
    (fun _ => KWCross097p2.xzero_25_42 h h0 h1) (fun _ => KWCross097p3.xzero_25_43 h h0 h1) (fun _ => xz_25_44 h h0 h1) (fun _ => KWCross097p1.xzero_25_45 h h0 h1) (fun _ => xz_25_46 h h0 h1) (fun _ => KWCross097p3.xzero_25_47 h h0 h1)

theorem row_26 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    ∀ b : Fin 48, blockOf062 (26 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (26 : Fin 48) b = 0 :=
  fin48_forall062 (P := fun b : Fin 48 => blockOf062 (26 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (26 : Fin 48) b = 0)
    (fun _ => KWCross097p0.xzero_26_0 h h0 h1) (fun _ => KWCross097p1.xzero_26_1 h h0 h1) (fun _ => KWCross097p2.xzero_26_2 h h0 h1) (fun _ => KWCross097p3.xzero_26_3 h h0 h1) (fun hab => absurd rfl hab) (fun hab => absurd rfl hab)
    (fun _ => KWCross097p0.xzero_26_6 h h0 h1) (fun _ => KWCross097p1.xzero_26_7 h h0 h1) (fun _ => KWCross097p2.xzero_26_8 h h0 h1) (fun _ => KWCross097p3.xzero_26_9 h h0 h1) (fun _ => KWCross097p0.xzero_26_10 h h0 h1) (fun _ => KWCross097p1.xzero_26_11 h h0 h1)
    (fun _ => KWCross097p2.xzero_26_12 h h0 h1) (fun _ => KWCross097p3.xzero_26_13 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p0.xzero_26_15 h h0 h1) (fun _ => KWCross097p1.xzero_26_16 h h0 h1) (fun _ => KWCross097p2.xzero_26_17 h h0 h1)
    (fun _ => KWCross097p3.xzero_26_18 h h0 h1) (fun _ => KWCross097p0.xzero_26_19 h h0 h1) (fun _ => KWCross097p1.xzero_26_20 h h0 h1) (fun _ => KWCross097p2.xzero_26_21 h h0 h1) (fun _ => KWCross097p3.xzero_26_22 h h0 h1) (fun _ => KWCross097p0.xzero_26_23 h h0 h1)
    (fun _ => KWCross097p1.xzero_26_24 h h0 h1) (fun _ => KWCross097p2.xzero_26_25 h h0 h1) (fun hab => absurd rfl hab) (fun hab => absurd rfl hab) (fun _ => KWCross097p3.xzero_26_28 h h0 h1) (fun _ => KWCross097p0.xzero_26_29 h h0 h1)
    (fun _ => KWCross097p1.xzero_26_30 h h0 h1) (fun _ => KWCross097p2.xzero_26_31 h h0 h1) (fun _ => xz_26_32 h h0 h1) (fun _ => KWCross097p0.xzero_26_33 h h0 h1) (fun _ => KWCross097p1.xzero_26_34 h h0 h1) (fun _ => KWCross097p2.xzero_26_35 h h0 h1)
    (fun hab => absurd rfl hab) (fun _ => KWCross097p3.xzero_26_37 h h0 h1) (fun _ => KWCross097p0.xzero_26_38 h h0 h1) (fun _ => KWCross097p1.xzero_26_39 h h0 h1) (fun _ => KWCross097p2.xzero_26_40 h h0 h1) (fun _ => KWCross097p3.xzero_26_41 h h0 h1)
    (fun _ => KWCross097p0.xzero_26_42 h h0 h1) (fun _ => KWCross097p1.xzero_26_43 h h0 h1) (fun _ => KWCross097p2.xzero_26_44 h h0 h1) (fun _ => KWCross097p3.xzero_26_45 h h0 h1) (fun _ => KWCross097p0.xzero_26_46 h h0 h1) (fun _ => KWCross097p1.xzero_26_47 h h0 h1)

theorem row_27 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    ∀ b : Fin 48, blockOf062 (27 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (27 : Fin 48) b = 0 :=
  fin48_forall062 (P := fun b : Fin 48 => blockOf062 (27 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (27 : Fin 48) b = 0)
    (fun _ => KWCross097p2.xzero_27_0 h h0 h1) (fun _ => KWCross097p3.xzero_27_1 h h0 h1) (fun _ => KWCross097p0.xzero_27_2 h h0 h1) (fun _ => KWCross097p1.xzero_27_3 h h0 h1) (fun hab => absurd rfl hab) (fun hab => absurd rfl hab)
    (fun _ => KWCross097p2.xzero_27_6 h h0 h1) (fun _ => KWCross097p3.xzero_27_7 h h0 h1) (fun _ => KWCross097p0.xzero_27_8 h h0 h1) (fun _ => KWCross097p1.xzero_27_9 h h0 h1) (fun _ => KWCross097p2.xzero_27_10 h h0 h1) (fun _ => KWCross097p3.xzero_27_11 h h0 h1)
    (fun _ => KWCross097p0.xzero_27_12 h h0 h1) (fun _ => KWCross097p1.xzero_27_13 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p2.xzero_27_15 h h0 h1) (fun _ => KWCross097p3.xzero_27_16 h h0 h1) (fun _ => KWCross097p0.xzero_27_17 h h0 h1)
    (fun _ => KWCross097p1.xzero_27_18 h h0 h1) (fun _ => KWCross097p2.xzero_27_19 h h0 h1) (fun _ => KWCross097p3.xzero_27_20 h h0 h1) (fun _ => KWCross097p0.xzero_27_21 h h0 h1) (fun _ => KWCross097p1.xzero_27_22 h h0 h1) (fun _ => KWCross097p2.xzero_27_23 h h0 h1)
    (fun _ => KWCross097p3.xzero_27_24 h h0 h1) (fun _ => KWCross097p0.xzero_27_25 h h0 h1) (fun hab => absurd rfl hab) (fun hab => absurd rfl hab) (fun _ => KWCross097p1.xzero_27_28 h h0 h1) (fun _ => KWCross097p2.xzero_27_29 h h0 h1)
    (fun _ => KWCross097p3.xzero_27_30 h h0 h1) (fun _ => KWCross097p0.xzero_27_31 h h0 h1) (fun _ => xz_27_32 h h0 h1) (fun _ => KWCross097p2.xzero_27_33 h h0 h1) (fun _ => KWCross097p3.xzero_27_34 h h0 h1) (fun _ => KWCross097p0.xzero_27_35 h h0 h1)
    (fun hab => absurd rfl hab) (fun _ => KWCross097p1.xzero_27_37 h h0 h1) (fun _ => KWCross097p2.xzero_27_38 h h0 h1) (fun _ => KWCross097p3.xzero_27_39 h h0 h1) (fun _ => KWCross097p0.xzero_27_40 h h0 h1) (fun _ => KWCross097p1.xzero_27_41 h h0 h1)
    (fun _ => KWCross097p2.xzero_27_42 h h0 h1) (fun _ => KWCross097p3.xzero_27_43 h h0 h1) (fun _ => KWCross097p0.xzero_27_44 h h0 h1) (fun _ => KWCross097p1.xzero_27_45 h h0 h1) (fun _ => KWCross097p2.xzero_27_46 h h0 h1) (fun _ => KWCross097p3.xzero_27_47 h h0 h1)

theorem row_28 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    ∀ b : Fin 48, blockOf062 (28 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (28 : Fin 48) b = 0 :=
  fin48_forall062 (P := fun b : Fin 48 => blockOf062 (28 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (28 : Fin 48) b = 0)
    (fun _ => KWCross097p0.xzero_28_0 h h0 h1) (fun _ => KWCross097p1.xzero_28_1 h h0 h1) (fun hab => absurd rfl hab) (fun hab => absurd rfl hab) (fun _ => KWCross097p2.xzero_28_4 h h0 h1) (fun _ => KWCross097p3.xzero_28_5 h h0 h1)
    (fun _ => KWCross097p0.xzero_28_6 h h0 h1) (fun _ => KWCross097p1.xzero_28_7 h h0 h1) (fun _ => KWCross097p2.xzero_28_8 h h0 h1) (fun _ => KWCross097p3.xzero_28_9 h h0 h1) (fun _ => KWCross097p0.xzero_28_10 h h0 h1) (fun _ => KWCross097p1.xzero_28_11 h h0 h1)
    (fun hab => absurd rfl hab) (fun _ => KWCross097p2.xzero_28_13 h h0 h1) (fun _ => KWCross097p3.xzero_28_14 h h0 h1) (fun _ => KWCross097p0.xzero_28_15 h h0 h1) (fun _ => KWCross097p1.xzero_28_16 h h0 h1) (fun _ => KWCross097p2.xzero_28_17 h h0 h1)
    (fun _ => KWCross097p3.xzero_28_18 h h0 h1) (fun _ => KWCross097p0.xzero_28_19 h h0 h1) (fun _ => KWCross097p1.xzero_28_20 h h0 h1) (fun _ => KWCross097p2.xzero_28_21 h h0 h1) (fun _ => KWCross097p3.xzero_28_22 h h0 h1) (fun _ => KWCross097p0.xzero_28_23 h h0 h1)
    (fun _ => KWCross097p1.xzero_28_24 h h0 h1) (fun _ => KWCross097p2.xzero_28_25 h h0 h1) (fun _ => KWCross097p3.xzero_28_26 h h0 h1) (fun _ => KWCross097p0.xzero_28_27 h h0 h1) (fun hab => absurd rfl hab) (fun hab => absurd rfl hab)
    (fun _ => KWCross097p1.xzero_28_30 h h0 h1) (fun _ => KWCross097p2.xzero_28_31 h h0 h1) (fun _ => KWCross097p3.xzero_28_32 h h0 h1) (fun _ => KWCross097p0.xzero_28_33 h h0 h1) (fun _ => KWCross097p1.xzero_28_34 h h0 h1) (fun _ => xz_28_35 h h0 h1)
    (fun _ => KWCross097p3.xzero_28_36 h h0 h1) (fun _ => KWCross097p0.xzero_28_37 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p1.xzero_28_39 h h0 h1) (fun _ => KWCross097p2.xzero_28_40 h h0 h1) (fun _ => KWCross097p3.xzero_28_41 h h0 h1)
    (fun _ => KWCross097p0.xzero_28_42 h h0 h1) (fun _ => KWCross097p1.xzero_28_43 h h0 h1) (fun _ => KWCross097p2.xzero_28_44 h h0 h1) (fun _ => KWCross097p3.xzero_28_45 h h0 h1) (fun _ => KWCross097p0.xzero_28_46 h h0 h1) (fun _ => KWCross097p1.xzero_28_47 h h0 h1)

theorem row_29 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    ∀ b : Fin 48, blockOf062 (29 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (29 : Fin 48) b = 0 :=
  fin48_forall062 (P := fun b : Fin 48 => blockOf062 (29 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (29 : Fin 48) b = 0)
    (fun _ => KWCross097p2.xzero_29_0 h h0 h1) (fun _ => KWCross097p3.xzero_29_1 h h0 h1) (fun hab => absurd rfl hab) (fun hab => absurd rfl hab) (fun _ => KWCross097p0.xzero_29_4 h h0 h1) (fun _ => KWCross097p1.xzero_29_5 h h0 h1)
    (fun _ => KWCross097p2.xzero_29_6 h h0 h1) (fun _ => KWCross097p3.xzero_29_7 h h0 h1) (fun _ => KWCross097p0.xzero_29_8 h h0 h1) (fun _ => KWCross097p1.xzero_29_9 h h0 h1) (fun _ => KWCross097p2.xzero_29_10 h h0 h1) (fun _ => KWCross097p3.xzero_29_11 h h0 h1)
    (fun hab => absurd rfl hab) (fun _ => KWCross097p0.xzero_29_13 h h0 h1) (fun _ => KWCross097p1.xzero_29_14 h h0 h1) (fun _ => KWCross097p2.xzero_29_15 h h0 h1) (fun _ => KWCross097p3.xzero_29_16 h h0 h1) (fun _ => KWCross097p0.xzero_29_17 h h0 h1)
    (fun _ => KWCross097p1.xzero_29_18 h h0 h1) (fun _ => KWCross097p2.xzero_29_19 h h0 h1) (fun _ => KWCross097p3.xzero_29_20 h h0 h1) (fun _ => KWCross097p0.xzero_29_21 h h0 h1) (fun _ => KWCross097p1.xzero_29_22 h h0 h1) (fun _ => KWCross097p2.xzero_29_23 h h0 h1)
    (fun _ => KWCross097p3.xzero_29_24 h h0 h1) (fun _ => KWCross097p0.xzero_29_25 h h0 h1) (fun _ => KWCross097p1.xzero_29_26 h h0 h1) (fun _ => KWCross097p2.xzero_29_27 h h0 h1) (fun hab => absurd rfl hab) (fun hab => absurd rfl hab)
    (fun _ => KWCross097p3.xzero_29_30 h h0 h1) (fun _ => KWCross097p0.xzero_29_31 h h0 h1) (fun _ => KWCross097p1.xzero_29_32 h h0 h1) (fun _ => KWCross097p2.xzero_29_33 h h0 h1) (fun _ => KWCross097p3.xzero_29_34 h h0 h1) (fun _ => xz_29_35 h h0 h1)
    (fun _ => KWCross097p1.xzero_29_36 h h0 h1) (fun _ => KWCross097p2.xzero_29_37 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p3.xzero_29_39 h h0 h1) (fun _ => KWCross097p0.xzero_29_40 h h0 h1) (fun _ => KWCross097p1.xzero_29_41 h h0 h1)
    (fun _ => KWCross097p2.xzero_29_42 h h0 h1) (fun _ => KWCross097p3.xzero_29_43 h h0 h1) (fun _ => KWCross097p0.xzero_29_44 h h0 h1) (fun _ => KWCross097p1.xzero_29_45 h h0 h1) (fun _ => KWCross097p2.xzero_29_46 h h0 h1) (fun _ => KWCross097p3.xzero_29_47 h h0 h1)

theorem row_30 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    ∀ b : Fin 48, blockOf062 (30 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (30 : Fin 48) b = 0 :=
  fin48_forall062 (P := fun b : Fin 48 => blockOf062 (30 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (30 : Fin 48) b = 0)
    (fun _ => KWCross097p0.xzero_30_0 h h0 h1) (fun _ => xz_30_1 h h0 h1) (fun _ => KWCross097p2.xzero_30_2 h h0 h1) (fun _ => KWCross097p3.xzero_30_3 h h0 h1) (fun _ => KWCross097p0.xzero_30_4 h h0 h1) (fun _ => KWCross097p1.xzero_30_5 h h0 h1)
    (fun _ => KWCross097p2.xzero_30_6 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p3.xzero_30_8 h h0 h1) (fun _ => KWCross097p0.xzero_30_9 h h0 h1) (fun _ => KWCross097p1.xzero_30_10 h h0 h1) (fun _ => KWCross097p2.xzero_30_11 h h0 h1)
    (fun _ => KWCross097p3.xzero_30_12 h h0 h1) (fun _ => KWCross097p0.xzero_30_13 h h0 h1) (fun _ => KWCross097p1.xzero_30_14 h h0 h1) (fun _ => KWCross097p2.xzero_30_15 h h0 h1) (fun _ => KWCross097p3.xzero_30_16 h h0 h1) (fun _ => KWCross097p0.xzero_30_17 h h0 h1)
    (fun _ => KWCross097p1.xzero_30_18 h h0 h1) (fun _ => KWCross097p2.xzero_30_19 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p3.xzero_30_21 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p0.xzero_30_23 h h0 h1)
    (fun _ => xz_30_24 h h0 h1) (fun _ => KWCross097p2.xzero_30_25 h h0 h1) (fun _ => KWCross097p3.xzero_30_26 h h0 h1) (fun _ => KWCross097p0.xzero_30_27 h h0 h1) (fun _ => KWCross097p1.xzero_30_28 h h0 h1) (fun _ => KWCross097p2.xzero_30_29 h h0 h1)
    (fun hab => absurd rfl hab) (fun _ => KWCross097p3.xzero_30_31 h h0 h1) (fun _ => KWCross097p0.xzero_30_32 h h0 h1) (fun _ => KWCross097p1.xzero_30_33 h h0 h1) (fun _ => KWCross097p2.xzero_30_34 h h0 h1) (fun _ => KWCross097p3.xzero_30_35 h h0 h1)
    (fun _ => KWCross097p0.xzero_30_36 h h0 h1) (fun _ => KWCross097p1.xzero_30_37 h h0 h1) (fun _ => KWCross097p2.xzero_30_38 h h0 h1) (fun _ => KWCross097p3.xzero_30_39 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p0.xzero_30_41 h h0 h1)
    (fun hab => absurd rfl hab) (fun _ => KWCross097p1.xzero_30_43 h h0 h1) (fun _ => KWCross097p2.xzero_30_44 h h0 h1) (fun _ => KWCross097p3.xzero_30_45 h h0 h1) (fun _ => KWCross097p0.xzero_30_46 h h0 h1) (fun _ => KWCross097p1.xzero_30_47 h h0 h1)

theorem row_31 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    ∀ b : Fin 48, blockOf062 (31 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (31 : Fin 48) b = 0 :=
  fin48_forall062 (P := fun b : Fin 48 => blockOf062 (31 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (31 : Fin 48) b = 0)
    (fun _ => xz_31_0 h h0 h1) (fun _ => KWCross097p3.xzero_31_1 h h0 h1) (fun _ => KWCross097p0.xzero_31_2 h h0 h1) (fun _ => KWCross097p1.xzero_31_3 h h0 h1) (fun _ => KWCross097p2.xzero_31_4 h h0 h1) (fun _ => KWCross097p3.xzero_31_5 h h0 h1)
    (fun hab => absurd rfl hab) (fun _ => KWCross097p0.xzero_31_7 h h0 h1) (fun _ => KWCross097p1.xzero_31_8 h h0 h1) (fun _ => KWCross097p2.xzero_31_9 h h0 h1) (fun _ => KWCross097p3.xzero_31_10 h h0 h1) (fun _ => KWCross097p0.xzero_31_11 h h0 h1)
    (fun _ => KWCross097p1.xzero_31_12 h h0 h1) (fun _ => KWCross097p2.xzero_31_13 h h0 h1) (fun _ => KWCross097p3.xzero_31_14 h h0 h1) (fun _ => KWCross097p0.xzero_31_15 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p1.xzero_31_17 h h0 h1)
    (fun hab => absurd rfl hab) (fun _ => KWCross097p2.xzero_31_19 h h0 h1) (fun _ => KWCross097p3.xzero_31_20 h h0 h1) (fun _ => KWCross097p0.xzero_31_21 h h0 h1) (fun _ => KWCross097p1.xzero_31_22 h h0 h1) (fun _ => KWCross097p2.xzero_31_23 h h0 h1)
    (fun _ => KWCross097p3.xzero_31_24 h h0 h1) (fun _ => xz_31_25 h h0 h1) (fun _ => KWCross097p1.xzero_31_26 h h0 h1) (fun _ => KWCross097p2.xzero_31_27 h h0 h1) (fun _ => KWCross097p3.xzero_31_28 h h0 h1) (fun _ => KWCross097p0.xzero_31_29 h h0 h1)
    (fun _ => KWCross097p1.xzero_31_30 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p2.xzero_31_32 h h0 h1) (fun _ => KWCross097p3.xzero_31_33 h h0 h1) (fun _ => KWCross097p0.xzero_31_34 h h0 h1) (fun _ => KWCross097p1.xzero_31_35 h h0 h1)
    (fun _ => KWCross097p2.xzero_31_36 h h0 h1) (fun _ => KWCross097p3.xzero_31_37 h h0 h1) (fun _ => KWCross097p0.xzero_31_38 h h0 h1) (fun _ => KWCross097p1.xzero_31_39 h h0 h1) (fun _ => KWCross097p2.xzero_31_40 h h0 h1) (fun _ => KWCross097p3.xzero_31_41 h h0 h1)
    (fun _ => KWCross097p0.xzero_31_42 h h0 h1) (fun _ => KWCross097p1.xzero_31_43 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p2.xzero_31_45 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p3.xzero_31_47 h h0 h1)

theorem row_32 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    ∀ b : Fin 48, blockOf062 (32 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (32 : Fin 48) b = 0 :=
  fin48_forall062 (P := fun b : Fin 48 => blockOf062 (32 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (32 : Fin 48) b = 0)
    (fun _ => KWCross097p0.xzero_32_0 h h0 h1) (fun _ => KWCross097p1.xzero_32_1 h h0 h1) (fun _ => KWCross097p2.xzero_32_2 h h0 h1) (fun _ => KWCross097p3.xzero_32_3 h h0 h1) (fun _ => KWCross097p0.xzero_32_4 h h0 h1) (fun _ => KWCross097p1.xzero_32_5 h h0 h1)
    (fun _ => KWCross097p2.xzero_32_6 h h0 h1) (fun _ => KWCross097p3.xzero_32_7 h h0 h1) (fun _ => KWCross097p0.xzero_32_8 h h0 h1) (fun _ => KWCross097p1.xzero_32_9 h h0 h1) (fun _ => KWCross097p2.xzero_32_10 h h0 h1) (fun hab => absurd rfl hab)
    (fun _ => KWCross097p3.xzero_32_12 h h0 h1) (fun _ => KWCross097p0.xzero_32_13 h h0 h1) (fun _ => xz_32_14 h h0 h1) (fun _ => KWCross097p2.xzero_32_15 h h0 h1) (fun _ => KWCross097p3.xzero_32_16 h h0 h1) (fun _ => KWCross097p0.xzero_32_17 h h0 h1)
    (fun _ => KWCross097p1.xzero_32_18 h h0 h1) (fun _ => KWCross097p2.xzero_32_19 h h0 h1) (fun _ => KWCross097p3.xzero_32_20 h h0 h1) (fun _ => KWCross097p0.xzero_32_21 h h0 h1) (fun _ => KWCross097p1.xzero_32_22 h h0 h1) (fun _ => KWCross097p2.xzero_32_23 h h0 h1)
    (fun _ => KWCross097p3.xzero_32_24 h h0 h1) (fun _ => KWCross097p0.xzero_32_25 h h0 h1) (fun _ => xz_32_26 h h0 h1) (fun _ => xz_32_27 h h0 h1) (fun _ => KWCross097p3.xzero_32_28 h h0 h1) (fun _ => KWCross097p0.xzero_32_29 h h0 h1)
    (fun _ => KWCross097p1.xzero_32_30 h h0 h1) (fun _ => KWCross097p2.xzero_32_31 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p3.xzero_32_33 h h0 h1) (fun _ => KWCross097p0.xzero_32_34 h h0 h1) (fun _ => KWCross097p1.xzero_32_35 h h0 h1)
    (fun _ => xz_32_36 h h0 h1) (fun _ => KWCross097p3.xzero_32_37 h h0 h1) (fun _ => KWCross097p0.xzero_32_38 h h0 h1) (fun _ => KWCross097p1.xzero_32_39 h h0 h1) (fun _ => KWCross097p2.xzero_32_40 h h0 h1) (fun _ => KWCross097p3.xzero_32_41 h h0 h1)
    (fun _ => KWCross097p0.xzero_32_42 h h0 h1) (fun _ => KWCross097p1.xzero_32_43 h h0 h1) (fun _ => KWCross097p2.xzero_32_44 h h0 h1) (fun _ => KWCross097p3.xzero_32_45 h h0 h1) (fun _ => KWCross097p0.xzero_32_46 h h0 h1) (fun _ => KWCross097p1.xzero_32_47 h h0 h1)

theorem row_33 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    ∀ b : Fin 48, blockOf062 (33 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (33 : Fin 48) b = 0 :=
  fin48_forall062 (P := fun b : Fin 48 => blockOf062 (33 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (33 : Fin 48) b = 0)
    (fun _ => KWCross097p2.xzero_33_0 h h0 h1) (fun _ => KWCross097p3.xzero_33_1 h h0 h1) (fun _ => KWCross097p0.xzero_33_2 h h0 h1) (fun _ => KWCross097p1.xzero_33_3 h h0 h1) (fun _ => KWCross097p2.xzero_33_4 h h0 h1) (fun _ => KWCross097p3.xzero_33_5 h h0 h1)
    (fun _ => KWCross097p0.xzero_33_6 h h0 h1) (fun _ => KWCross097p1.xzero_33_7 h h0 h1) (fun _ => KWCross097p2.xzero_33_8 h h0 h1) (fun _ => KWCross097p3.xzero_33_9 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p0.xzero_33_11 h h0 h1)
    (fun _ => KWCross097p1.xzero_33_12 h h0 h1) (fun _ => KWCross097p2.xzero_33_13 h h0 h1) (fun _ => KWCross097p3.xzero_33_14 h h0 h1) (fun _ => xz_33_15 h h0 h1) (fun _ => KWCross097p1.xzero_33_16 h h0 h1) (fun _ => KWCross097p2.xzero_33_17 h h0 h1)
    (fun _ => KWCross097p3.xzero_33_18 h h0 h1) (fun _ => KWCross097p0.xzero_33_19 h h0 h1) (fun _ => KWCross097p1.xzero_33_20 h h0 h1) (fun _ => KWCross097p2.xzero_33_21 h h0 h1) (fun _ => KWCross097p3.xzero_33_22 h h0 h1) (fun _ => KWCross097p0.xzero_33_23 h h0 h1)
    (fun _ => KWCross097p1.xzero_33_24 h h0 h1) (fun _ => KWCross097p2.xzero_33_25 h h0 h1) (fun _ => KWCross097p3.xzero_33_26 h h0 h1) (fun _ => KWCross097p0.xzero_33_27 h h0 h1) (fun _ => KWCross097p1.xzero_33_28 h h0 h1) (fun _ => KWCross097p2.xzero_33_29 h h0 h1)
    (fun _ => KWCross097p3.xzero_33_30 h h0 h1) (fun _ => KWCross097p0.xzero_33_31 h h0 h1) (fun _ => KWCross097p1.xzero_33_32 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p2.xzero_33_34 h h0 h1) (fun _ => KWCross097p3.xzero_33_35 h h0 h1)
    (fun _ => KWCross097p0.xzero_33_36 h h0 h1) (fun _ => xz_33_37 h h0 h1) (fun _ => KWCross097p2.xzero_33_38 h h0 h1) (fun _ => KWCross097p3.xzero_33_39 h h0 h1) (fun _ => KWCross097p0.xzero_33_40 h h0 h1) (fun _ => KWCross097p1.xzero_33_41 h h0 h1)
    (fun _ => KWCross097p2.xzero_33_42 h h0 h1) (fun _ => KWCross097p3.xzero_33_43 h h0 h1) (fun _ => KWCross097p0.xzero_33_44 h h0 h1) (fun _ => KWCross097p1.xzero_33_45 h h0 h1) (fun _ => KWCross097p2.xzero_33_46 h h0 h1) (fun _ => KWCross097p3.xzero_33_47 h h0 h1)

theorem row_34 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    ∀ b : Fin 48, blockOf062 (34 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (34 : Fin 48) b = 0 :=
  fin48_forall062 (P := fun b : Fin 48 => blockOf062 (34 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (34 : Fin 48) b = 0)
    (fun _ => KWCross097p0.xzero_34_0 h h0 h1) (fun _ => KWCross097p1.xzero_34_1 h h0 h1) (fun _ => KWCross097p2.xzero_34_2 h h0 h1) (fun _ => KWCross097p3.xzero_34_3 h h0 h1) (fun _ => KWCross097p0.xzero_34_4 h h0 h1) (fun _ => KWCross097p1.xzero_34_5 h h0 h1)
    (fun _ => KWCross097p2.xzero_34_6 h h0 h1) (fun _ => KWCross097p3.xzero_34_7 h h0 h1) (fun _ => KWCross097p0.xzero_34_8 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p1.xzero_34_10 h h0 h1) (fun _ => KWCross097p2.xzero_34_11 h h0 h1)
    (fun _ => KWCross097p3.xzero_34_12 h h0 h1) (fun _ => xz_34_13 h h0 h1) (fun _ => KWCross097p1.xzero_34_14 h h0 h1) (fun _ => KWCross097p2.xzero_34_15 h h0 h1) (fun _ => KWCross097p3.xzero_34_16 h h0 h1) (fun _ => KWCross097p0.xzero_34_17 h h0 h1)
    (fun _ => KWCross097p1.xzero_34_18 h h0 h1) (fun _ => KWCross097p2.xzero_34_19 h h0 h1) (fun _ => KWCross097p3.xzero_34_20 h h0 h1) (fun _ => KWCross097p0.xzero_34_21 h h0 h1) (fun _ => KWCross097p1.xzero_34_22 h h0 h1) (fun _ => KWCross097p2.xzero_34_23 h h0 h1)
    (fun _ => KWCross097p3.xzero_34_24 h h0 h1) (fun _ => KWCross097p0.xzero_34_25 h h0 h1) (fun _ => KWCross097p1.xzero_34_26 h h0 h1) (fun _ => KWCross097p2.xzero_34_27 h h0 h1) (fun _ => KWCross097p3.xzero_34_28 h h0 h1) (fun _ => KWCross097p0.xzero_34_29 h h0 h1)
    (fun _ => KWCross097p1.xzero_34_30 h h0 h1) (fun _ => KWCross097p2.xzero_34_31 h h0 h1) (fun _ => KWCross097p3.xzero_34_32 h h0 h1) (fun _ => KWCross097p0.xzero_34_33 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p1.xzero_34_35 h h0 h1)
    (fun _ => KWCross097p2.xzero_34_36 h h0 h1) (fun _ => KWCross097p3.xzero_34_37 h h0 h1) (fun _ => KWCross097p0.xzero_34_38 h h0 h1) (fun _ => xz_34_39 h h0 h1) (fun _ => KWCross097p2.xzero_34_40 h h0 h1) (fun _ => KWCross097p3.xzero_34_41 h h0 h1)
    (fun _ => KWCross097p0.xzero_34_42 h h0 h1) (fun _ => KWCross097p1.xzero_34_43 h h0 h1) (fun _ => KWCross097p2.xzero_34_44 h h0 h1) (fun _ => KWCross097p3.xzero_34_45 h h0 h1) (fun _ => KWCross097p0.xzero_34_46 h h0 h1) (fun _ => KWCross097p1.xzero_34_47 h h0 h1)

theorem row_35 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    ∀ b : Fin 48, blockOf062 (35 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (35 : Fin 48) b = 0 :=
  fin48_forall062 (P := fun b : Fin 48 => blockOf062 (35 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (35 : Fin 48) b = 0)
    (fun _ => KWCross097p2.xzero_35_0 h h0 h1) (fun _ => KWCross097p3.xzero_35_1 h h0 h1) (fun _ => KWCross097p0.xzero_35_2 h h0 h1) (fun _ => KWCross097p1.xzero_35_3 h h0 h1) (fun _ => KWCross097p2.xzero_35_4 h h0 h1) (fun _ => KWCross097p3.xzero_35_5 h h0 h1)
    (fun _ => KWCross097p0.xzero_35_6 h h0 h1) (fun _ => KWCross097p1.xzero_35_7 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p2.xzero_35_9 h h0 h1) (fun _ => KWCross097p3.xzero_35_10 h h0 h1) (fun _ => KWCross097p0.xzero_35_11 h h0 h1)
    (fun _ => xz_35_12 h h0 h1) (fun _ => KWCross097p2.xzero_35_13 h h0 h1) (fun _ => KWCross097p3.xzero_35_14 h h0 h1) (fun _ => KWCross097p0.xzero_35_15 h h0 h1) (fun _ => KWCross097p1.xzero_35_16 h h0 h1) (fun _ => KWCross097p2.xzero_35_17 h h0 h1)
    (fun _ => KWCross097p3.xzero_35_18 h h0 h1) (fun _ => KWCross097p0.xzero_35_19 h h0 h1) (fun _ => KWCross097p1.xzero_35_20 h h0 h1) (fun _ => KWCross097p2.xzero_35_21 h h0 h1) (fun _ => KWCross097p3.xzero_35_22 h h0 h1) (fun _ => KWCross097p0.xzero_35_23 h h0 h1)
    (fun _ => KWCross097p1.xzero_35_24 h h0 h1) (fun _ => KWCross097p2.xzero_35_25 h h0 h1) (fun _ => KWCross097p3.xzero_35_26 h h0 h1) (fun _ => KWCross097p0.xzero_35_27 h h0 h1) (fun _ => xz_35_28 h h0 h1) (fun _ => xz_35_29 h h0 h1)
    (fun _ => KWCross097p3.xzero_35_30 h h0 h1) (fun _ => KWCross097p0.xzero_35_31 h h0 h1) (fun _ => KWCross097p1.xzero_35_32 h h0 h1) (fun _ => KWCross097p2.xzero_35_33 h h0 h1) (fun _ => KWCross097p3.xzero_35_34 h h0 h1) (fun hab => absurd rfl hab)
    (fun _ => KWCross097p0.xzero_35_36 h h0 h1) (fun _ => KWCross097p1.xzero_35_37 h h0 h1) (fun _ => xz_35_38 h h0 h1) (fun _ => KWCross097p3.xzero_35_39 h h0 h1) (fun _ => KWCross097p0.xzero_35_40 h h0 h1) (fun _ => KWCross097p1.xzero_35_41 h h0 h1)
    (fun _ => KWCross097p2.xzero_35_42 h h0 h1) (fun _ => KWCross097p3.xzero_35_43 h h0 h1) (fun _ => KWCross097p0.xzero_35_44 h h0 h1) (fun _ => KWCross097p1.xzero_35_45 h h0 h1) (fun _ => KWCross097p2.xzero_35_46 h h0 h1) (fun _ => KWCross097p3.xzero_35_47 h h0 h1)

theorem row_36 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    ∀ b : Fin 48, blockOf062 (36 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (36 : Fin 48) b = 0 :=
  fin48_forall062 (P := fun b : Fin 48 => blockOf062 (36 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (36 : Fin 48) b = 0)
    (fun _ => KWCross097p0.xzero_36_0 h h0 h1) (fun _ => KWCross097p1.xzero_36_1 h h0 h1) (fun _ => KWCross097p2.xzero_36_2 h h0 h1) (fun _ => KWCross097p3.xzero_36_3 h h0 h1) (fun hab => absurd rfl hab) (fun hab => absurd rfl hab)
    (fun _ => KWCross097p0.xzero_36_6 h h0 h1) (fun _ => KWCross097p1.xzero_36_7 h h0 h1) (fun _ => KWCross097p2.xzero_36_8 h h0 h1) (fun _ => KWCross097p3.xzero_36_9 h h0 h1) (fun _ => KWCross097p0.xzero_36_10 h h0 h1) (fun _ => xz_36_11 h h0 h1)
    (fun _ => KWCross097p2.xzero_36_12 h h0 h1) (fun _ => KWCross097p3.xzero_36_13 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p0.xzero_36_15 h h0 h1) (fun _ => KWCross097p1.xzero_36_16 h h0 h1) (fun _ => KWCross097p2.xzero_36_17 h h0 h1)
    (fun _ => KWCross097p3.xzero_36_18 h h0 h1) (fun _ => KWCross097p0.xzero_36_19 h h0 h1) (fun _ => KWCross097p1.xzero_36_20 h h0 h1) (fun _ => KWCross097p2.xzero_36_21 h h0 h1) (fun _ => KWCross097p3.xzero_36_22 h h0 h1) (fun _ => KWCross097p0.xzero_36_23 h h0 h1)
    (fun _ => KWCross097p1.xzero_36_24 h h0 h1) (fun _ => KWCross097p2.xzero_36_25 h h0 h1) (fun hab => absurd rfl hab) (fun hab => absurd rfl hab) (fun _ => KWCross097p3.xzero_36_28 h h0 h1) (fun _ => KWCross097p0.xzero_36_29 h h0 h1)
    (fun _ => KWCross097p1.xzero_36_30 h h0 h1) (fun _ => KWCross097p2.xzero_36_31 h h0 h1) (fun _ => xz_36_32 h h0 h1) (fun _ => KWCross097p0.xzero_36_33 h h0 h1) (fun _ => KWCross097p1.xzero_36_34 h h0 h1) (fun _ => KWCross097p2.xzero_36_35 h h0 h1)
    (fun hab => absurd rfl hab) (fun _ => KWCross097p3.xzero_36_37 h h0 h1) (fun _ => KWCross097p0.xzero_36_38 h h0 h1) (fun _ => KWCross097p1.xzero_36_39 h h0 h1) (fun _ => KWCross097p2.xzero_36_40 h h0 h1) (fun _ => KWCross097p3.xzero_36_41 h h0 h1)
    (fun _ => KWCross097p0.xzero_36_42 h h0 h1) (fun _ => KWCross097p1.xzero_36_43 h h0 h1) (fun _ => KWCross097p2.xzero_36_44 h h0 h1) (fun _ => KWCross097p3.xzero_36_45 h h0 h1) (fun _ => KWCross097p0.xzero_36_46 h h0 h1) (fun _ => KWCross097p1.xzero_36_47 h h0 h1)

theorem row_37 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    ∀ b : Fin 48, blockOf062 (37 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (37 : Fin 48) b = 0 :=
  fin48_forall062 (P := fun b : Fin 48 => blockOf062 (37 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (37 : Fin 48) b = 0)
    (fun _ => KWCross097p2.xzero_37_0 h h0 h1) (fun _ => KWCross097p3.xzero_37_1 h h0 h1) (fun _ => KWCross097p0.xzero_37_2 h h0 h1) (fun _ => KWCross097p1.xzero_37_3 h h0 h1) (fun _ => KWCross097p2.xzero_37_4 h h0 h1) (fun _ => KWCross097p3.xzero_37_5 h h0 h1)
    (fun _ => KWCross097p0.xzero_37_6 h h0 h1) (fun _ => KWCross097p1.xzero_37_7 h h0 h1) (fun _ => KWCross097p2.xzero_37_8 h h0 h1) (fun _ => KWCross097p3.xzero_37_9 h h0 h1) (fun _ => xz_37_10 h h0 h1) (fun _ => KWCross097p1.xzero_37_11 h h0 h1)
    (fun _ => KWCross097p2.xzero_37_12 h h0 h1) (fun _ => KWCross097p3.xzero_37_13 h h0 h1) (fun _ => KWCross097p0.xzero_37_14 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p1.xzero_37_16 h h0 h1) (fun _ => KWCross097p2.xzero_37_17 h h0 h1)
    (fun _ => KWCross097p3.xzero_37_18 h h0 h1) (fun _ => KWCross097p0.xzero_37_19 h h0 h1) (fun _ => KWCross097p1.xzero_37_20 h h0 h1) (fun _ => KWCross097p2.xzero_37_21 h h0 h1) (fun _ => KWCross097p3.xzero_37_22 h h0 h1) (fun _ => KWCross097p0.xzero_37_23 h h0 h1)
    (fun _ => KWCross097p1.xzero_37_24 h h0 h1) (fun _ => KWCross097p2.xzero_37_25 h h0 h1) (fun _ => KWCross097p3.xzero_37_26 h h0 h1) (fun _ => KWCross097p0.xzero_37_27 h h0 h1) (fun _ => KWCross097p1.xzero_37_28 h h0 h1) (fun _ => KWCross097p2.xzero_37_29 h h0 h1)
    (fun _ => KWCross097p3.xzero_37_30 h h0 h1) (fun _ => KWCross097p0.xzero_37_31 h h0 h1) (fun _ => KWCross097p1.xzero_37_32 h h0 h1) (fun _ => xz_37_33 h h0 h1) (fun _ => KWCross097p3.xzero_37_34 h h0 h1) (fun _ => KWCross097p0.xzero_37_35 h h0 h1)
    (fun _ => KWCross097p1.xzero_37_36 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p2.xzero_37_38 h h0 h1) (fun _ => KWCross097p3.xzero_37_39 h h0 h1) (fun _ => KWCross097p0.xzero_37_40 h h0 h1) (fun _ => KWCross097p1.xzero_37_41 h h0 h1)
    (fun _ => KWCross097p2.xzero_37_42 h h0 h1) (fun _ => KWCross097p3.xzero_37_43 h h0 h1) (fun _ => KWCross097p0.xzero_37_44 h h0 h1) (fun _ => KWCross097p1.xzero_37_45 h h0 h1) (fun _ => KWCross097p2.xzero_37_46 h h0 h1) (fun _ => KWCross097p3.xzero_37_47 h h0 h1)

theorem row_38 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    ∀ b : Fin 48, blockOf062 (38 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (38 : Fin 48) b = 0 :=
  fin48_forall062 (P := fun b : Fin 48 => blockOf062 (38 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (38 : Fin 48) b = 0)
    (fun _ => KWCross097p0.xzero_38_0 h h0 h1) (fun _ => KWCross097p1.xzero_38_1 h h0 h1) (fun hab => absurd rfl hab) (fun hab => absurd rfl hab) (fun _ => KWCross097p2.xzero_38_4 h h0 h1) (fun _ => KWCross097p3.xzero_38_5 h h0 h1)
    (fun _ => KWCross097p0.xzero_38_6 h h0 h1) (fun _ => KWCross097p1.xzero_38_7 h h0 h1) (fun _ => xz_38_8 h h0 h1) (fun _ => KWCross097p3.xzero_38_9 h h0 h1) (fun _ => KWCross097p0.xzero_38_10 h h0 h1) (fun _ => KWCross097p1.xzero_38_11 h h0 h1)
    (fun hab => absurd rfl hab) (fun _ => KWCross097p2.xzero_38_13 h h0 h1) (fun _ => KWCross097p3.xzero_38_14 h h0 h1) (fun _ => KWCross097p0.xzero_38_15 h h0 h1) (fun _ => KWCross097p1.xzero_38_16 h h0 h1) (fun _ => KWCross097p2.xzero_38_17 h h0 h1)
    (fun _ => KWCross097p3.xzero_38_18 h h0 h1) (fun _ => KWCross097p0.xzero_38_19 h h0 h1) (fun _ => KWCross097p1.xzero_38_20 h h0 h1) (fun _ => KWCross097p2.xzero_38_21 h h0 h1) (fun _ => KWCross097p3.xzero_38_22 h h0 h1) (fun _ => KWCross097p0.xzero_38_23 h h0 h1)
    (fun _ => KWCross097p1.xzero_38_24 h h0 h1) (fun _ => KWCross097p2.xzero_38_25 h h0 h1) (fun _ => KWCross097p3.xzero_38_26 h h0 h1) (fun _ => KWCross097p0.xzero_38_27 h h0 h1) (fun hab => absurd rfl hab) (fun hab => absurd rfl hab)
    (fun _ => KWCross097p1.xzero_38_30 h h0 h1) (fun _ => KWCross097p2.xzero_38_31 h h0 h1) (fun _ => KWCross097p3.xzero_38_32 h h0 h1) (fun _ => KWCross097p0.xzero_38_33 h h0 h1) (fun _ => KWCross097p1.xzero_38_34 h h0 h1) (fun _ => xz_38_35 h h0 h1)
    (fun _ => KWCross097p3.xzero_38_36 h h0 h1) (fun _ => KWCross097p0.xzero_38_37 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p1.xzero_38_39 h h0 h1) (fun _ => KWCross097p2.xzero_38_40 h h0 h1) (fun _ => KWCross097p3.xzero_38_41 h h0 h1)
    (fun _ => KWCross097p0.xzero_38_42 h h0 h1) (fun _ => KWCross097p1.xzero_38_43 h h0 h1) (fun _ => KWCross097p2.xzero_38_44 h h0 h1) (fun _ => KWCross097p3.xzero_38_45 h h0 h1) (fun _ => KWCross097p0.xzero_38_46 h h0 h1) (fun _ => KWCross097p1.xzero_38_47 h h0 h1)

theorem row_39 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    ∀ b : Fin 48, blockOf062 (39 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (39 : Fin 48) b = 0 :=
  fin48_forall062 (P := fun b : Fin 48 => blockOf062 (39 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (39 : Fin 48) b = 0)
    (fun _ => KWCross097p2.xzero_39_0 h h0 h1) (fun _ => KWCross097p3.xzero_39_1 h h0 h1) (fun _ => KWCross097p0.xzero_39_2 h h0 h1) (fun _ => KWCross097p1.xzero_39_3 h h0 h1) (fun _ => KWCross097p2.xzero_39_4 h h0 h1) (fun _ => KWCross097p3.xzero_39_5 h h0 h1)
    (fun _ => KWCross097p0.xzero_39_6 h h0 h1) (fun _ => KWCross097p1.xzero_39_7 h h0 h1) (fun _ => KWCross097p2.xzero_39_8 h h0 h1) (fun _ => xz_39_9 h h0 h1) (fun _ => KWCross097p0.xzero_39_10 h h0 h1) (fun _ => KWCross097p1.xzero_39_11 h h0 h1)
    (fun _ => KWCross097p2.xzero_39_12 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p3.xzero_39_14 h h0 h1) (fun _ => KWCross097p0.xzero_39_15 h h0 h1) (fun _ => KWCross097p1.xzero_39_16 h h0 h1) (fun _ => KWCross097p2.xzero_39_17 h h0 h1)
    (fun _ => KWCross097p3.xzero_39_18 h h0 h1) (fun _ => KWCross097p0.xzero_39_19 h h0 h1) (fun _ => KWCross097p1.xzero_39_20 h h0 h1) (fun _ => KWCross097p2.xzero_39_21 h h0 h1) (fun _ => KWCross097p3.xzero_39_22 h h0 h1) (fun _ => KWCross097p0.xzero_39_23 h h0 h1)
    (fun _ => KWCross097p1.xzero_39_24 h h0 h1) (fun _ => KWCross097p2.xzero_39_25 h h0 h1) (fun _ => KWCross097p3.xzero_39_26 h h0 h1) (fun _ => KWCross097p0.xzero_39_27 h h0 h1) (fun _ => KWCross097p1.xzero_39_28 h h0 h1) (fun _ => KWCross097p2.xzero_39_29 h h0 h1)
    (fun _ => KWCross097p3.xzero_39_30 h h0 h1) (fun _ => KWCross097p0.xzero_39_31 h h0 h1) (fun _ => KWCross097p1.xzero_39_32 h h0 h1) (fun _ => KWCross097p2.xzero_39_33 h h0 h1) (fun _ => xz_39_34 h h0 h1) (fun _ => KWCross097p0.xzero_39_35 h h0 h1)
    (fun _ => KWCross097p1.xzero_39_36 h h0 h1) (fun _ => KWCross097p2.xzero_39_37 h h0 h1) (fun _ => KWCross097p3.xzero_39_38 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p0.xzero_39_40 h h0 h1) (fun _ => KWCross097p1.xzero_39_41 h h0 h1)
    (fun _ => KWCross097p2.xzero_39_42 h h0 h1) (fun _ => KWCross097p3.xzero_39_43 h h0 h1) (fun _ => KWCross097p0.xzero_39_44 h h0 h1) (fun _ => KWCross097p1.xzero_39_45 h h0 h1) (fun _ => KWCross097p2.xzero_39_46 h h0 h1) (fun _ => KWCross097p3.xzero_39_47 h h0 h1)

theorem row_40 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    ∀ b : Fin 48, blockOf062 (40 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (40 : Fin 48) b = 0 :=
  fin48_forall062 (P := fun b : Fin 48 => blockOf062 (40 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (40 : Fin 48) b = 0)
    (fun _ => KWCross097p0.xzero_40_0 h h0 h1) (fun _ => KWCross097p1.xzero_40_1 h h0 h1) (fun _ => KWCross097p2.xzero_40_2 h h0 h1) (fun _ => KWCross097p3.xzero_40_3 h h0 h1) (fun _ => KWCross097p0.xzero_40_4 h h0 h1) (fun _ => KWCross097p1.xzero_40_5 h h0 h1)
    (fun _ => KWCross097p2.xzero_40_6 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p3.xzero_40_8 h h0 h1) (fun _ => KWCross097p0.xzero_40_9 h h0 h1) (fun _ => KWCross097p1.xzero_40_10 h h0 h1) (fun _ => KWCross097p2.xzero_40_11 h h0 h1)
    (fun _ => KWCross097p3.xzero_40_12 h h0 h1) (fun _ => KWCross097p0.xzero_40_13 h h0 h1) (fun _ => KWCross097p1.xzero_40_14 h h0 h1) (fun _ => KWCross097p2.xzero_40_15 h h0 h1) (fun _ => KWCross097p3.xzero_40_16 h h0 h1) (fun _ => KWCross097p0.xzero_40_17 h h0 h1)
    (fun _ => KWCross097p1.xzero_40_18 h h0 h1) (fun _ => KWCross097p2.xzero_40_19 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p3.xzero_40_21 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p0.xzero_40_23 h h0 h1)
    (fun _ => xz_40_24 h h0 h1) (fun _ => KWCross097p2.xzero_40_25 h h0 h1) (fun _ => KWCross097p3.xzero_40_26 h h0 h1) (fun _ => KWCross097p0.xzero_40_27 h h0 h1) (fun _ => KWCross097p1.xzero_40_28 h h0 h1) (fun _ => KWCross097p2.xzero_40_29 h h0 h1)
    (fun hab => absurd rfl hab) (fun _ => KWCross097p3.xzero_40_31 h h0 h1) (fun _ => KWCross097p0.xzero_40_32 h h0 h1) (fun _ => KWCross097p1.xzero_40_33 h h0 h1) (fun _ => KWCross097p2.xzero_40_34 h h0 h1) (fun _ => KWCross097p3.xzero_40_35 h h0 h1)
    (fun _ => KWCross097p0.xzero_40_36 h h0 h1) (fun _ => KWCross097p1.xzero_40_37 h h0 h1) (fun _ => KWCross097p2.xzero_40_38 h h0 h1) (fun _ => KWCross097p3.xzero_40_39 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p0.xzero_40_41 h h0 h1)
    (fun hab => absurd rfl hab) (fun _ => KWCross097p1.xzero_40_43 h h0 h1) (fun _ => KWCross097p2.xzero_40_44 h h0 h1) (fun _ => KWCross097p3.xzero_40_45 h h0 h1) (fun _ => KWCross097p0.xzero_40_46 h h0 h1) (fun _ => KWCross097p1.xzero_40_47 h h0 h1)

theorem row_41 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    ∀ b : Fin 48, blockOf062 (41 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (41 : Fin 48) b = 0 :=
  fin48_forall062 (P := fun b : Fin 48 => blockOf062 (41 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (41 : Fin 48) b = 0)
    (fun _ => KWCross097p2.xzero_41_0 h h0 h1) (fun _ => KWCross097p3.xzero_41_1 h h0 h1) (fun _ => KWCross097p0.xzero_41_2 h h0 h1) (fun _ => KWCross097p1.xzero_41_3 h h0 h1) (fun _ => KWCross097p2.xzero_41_4 h h0 h1) (fun _ => KWCross097p3.xzero_41_5 h h0 h1)
    (fun _ => KWCross097p0.xzero_41_6 h h0 h1) (fun _ => KWCross097p1.xzero_41_7 h h0 h1) (fun _ => KWCross097p2.xzero_41_8 h h0 h1) (fun _ => KWCross097p3.xzero_41_9 h h0 h1) (fun _ => KWCross097p0.xzero_41_10 h h0 h1) (fun _ => KWCross097p1.xzero_41_11 h h0 h1)
    (fun _ => KWCross097p2.xzero_41_12 h h0 h1) (fun _ => KWCross097p3.xzero_41_13 h h0 h1) (fun _ => KWCross097p0.xzero_41_14 h h0 h1) (fun _ => KWCross097p1.xzero_41_15 h h0 h1) (fun _ => KWCross097p2.xzero_41_16 h h0 h1) (fun _ => KWCross097p3.xzero_41_17 h h0 h1)
    (fun _ => KWCross097p0.xzero_41_18 h h0 h1) (fun _ => KWCross097p1.xzero_41_19 h h0 h1) (fun _ => KWCross097p2.xzero_41_20 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p3.xzero_41_22 h h0 h1) (fun hab => absurd rfl hab)
    (fun _ => KWCross097p0.xzero_41_24 h h0 h1) (fun _ => KWCross097p1.xzero_41_25 h h0 h1) (fun _ => KWCross097p2.xzero_41_26 h h0 h1) (fun _ => KWCross097p3.xzero_41_27 h h0 h1) (fun _ => KWCross097p0.xzero_41_28 h h0 h1) (fun _ => KWCross097p1.xzero_41_29 h h0 h1)
    (fun _ => KWCross097p2.xzero_41_30 h h0 h1) (fun _ => KWCross097p3.xzero_41_31 h h0 h1) (fun _ => KWCross097p0.xzero_41_32 h h0 h1) (fun _ => KWCross097p1.xzero_41_33 h h0 h1) (fun _ => KWCross097p2.xzero_41_34 h h0 h1) (fun _ => KWCross097p3.xzero_41_35 h h0 h1)
    (fun _ => KWCross097p0.xzero_41_36 h h0 h1) (fun _ => KWCross097p1.xzero_41_37 h h0 h1) (fun _ => KWCross097p2.xzero_41_38 h h0 h1) (fun _ => KWCross097p3.xzero_41_39 h h0 h1) (fun _ => KWCross097p0.xzero_41_40 h h0 h1) (fun hab => absurd rfl hab)
    (fun _ => KWCross097p1.xzero_41_42 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p2.xzero_41_44 h h0 h1) (fun _ => KWCross097p3.xzero_41_45 h h0 h1) (fun _ => KWCross097p0.xzero_41_46 h h0 h1) (fun _ => KWCross097p1.xzero_41_47 h h0 h1)

theorem row_42 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    ∀ b : Fin 48, blockOf062 (42 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (42 : Fin 48) b = 0 :=
  fin48_forall062 (P := fun b : Fin 48 => blockOf062 (42 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (42 : Fin 48) b = 0)
    (fun _ => KWCross097p2.xzero_42_0 h h0 h1) (fun _ => KWCross097p3.xzero_42_1 h h0 h1) (fun _ => KWCross097p0.xzero_42_2 h h0 h1) (fun _ => KWCross097p1.xzero_42_3 h h0 h1) (fun _ => KWCross097p2.xzero_42_4 h h0 h1) (fun _ => KWCross097p3.xzero_42_5 h h0 h1)
    (fun _ => KWCross097p0.xzero_42_6 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p1.xzero_42_8 h h0 h1) (fun _ => KWCross097p2.xzero_42_9 h h0 h1) (fun _ => KWCross097p3.xzero_42_10 h h0 h1) (fun _ => KWCross097p0.xzero_42_11 h h0 h1)
    (fun _ => KWCross097p1.xzero_42_12 h h0 h1) (fun _ => KWCross097p2.xzero_42_13 h h0 h1) (fun _ => KWCross097p3.xzero_42_14 h h0 h1) (fun _ => KWCross097p0.xzero_42_15 h h0 h1) (fun _ => KWCross097p1.xzero_42_16 h h0 h1) (fun _ => KWCross097p2.xzero_42_17 h h0 h1)
    (fun _ => KWCross097p3.xzero_42_18 h h0 h1) (fun _ => KWCross097p0.xzero_42_19 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p1.xzero_42_21 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p2.xzero_42_23 h h0 h1)
    (fun _ => xz_42_24 h h0 h1) (fun _ => KWCross097p0.xzero_42_25 h h0 h1) (fun _ => KWCross097p1.xzero_42_26 h h0 h1) (fun _ => KWCross097p2.xzero_42_27 h h0 h1) (fun _ => KWCross097p3.xzero_42_28 h h0 h1) (fun _ => KWCross097p0.xzero_42_29 h h0 h1)
    (fun hab => absurd rfl hab) (fun _ => KWCross097p1.xzero_42_31 h h0 h1) (fun _ => KWCross097p2.xzero_42_32 h h0 h1) (fun _ => KWCross097p3.xzero_42_33 h h0 h1) (fun _ => KWCross097p0.xzero_42_34 h h0 h1) (fun _ => KWCross097p1.xzero_42_35 h h0 h1)
    (fun _ => KWCross097p2.xzero_42_36 h h0 h1) (fun _ => KWCross097p3.xzero_42_37 h h0 h1) (fun _ => KWCross097p0.xzero_42_38 h h0 h1) (fun _ => KWCross097p1.xzero_42_39 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p2.xzero_42_41 h h0 h1)
    (fun hab => absurd rfl hab) (fun _ => KWCross097p3.xzero_42_43 h h0 h1) (fun _ => KWCross097p0.xzero_42_44 h h0 h1) (fun _ => KWCross097p1.xzero_42_45 h h0 h1) (fun _ => KWCross097p2.xzero_42_46 h h0 h1) (fun _ => KWCross097p3.xzero_42_47 h h0 h1)

theorem row_43 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    ∀ b : Fin 48, blockOf062 (43 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (43 : Fin 48) b = 0 :=
  fin48_forall062 (P := fun b : Fin 48 => blockOf062 (43 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (43 : Fin 48) b = 0)
    (fun _ => KWCross097p0.xzero_43_0 h h0 h1) (fun _ => KWCross097p1.xzero_43_1 h h0 h1) (fun _ => KWCross097p2.xzero_43_2 h h0 h1) (fun _ => KWCross097p3.xzero_43_3 h h0 h1) (fun _ => KWCross097p0.xzero_43_4 h h0 h1) (fun _ => KWCross097p1.xzero_43_5 h h0 h1)
    (fun _ => KWCross097p2.xzero_43_6 h h0 h1) (fun _ => KWCross097p3.xzero_43_7 h h0 h1) (fun _ => KWCross097p0.xzero_43_8 h h0 h1) (fun _ => KWCross097p1.xzero_43_9 h h0 h1) (fun _ => KWCross097p2.xzero_43_10 h h0 h1) (fun _ => KWCross097p3.xzero_43_11 h h0 h1)
    (fun _ => KWCross097p0.xzero_43_12 h h0 h1) (fun _ => KWCross097p1.xzero_43_13 h h0 h1) (fun _ => KWCross097p2.xzero_43_14 h h0 h1) (fun _ => KWCross097p3.xzero_43_15 h h0 h1) (fun _ => KWCross097p0.xzero_43_16 h h0 h1) (fun _ => KWCross097p1.xzero_43_17 h h0 h1)
    (fun _ => KWCross097p2.xzero_43_18 h h0 h1) (fun _ => KWCross097p3.xzero_43_19 h h0 h1) (fun _ => KWCross097p0.xzero_43_20 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p1.xzero_43_22 h h0 h1) (fun hab => absurd rfl hab)
    (fun _ => KWCross097p2.xzero_43_24 h h0 h1) (fun _ => KWCross097p3.xzero_43_25 h h0 h1) (fun _ => KWCross097p0.xzero_43_26 h h0 h1) (fun _ => KWCross097p1.xzero_43_27 h h0 h1) (fun _ => KWCross097p2.xzero_43_28 h h0 h1) (fun _ => KWCross097p3.xzero_43_29 h h0 h1)
    (fun _ => KWCross097p0.xzero_43_30 h h0 h1) (fun _ => KWCross097p1.xzero_43_31 h h0 h1) (fun _ => KWCross097p2.xzero_43_32 h h0 h1) (fun _ => KWCross097p3.xzero_43_33 h h0 h1) (fun _ => KWCross097p0.xzero_43_34 h h0 h1) (fun _ => KWCross097p1.xzero_43_35 h h0 h1)
    (fun _ => KWCross097p2.xzero_43_36 h h0 h1) (fun _ => KWCross097p3.xzero_43_37 h h0 h1) (fun _ => KWCross097p0.xzero_43_38 h h0 h1) (fun _ => KWCross097p1.xzero_43_39 h h0 h1) (fun _ => KWCross097p2.xzero_43_40 h h0 h1) (fun hab => absurd rfl hab)
    (fun _ => KWCross097p3.xzero_43_42 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p0.xzero_43_44 h h0 h1) (fun _ => KWCross097p1.xzero_43_45 h h0 h1) (fun _ => KWCross097p2.xzero_43_46 h h0 h1) (fun _ => KWCross097p3.xzero_43_47 h h0 h1)

theorem row_44 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    ∀ b : Fin 48, blockOf062 (44 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (44 : Fin 48) b = 0 :=
  fin48_forall062 (P := fun b : Fin 48 => blockOf062 (44 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (44 : Fin 48) b = 0)
    (fun _ => KWCross097p0.xzero_44_0 h h0 h1) (fun _ => KWCross097p1.xzero_44_1 h h0 h1) (fun _ => KWCross097p2.xzero_44_2 h h0 h1) (fun _ => KWCross097p3.xzero_44_3 h h0 h1) (fun _ => KWCross097p0.xzero_44_4 h h0 h1) (fun _ => KWCross097p1.xzero_44_5 h h0 h1)
    (fun hab => absurd rfl hab) (fun _ => KWCross097p2.xzero_44_7 h h0 h1) (fun _ => KWCross097p3.xzero_44_8 h h0 h1) (fun _ => KWCross097p0.xzero_44_9 h h0 h1) (fun _ => KWCross097p1.xzero_44_10 h h0 h1) (fun _ => KWCross097p2.xzero_44_11 h h0 h1)
    (fun _ => KWCross097p3.xzero_44_12 h h0 h1) (fun _ => KWCross097p0.xzero_44_13 h h0 h1) (fun _ => KWCross097p1.xzero_44_14 h h0 h1) (fun _ => KWCross097p2.xzero_44_15 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p3.xzero_44_17 h h0 h1)
    (fun hab => absurd rfl hab) (fun _ => KWCross097p0.xzero_44_19 h h0 h1) (fun _ => KWCross097p1.xzero_44_20 h h0 h1) (fun _ => KWCross097p2.xzero_44_21 h h0 h1) (fun _ => KWCross097p3.xzero_44_22 h h0 h1) (fun _ => KWCross097p0.xzero_44_23 h h0 h1)
    (fun _ => KWCross097p1.xzero_44_24 h h0 h1) (fun _ => xz_44_25 h h0 h1) (fun _ => KWCross097p3.xzero_44_26 h h0 h1) (fun _ => KWCross097p0.xzero_44_27 h h0 h1) (fun _ => KWCross097p1.xzero_44_28 h h0 h1) (fun _ => KWCross097p2.xzero_44_29 h h0 h1)
    (fun _ => KWCross097p3.xzero_44_30 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p0.xzero_44_32 h h0 h1) (fun _ => KWCross097p1.xzero_44_33 h h0 h1) (fun _ => KWCross097p2.xzero_44_34 h h0 h1) (fun _ => KWCross097p3.xzero_44_35 h h0 h1)
    (fun _ => KWCross097p0.xzero_44_36 h h0 h1) (fun _ => KWCross097p1.xzero_44_37 h h0 h1) (fun _ => KWCross097p2.xzero_44_38 h h0 h1) (fun _ => KWCross097p3.xzero_44_39 h h0 h1) (fun _ => KWCross097p0.xzero_44_40 h h0 h1) (fun _ => KWCross097p1.xzero_44_41 h h0 h1)
    (fun _ => KWCross097p2.xzero_44_42 h h0 h1) (fun _ => KWCross097p3.xzero_44_43 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p0.xzero_44_45 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p1.xzero_44_47 h h0 h1)

theorem row_45 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    ∀ b : Fin 48, blockOf062 (45 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (45 : Fin 48) b = 0 :=
  fin48_forall062 (P := fun b : Fin 48 => blockOf062 (45 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (45 : Fin 48) b = 0)
    (fun _ => KWCross097p2.xzero_45_0 h h0 h1) (fun _ => KWCross097p3.xzero_45_1 h h0 h1) (fun _ => KWCross097p0.xzero_45_2 h h0 h1) (fun _ => KWCross097p1.xzero_45_3 h h0 h1) (fun _ => KWCross097p2.xzero_45_4 h h0 h1) (fun _ => KWCross097p3.xzero_45_5 h h0 h1)
    (fun _ => KWCross097p0.xzero_45_6 h h0 h1) (fun _ => KWCross097p1.xzero_45_7 h h0 h1) (fun _ => KWCross097p2.xzero_45_8 h h0 h1) (fun _ => KWCross097p3.xzero_45_9 h h0 h1) (fun _ => KWCross097p0.xzero_45_10 h h0 h1) (fun _ => KWCross097p1.xzero_45_11 h h0 h1)
    (fun _ => KWCross097p2.xzero_45_12 h h0 h1) (fun _ => KWCross097p3.xzero_45_13 h h0 h1) (fun _ => KWCross097p0.xzero_45_14 h h0 h1) (fun _ => KWCross097p1.xzero_45_15 h h0 h1) (fun _ => KWCross097p2.xzero_45_16 h h0 h1) (fun hab => absurd rfl hab)
    (fun _ => KWCross097p3.xzero_45_18 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p0.xzero_45_20 h h0 h1) (fun _ => KWCross097p1.xzero_45_21 h h0 h1) (fun _ => KWCross097p2.xzero_45_22 h h0 h1) (fun _ => KWCross097p3.xzero_45_23 h h0 h1)
    (fun _ => KWCross097p0.xzero_45_24 h h0 h1) (fun _ => KWCross097p1.xzero_45_25 h h0 h1) (fun _ => KWCross097p2.xzero_45_26 h h0 h1) (fun _ => KWCross097p3.xzero_45_27 h h0 h1) (fun _ => KWCross097p0.xzero_45_28 h h0 h1) (fun _ => KWCross097p1.xzero_45_29 h h0 h1)
    (fun _ => KWCross097p2.xzero_45_30 h h0 h1) (fun _ => KWCross097p3.xzero_45_31 h h0 h1) (fun _ => KWCross097p0.xzero_45_32 h h0 h1) (fun _ => KWCross097p1.xzero_45_33 h h0 h1) (fun _ => KWCross097p2.xzero_45_34 h h0 h1) (fun _ => KWCross097p3.xzero_45_35 h h0 h1)
    (fun _ => KWCross097p0.xzero_45_36 h h0 h1) (fun _ => KWCross097p1.xzero_45_37 h h0 h1) (fun _ => KWCross097p2.xzero_45_38 h h0 h1) (fun _ => KWCross097p3.xzero_45_39 h h0 h1) (fun _ => KWCross097p0.xzero_45_40 h h0 h1) (fun _ => KWCross097p1.xzero_45_41 h h0 h1)
    (fun _ => KWCross097p2.xzero_45_42 h h0 h1) (fun _ => KWCross097p3.xzero_45_43 h h0 h1) (fun _ => KWCross097p0.xzero_45_44 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p1.xzero_45_46 h h0 h1) (fun hab => absurd rfl hab)

theorem row_46 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    ∀ b : Fin 48, blockOf062 (46 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (46 : Fin 48) b = 0 :=
  fin48_forall062 (P := fun b : Fin 48 => blockOf062 (46 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (46 : Fin 48) b = 0)
    (fun _ => KWCross097p2.xzero_46_0 h h0 h1) (fun _ => KWCross097p3.xzero_46_1 h h0 h1) (fun _ => KWCross097p0.xzero_46_2 h h0 h1) (fun _ => KWCross097p1.xzero_46_3 h h0 h1) (fun _ => KWCross097p2.xzero_46_4 h h0 h1) (fun _ => KWCross097p3.xzero_46_5 h h0 h1)
    (fun hab => absurd rfl hab) (fun _ => KWCross097p0.xzero_46_7 h h0 h1) (fun _ => KWCross097p1.xzero_46_8 h h0 h1) (fun _ => KWCross097p2.xzero_46_9 h h0 h1) (fun _ => KWCross097p3.xzero_46_10 h h0 h1) (fun _ => KWCross097p0.xzero_46_11 h h0 h1)
    (fun _ => KWCross097p1.xzero_46_12 h h0 h1) (fun _ => KWCross097p2.xzero_46_13 h h0 h1) (fun _ => KWCross097p3.xzero_46_14 h h0 h1) (fun _ => KWCross097p0.xzero_46_15 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p1.xzero_46_17 h h0 h1)
    (fun hab => absurd rfl hab) (fun _ => KWCross097p2.xzero_46_19 h h0 h1) (fun _ => KWCross097p3.xzero_46_20 h h0 h1) (fun _ => KWCross097p0.xzero_46_21 h h0 h1) (fun _ => KWCross097p1.xzero_46_22 h h0 h1) (fun _ => KWCross097p2.xzero_46_23 h h0 h1)
    (fun _ => KWCross097p3.xzero_46_24 h h0 h1) (fun _ => xz_46_25 h h0 h1) (fun _ => KWCross097p1.xzero_46_26 h h0 h1) (fun _ => KWCross097p2.xzero_46_27 h h0 h1) (fun _ => KWCross097p3.xzero_46_28 h h0 h1) (fun _ => KWCross097p0.xzero_46_29 h h0 h1)
    (fun _ => KWCross097p1.xzero_46_30 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p2.xzero_46_32 h h0 h1) (fun _ => KWCross097p3.xzero_46_33 h h0 h1) (fun _ => KWCross097p0.xzero_46_34 h h0 h1) (fun _ => KWCross097p1.xzero_46_35 h h0 h1)
    (fun _ => KWCross097p2.xzero_46_36 h h0 h1) (fun _ => KWCross097p3.xzero_46_37 h h0 h1) (fun _ => KWCross097p0.xzero_46_38 h h0 h1) (fun _ => KWCross097p1.xzero_46_39 h h0 h1) (fun _ => KWCross097p2.xzero_46_40 h h0 h1) (fun _ => KWCross097p3.xzero_46_41 h h0 h1)
    (fun _ => KWCross097p0.xzero_46_42 h h0 h1) (fun _ => KWCross097p1.xzero_46_43 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p2.xzero_46_45 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p3.xzero_46_47 h h0 h1)

theorem row_47 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    ∀ b : Fin 48, blockOf062 (47 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (47 : Fin 48) b = 0 :=
  fin48_forall062 (P := fun b : Fin 48 => blockOf062 (47 : Fin 48) ≠ blockOf062 b → Kc096 (KtabAsm097 h) (47 : Fin 48) b = 0)
    (fun _ => KWCross097p0.xzero_47_0 h h0 h1) (fun _ => KWCross097p1.xzero_47_1 h h0 h1) (fun _ => KWCross097p2.xzero_47_2 h h0 h1) (fun _ => KWCross097p3.xzero_47_3 h h0 h1) (fun _ => KWCross097p0.xzero_47_4 h h0 h1) (fun _ => KWCross097p1.xzero_47_5 h h0 h1)
    (fun _ => KWCross097p2.xzero_47_6 h h0 h1) (fun _ => KWCross097p3.xzero_47_7 h h0 h1) (fun _ => KWCross097p0.xzero_47_8 h h0 h1) (fun _ => KWCross097p1.xzero_47_9 h h0 h1) (fun _ => KWCross097p2.xzero_47_10 h h0 h1) (fun _ => KWCross097p3.xzero_47_11 h h0 h1)
    (fun _ => KWCross097p0.xzero_47_12 h h0 h1) (fun _ => KWCross097p1.xzero_47_13 h h0 h1) (fun _ => KWCross097p2.xzero_47_14 h h0 h1) (fun _ => KWCross097p3.xzero_47_15 h h0 h1) (fun _ => KWCross097p0.xzero_47_16 h h0 h1) (fun hab => absurd rfl hab)
    (fun _ => KWCross097p1.xzero_47_18 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p2.xzero_47_20 h h0 h1) (fun _ => KWCross097p3.xzero_47_21 h h0 h1) (fun _ => KWCross097p0.xzero_47_22 h h0 h1) (fun _ => KWCross097p1.xzero_47_23 h h0 h1)
    (fun _ => KWCross097p2.xzero_47_24 h h0 h1) (fun _ => KWCross097p3.xzero_47_25 h h0 h1) (fun _ => KWCross097p0.xzero_47_26 h h0 h1) (fun _ => KWCross097p1.xzero_47_27 h h0 h1) (fun _ => KWCross097p2.xzero_47_28 h h0 h1) (fun _ => KWCross097p3.xzero_47_29 h h0 h1)
    (fun _ => KWCross097p0.xzero_47_30 h h0 h1) (fun _ => KWCross097p1.xzero_47_31 h h0 h1) (fun _ => KWCross097p2.xzero_47_32 h h0 h1) (fun _ => KWCross097p3.xzero_47_33 h h0 h1) (fun _ => KWCross097p0.xzero_47_34 h h0 h1) (fun _ => KWCross097p1.xzero_47_35 h h0 h1)
    (fun _ => KWCross097p2.xzero_47_36 h h0 h1) (fun _ => KWCross097p3.xzero_47_37 h h0 h1) (fun _ => KWCross097p0.xzero_47_38 h h0 h1) (fun _ => KWCross097p1.xzero_47_39 h h0 h1) (fun _ => KWCross097p2.xzero_47_40 h h0 h1) (fun _ => KWCross097p3.xzero_47_41 h h0 h1)
    (fun _ => KWCross097p0.xzero_47_42 h h0 h1) (fun _ => KWCross097p1.xzero_47_43 h h0 h1) (fun _ => KWCross097p2.xzero_47_44 h h0 h1) (fun hab => absurd rfl hab) (fun _ => KWCross097p3.xzero_47_46 h h0 h1) (fun hab => absurd rfl hab)

/-- **Universal cross-block supplier**: exactly the `hcross` premise of
`KWSigns097.physicalK2_nonneg097_of_ABC`. -/
theorem cross_all006 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    ∀ a b : Fin 48, blockOf062 a ≠ blockOf062 b → Kc096 (KtabAsm097 h) a b = 0 :=
  fin48_forall062 (P := fun a : Fin 48 => ∀ b : Fin 48, blockOf062 a ≠ blockOf062 b → Kc096 (KtabAsm097 h) a b = 0)
    (row_0 h h0 h1) (row_1 h h0 h1) (row_2 h h0 h1) (row_3 h h0 h1) (row_4 h h0 h1) (row_5 h h0 h1)
    (row_6 h h0 h1) (row_7 h h0 h1) (row_8 h h0 h1) (row_9 h h0 h1) (row_10 h h0 h1) (row_11 h h0 h1)
    (row_12 h h0 h1) (row_13 h h0 h1) (row_14 h h0 h1) (row_15 h h0 h1) (row_16 h h0 h1) (row_17 h h0 h1)
    (row_18 h h0 h1) (row_19 h h0 h1) (row_20 h h0 h1) (row_21 h h0 h1) (row_22 h h0 h1) (row_23 h h0 h1)
    (row_24 h h0 h1) (row_25 h h0 h1) (row_26 h h0 h1) (row_27 h h0 h1) (row_28 h h0 h1) (row_29 h h0 h1)
    (row_30 h h0 h1) (row_31 h h0 h1) (row_32 h h0 h1) (row_33 h h0 h1) (row_34 h h0 h1) (row_35 h h0 h1)
    (row_36 h h0 h1) (row_37 h h0 h1) (row_38 h h0 h1) (row_39 h h0 h1) (row_40 h h0 h1) (row_41 h h0 h1)
    (row_42 h h0 h1) (row_43 h h0 h1) (row_44 h h0 h1) (row_45 h h0 h1) (row_46 h h0 h1) (row_47 h h0 h1)

end KWFinite006
