import CPhysZeroSparseXYTables171
import CPhysZeroSparseTangentialTable171
import CPhysLiteralMeridianLTable196
import CPhysLiteralPoleTtTable196
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
set_option autoImplicit false
open scoped Matrix BigOperators
open KWCPhys363
namespace ZPN209
noncomputable def bs (h : ℝ) := -2*h^2*q h-p h*(q h+2*h^2/3)
noncomputable def cs (h : ℝ) := 6*h^2*q h-(1+3*h^2)*(q h+2*h^2/3)
noncomputable def qb (h r : ℝ) := r^2+4*h^2/3
theorem sum24 (f : Fin 24 → ℝ) : (∑ k, f k) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 := by
  simp [Fin.sum_univ_succ]
  ring
noncomputable def xx (h r : ℝ) : Mat24 := X
noncomputable def tab_xx_row0 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 9 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_xx_row1 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 10 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_xx_row2 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 11 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_xx_row3 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 18 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_xx_row4 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 19 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_xx_row5 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 20 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_xx_row6 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 15 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_xx_row7 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 16 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_xx_row8 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 17 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_xx_row9 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 0 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_xx_row10 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 1 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_xx_row11 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 2 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_xx_row12 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 21 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_xx_row13 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 22 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_xx_row14 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 23 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_xx_row15 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 6 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_xx_row16 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 7 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_xx_row17 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 8 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_xx_row18 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 3 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_xx_row19 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 4 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_xx_row20 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 5 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_xx_row21 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 12 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_xx_row22 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 13 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_xx_row23 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 14 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_xx (h r : ℝ) : Mat24 := fun i j =>
  match i.val with
  | 0 => tab_xx_row0 h r j
  | 1 => tab_xx_row1 h r j
  | 2 => tab_xx_row2 h r j
  | 3 => tab_xx_row3 h r j
  | 4 => tab_xx_row4 h r j
  | 5 => tab_xx_row5 h r j
  | 6 => tab_xx_row6 h r j
  | 7 => tab_xx_row7 h r j
  | 8 => tab_xx_row8 h r j
  | 9 => tab_xx_row9 h r j
  | 10 => tab_xx_row10 h r j
  | 11 => tab_xx_row11 h r j
  | 12 => tab_xx_row12 h r j
  | 13 => tab_xx_row13 h r j
  | 14 => tab_xx_row14 h r j
  | 15 => tab_xx_row15 h r j
  | 16 => tab_xx_row16 h r j
  | 17 => tab_xx_row17 h r j
  | 18 => tab_xx_row18 h r j
  | 19 => tab_xx_row19 h r j
  | 20 => tab_xx_row20 h r j
  | 21 => tab_xx_row21 h r j
  | 22 => tab_xx_row22 h r j
  | 23 => tab_xx_row23 h r j
  | _ => 0
noncomputable def yy (h r : ℝ) : Mat24 := Y
noncomputable def tab_yy_row0 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 18 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_yy_row1 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 19 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_yy_row2 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 20 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_yy_row3 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 9 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_yy_row4 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 10 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_yy_row5 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 11 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_yy_row6 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 12 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_yy_row7 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 13 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_yy_row8 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 14 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_yy_row9 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 3 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_yy_row10 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 4 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_yy_row11 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 5 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_yy_row12 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 6 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_yy_row13 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 7 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_yy_row14 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 8 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_yy_row15 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 21 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_yy_row16 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 22 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_yy_row17 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 23 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_yy_row18 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 0 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_yy_row19 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 1 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_yy_row20 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 2 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_yy_row21 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 15 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_yy_row22 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 16 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_yy_row23 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 17 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_yy (h r : ℝ) : Mat24 := fun i j =>
  match i.val with
  | 0 => tab_yy_row0 h r j
  | 1 => tab_yy_row1 h r j
  | 2 => tab_yy_row2 h r j
  | 3 => tab_yy_row3 h r j
  | 4 => tab_yy_row4 h r j
  | 5 => tab_yy_row5 h r j
  | 6 => tab_yy_row6 h r j
  | 7 => tab_yy_row7 h r j
  | 8 => tab_yy_row8 h r j
  | 9 => tab_yy_row9 h r j
  | 10 => tab_yy_row10 h r j
  | 11 => tab_yy_row11 h r j
  | 12 => tab_yy_row12 h r j
  | 13 => tab_yy_row13 h r j
  | 14 => tab_yy_row14 h r j
  | 15 => tab_yy_row15 h r j
  | 16 => tab_yy_row16 h r j
  | 17 => tab_yy_row17 h r j
  | 18 => tab_yy_row18 h r j
  | 19 => tab_yy_row19 h r j
  | 20 => tab_yy_row20 h r j
  | 21 => tab_yy_row21 h r j
  | 22 => tab_yy_row22 h r j
  | 23 => tab_yy_row23 h r j
  | _ => 0
noncomputable def ll (h r : ℝ) : Mat24 := L
noncomputable def tab_ll_row0 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | _ => 0
noncomputable def tab_ll_row1 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 2 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_ll_row2 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 1 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_ll_row3 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | _ => 0
noncomputable def tab_ll_row4 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 5 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_ll_row5 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 4 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_ll_row6 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | _ => 0
noncomputable def tab_ll_row7 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 8 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_ll_row8 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 7 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_ll_row9 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | _ => 0
noncomputable def tab_ll_row10 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 11 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_ll_row11 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 10 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_ll_row12 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | _ => 0
noncomputable def tab_ll_row13 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 14 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_ll_row14 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 13 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_ll_row15 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | _ => 0
noncomputable def tab_ll_row16 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 17 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_ll_row17 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 16 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_ll_row18 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | _ => 0
noncomputable def tab_ll_row19 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 20 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_ll_row20 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 19 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_ll_row21 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | _ => 0
noncomputable def tab_ll_row22 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 23 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_ll_row23 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 22 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_ll (h r : ℝ) : Mat24 := fun i j =>
  match i.val with
  | 0 => tab_ll_row0 h r j
  | 1 => tab_ll_row1 h r j
  | 2 => tab_ll_row2 h r j
  | 3 => tab_ll_row3 h r j
  | 4 => tab_ll_row4 h r j
  | 5 => tab_ll_row5 h r j
  | 6 => tab_ll_row6 h r j
  | 7 => tab_ll_row7 h r j
  | 8 => tab_ll_row8 h r j
  | 9 => tab_ll_row9 h r j
  | 10 => tab_ll_row10 h r j
  | 11 => tab_ll_row11 h r j
  | 12 => tab_ll_row12 h r j
  | 13 => tab_ll_row13 h r j
  | 14 => tab_ll_row14 h r j
  | 15 => tab_ll_row15 h r j
  | 16 => tab_ll_row16 h r j
  | 17 => tab_ll_row17 h r j
  | 18 => tab_ll_row18 h r j
  | 19 => tab_ll_row19 h r j
  | 20 => tab_ll_row20 h r j
  | 21 => tab_ll_row21 h r j
  | 22 => tab_ll_row22 h r j
  | 23 => tab_ll_row23 h r j
  | _ => 0
noncomputable def gg (h r : ℝ) : Mat24 := G
noncomputable def tab_gg_row0 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | _ => 0
noncomputable def tab_gg_row1 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 2 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_gg_row2 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 1 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_gg_row3 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | _ => 0
noncomputable def tab_gg_row4 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 5 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_gg_row5 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 4 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_gg_row6 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 21 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_gg_row7 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 8 => (-1/1:ℝ)
  | 22 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_gg_row8 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 7 => (1/1:ℝ)
  | 23 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_gg_row9 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 18 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_gg_row10 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 11 => (-1/1:ℝ)
  | 19 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_gg_row11 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 10 => (1/1:ℝ)
  | 20 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_gg_row12 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | _ => 0
noncomputable def tab_gg_row13 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 14 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_gg_row14 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 13 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_gg_row15 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | _ => 0
noncomputable def tab_gg_row16 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 17 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_gg_row17 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 16 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_gg_row18 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 9 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_gg_row19 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 10 => (1/1:ℝ)
  | 20 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_gg_row20 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 11 => (1/1:ℝ)
  | 19 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_gg_row21 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 6 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_gg_row22 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 7 => (-1/1:ℝ)
  | 23 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_gg_row23 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 8 => (-1/1:ℝ)
  | 22 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_gg (h r : ℝ) : Mat24 := fun i j =>
  match i.val with
  | 0 => tab_gg_row0 h r j
  | 1 => tab_gg_row1 h r j
  | 2 => tab_gg_row2 h r j
  | 3 => tab_gg_row3 h r j
  | 4 => tab_gg_row4 h r j
  | 5 => tab_gg_row5 h r j
  | 6 => tab_gg_row6 h r j
  | 7 => tab_gg_row7 h r j
  | 8 => tab_gg_row8 h r j
  | 9 => tab_gg_row9 h r j
  | 10 => tab_gg_row10 h r j
  | 11 => tab_gg_row11 h r j
  | 12 => tab_gg_row12 h r j
  | 13 => tab_gg_row13 h r j
  | 14 => tab_gg_row14 h r j
  | 15 => tab_gg_row15 h r j
  | 16 => tab_gg_row16 h r j
  | 17 => tab_gg_row17 h r j
  | 18 => tab_gg_row18 h r j
  | 19 => tab_gg_row19 h r j
  | 20 => tab_gg_row20 h r j
  | 21 => tab_gg_row21 h r j
  | 22 => tab_gg_row22 h r j
  | 23 => tab_gg_row23 h r j
  | _ => 0
noncomputable def tx (h r : ℝ) : Mat24 := kr Kmat0 adXf + kr Kmat1 adYf
noncomputable def tab_tx_row0 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 7 => (1/1:ℝ)
  | 23 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_tx_row1 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 6 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_tx_row2 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 21 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_tx_row3 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 8 => (1/1:ℝ)
  | 22 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_tx_row4 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 21 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_tx_row5 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 6 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_tx_row6 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 1 => (-1/1:ℝ)
  | 5 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_tx_row7 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 0 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_tx_row8 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 3 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_tx_row9 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 14 => (1/1:ℝ)
  | 16 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_tx_row10 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 15 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_tx_row11 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 12 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_tx_row12 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 11 => (-1/1:ℝ)
  | 19 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_tx_row13 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 18 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_tx_row14 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 9 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_tx_row15 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 10 => (1/1:ℝ)
  | 20 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_tx_row16 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 9 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_tx_row17 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 18 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_tx_row18 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 13 => (1/1:ℝ)
  | 17 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_tx_row19 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 12 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_tx_row20 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 15 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_tx_row21 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 2 => (-1/1:ℝ)
  | 4 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_tx_row22 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 3 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_tx_row23 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 0 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_tx (h r : ℝ) : Mat24 := fun i j =>
  match i.val with
  | 0 => tab_tx_row0 h r j
  | 1 => tab_tx_row1 h r j
  | 2 => tab_tx_row2 h r j
  | 3 => tab_tx_row3 h r j
  | 4 => tab_tx_row4 h r j
  | 5 => tab_tx_row5 h r j
  | 6 => tab_tx_row6 h r j
  | 7 => tab_tx_row7 h r j
  | 8 => tab_tx_row8 h r j
  | 9 => tab_tx_row9 h r j
  | 10 => tab_tx_row10 h r j
  | 11 => tab_tx_row11 h r j
  | 12 => tab_tx_row12 h r j
  | 13 => tab_tx_row13 h r j
  | 14 => tab_tx_row14 h r j
  | 15 => tab_tx_row15 h r j
  | 16 => tab_tx_row16 h r j
  | 17 => tab_tx_row17 h r j
  | 18 => tab_tx_row18 h r j
  | 19 => tab_tx_row19 h r j
  | 20 => tab_tx_row20 h r j
  | 21 => tab_tx_row21 h r j
  | 22 => tab_tx_row22 h r j
  | 23 => tab_tx_row23 h r j
  | _ => 0
noncomputable def tt (h r : ℝ) : Mat24 := kr Kmat2 adT
noncomputable def tab_tt_row0 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | _ => 0
noncomputable def tab_tt_row1 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 5 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_tt_row2 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 4 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_tt_row3 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | _ => 0
noncomputable def tab_tt_row4 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 2 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_tt_row5 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 1 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_tt_row6 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | _ => 0
noncomputable def tab_tt_row7 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 23 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_tt_row8 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 22 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_tt_row9 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | _ => 0
noncomputable def tab_tt_row10 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 20 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_tt_row11 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 19 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_tt_row12 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | _ => 0
noncomputable def tab_tt_row13 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 17 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_tt_row14 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 16 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_tt_row15 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | _ => 0
noncomputable def tab_tt_row16 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 14 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_tt_row17 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 13 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_tt_row18 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | _ => 0
noncomputable def tab_tt_row19 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 11 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_tt_row20 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 10 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_tt_row21 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | _ => 0
noncomputable def tab_tt_row22 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 8 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_tt_row23 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 7 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_tt (h r : ℝ) : Mat24 := fun i j =>
  match i.val with
  | 0 => tab_tt_row0 h r j
  | 1 => tab_tt_row1 h r j
  | 2 => tab_tt_row2 h r j
  | 3 => tab_tt_row3 h r j
  | 4 => tab_tt_row4 h r j
  | 5 => tab_tt_row5 h r j
  | 6 => tab_tt_row6 h r j
  | 7 => tab_tt_row7 h r j
  | 8 => tab_tt_row8 h r j
  | 9 => tab_tt_row9 h r j
  | 10 => tab_tt_row10 h r j
  | 11 => tab_tt_row11 h r j
  | 12 => tab_tt_row12 h r j
  | 13 => tab_tt_row13 h r j
  | 14 => tab_tt_row14 h r j
  | 15 => tab_tt_row15 h r j
  | 16 => tab_tt_row16 h r j
  | 17 => tab_tt_row17 h r j
  | 18 => tab_tt_row18 h r j
  | 19 => tab_tt_row19 h r j
  | 20 => tab_tt_row20 h r j
  | 21 => tab_tt_row21 h r j
  | 22 => tab_tt_row22 h r j
  | 23 => tab_tt_row23 h r j
  | _ => 0
noncomputable def hh (h r : ℝ) : Mat24 := q h • gg h r - (2 * p h) • ll h r
noncomputable def tab_hh_row0 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | _ => 0
noncomputable def tab_hh_row1 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 2 => (1/1:ℝ) + (-7/3:ℝ)*h^2
  | _ => 0
noncomputable def tab_hh_row2 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 1 => (-1/1:ℝ) + (7/3:ℝ)*h^2
  | _ => 0
noncomputable def tab_hh_row3 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | _ => 0
noncomputable def tab_hh_row4 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 5 => (1/1:ℝ) + (-7/3:ℝ)*h^2
  | _ => 0
noncomputable def tab_hh_row5 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 4 => (-1/1:ℝ) + (7/3:ℝ)*h^2
  | _ => 0
noncomputable def tab_hh_row6 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 21 => (1/1:ℝ) + (1/3:ℝ)*h^2
  | _ => 0
noncomputable def tab_hh_row7 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 8 => (1/1:ℝ) + (-7/3:ℝ)*h^2
  | 22 => (1/1:ℝ) + (1/3:ℝ)*h^2
  | _ => 0
noncomputable def tab_hh_row8 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 7 => (-1/1:ℝ) + (7/3:ℝ)*h^2
  | 23 => (1/1:ℝ) + (1/3:ℝ)*h^2
  | _ => 0
noncomputable def tab_hh_row9 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 18 => (-1/1:ℝ) + (-1/3:ℝ)*h^2
  | _ => 0
noncomputable def tab_hh_row10 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 11 => (1/1:ℝ) + (-7/3:ℝ)*h^2
  | 19 => (-1/1:ℝ) + (-1/3:ℝ)*h^2
  | _ => 0
noncomputable def tab_hh_row11 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 10 => (-1/1:ℝ) + (7/3:ℝ)*h^2
  | 20 => (-1/1:ℝ) + (-1/3:ℝ)*h^2
  | _ => 0
noncomputable def tab_hh_row12 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | _ => 0
noncomputable def tab_hh_row13 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 14 => (1/1:ℝ) + (-7/3:ℝ)*h^2
  | _ => 0
noncomputable def tab_hh_row14 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 13 => (-1/1:ℝ) + (7/3:ℝ)*h^2
  | _ => 0
noncomputable def tab_hh_row15 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | _ => 0
noncomputable def tab_hh_row16 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 17 => (1/1:ℝ) + (-7/3:ℝ)*h^2
  | _ => 0
noncomputable def tab_hh_row17 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 16 => (-1/1:ℝ) + (7/3:ℝ)*h^2
  | _ => 0
noncomputable def tab_hh_row18 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 9 => (1/1:ℝ) + (1/3:ℝ)*h^2
  | _ => 0
noncomputable def tab_hh_row19 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 10 => (1/1:ℝ) + (1/3:ℝ)*h^2
  | 20 => (1/1:ℝ) + (-7/3:ℝ)*h^2
  | _ => 0
noncomputable def tab_hh_row20 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 11 => (1/1:ℝ) + (1/3:ℝ)*h^2
  | 19 => (-1/1:ℝ) + (7/3:ℝ)*h^2
  | _ => 0
noncomputable def tab_hh_row21 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 6 => (-1/1:ℝ) + (-1/3:ℝ)*h^2
  | _ => 0
noncomputable def tab_hh_row22 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 7 => (-1/1:ℝ) + (-1/3:ℝ)*h^2
  | 23 => (1/1:ℝ) + (-7/3:ℝ)*h^2
  | _ => 0
noncomputable def tab_hh_row23 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 8 => (-1/1:ℝ) + (-1/3:ℝ)*h^2
  | 22 => (-1/1:ℝ) + (7/3:ℝ)*h^2
  | _ => 0
noncomputable def tab_hh (h r : ℝ) : Mat24 := fun i j =>
  match i.val with
  | 0 => tab_hh_row0 h r j
  | 1 => tab_hh_row1 h r j
  | 2 => tab_hh_row2 h r j
  | 3 => tab_hh_row3 h r j
  | 4 => tab_hh_row4 h r j
  | 5 => tab_hh_row5 h r j
  | 6 => tab_hh_row6 h r j
  | 7 => tab_hh_row7 h r j
  | 8 => tab_hh_row8 h r j
  | 9 => tab_hh_row9 h r j
  | 10 => tab_hh_row10 h r j
  | 11 => tab_hh_row11 h r j
  | 12 => tab_hh_row12 h r j
  | 13 => tab_hh_row13 h r j
  | 14 => tab_hh_row14 h r j
  | 15 => tab_hh_row15 h r j
  | 16 => tab_hh_row16 h r j
  | 17 => tab_hh_row17 h r j
  | 18 => tab_hh_row18 h r j
  | 19 => tab_hh_row19 h r j
  | 20 => tab_hh_row20 h r j
  | 21 => tab_hh_row21 h r j
  | 22 => tab_hh_row22 h r j
  | 23 => tab_hh_row23 h r j
  | _ => 0
noncomputable def bb (h r : ℝ) : Mat24 := p h • tx h r + (1 + 3*h^2) • tt h r
noncomputable def tab_bb_row0 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 7 => (1/1:ℝ) + (-1/1:ℝ)*h^2
  | 23 => (1/1:ℝ) + (-1/1:ℝ)*h^2
  | _ => 0
noncomputable def tab_bb_row1 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 5 => (-1/1:ℝ) + (-3/1:ℝ)*h^2
  | 6 => (-1/1:ℝ) + (1/1:ℝ)*h^2
  | _ => 0
noncomputable def tab_bb_row2 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 4 => (1/1:ℝ) + (3/1:ℝ)*h^2
  | 21 => (-1/1:ℝ) + (1/1:ℝ)*h^2
  | _ => 0
noncomputable def tab_bb_row3 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 8 => (1/1:ℝ) + (-1/1:ℝ)*h^2
  | 22 => (-1/1:ℝ) + (1/1:ℝ)*h^2
  | _ => 0
noncomputable def tab_bb_row4 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 2 => (1/1:ℝ) + (3/1:ℝ)*h^2
  | 21 => (1/1:ℝ) + (-1/1:ℝ)*h^2
  | _ => 0
noncomputable def tab_bb_row5 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 1 => (-1/1:ℝ) + (-3/1:ℝ)*h^2
  | 6 => (-1/1:ℝ) + (1/1:ℝ)*h^2
  | _ => 0
noncomputable def tab_bb_row6 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 1 => (-1/1:ℝ) + (1/1:ℝ)*h^2
  | 5 => (-1/1:ℝ) + (1/1:ℝ)*h^2
  | _ => 0
noncomputable def tab_bb_row7 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 0 => (1/1:ℝ) + (-1/1:ℝ)*h^2
  | 23 => (-1/1:ℝ) + (-3/1:ℝ)*h^2
  | _ => 0
noncomputable def tab_bb_row8 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 3 => (1/1:ℝ) + (-1/1:ℝ)*h^2
  | 22 => (1/1:ℝ) + (3/1:ℝ)*h^2
  | _ => 0
noncomputable def tab_bb_row9 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 14 => (1/1:ℝ) + (-1/1:ℝ)*h^2
  | 16 => (-1/1:ℝ) + (1/1:ℝ)*h^2
  | _ => 0
noncomputable def tab_bb_row10 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 15 => (1/1:ℝ) + (-1/1:ℝ)*h^2
  | 20 => (-1/1:ℝ) + (-3/1:ℝ)*h^2
  | _ => 0
noncomputable def tab_bb_row11 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 12 => (-1/1:ℝ) + (1/1:ℝ)*h^2
  | 19 => (1/1:ℝ) + (3/1:ℝ)*h^2
  | _ => 0
noncomputable def tab_bb_row12 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 11 => (-1/1:ℝ) + (1/1:ℝ)*h^2
  | 19 => (-1/1:ℝ) + (1/1:ℝ)*h^2
  | _ => 0
noncomputable def tab_bb_row13 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 17 => (1/1:ℝ) + (3/1:ℝ)*h^2
  | 18 => (1/1:ℝ) + (-1/1:ℝ)*h^2
  | _ => 0
noncomputable def tab_bb_row14 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 9 => (1/1:ℝ) + (-1/1:ℝ)*h^2
  | 16 => (-1/1:ℝ) + (-3/1:ℝ)*h^2
  | _ => 0
noncomputable def tab_bb_row15 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 10 => (1/1:ℝ) + (-1/1:ℝ)*h^2
  | 20 => (-1/1:ℝ) + (1/1:ℝ)*h^2
  | _ => 0
noncomputable def tab_bb_row16 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 9 => (-1/1:ℝ) + (1/1:ℝ)*h^2
  | 14 => (-1/1:ℝ) + (-3/1:ℝ)*h^2
  | _ => 0
noncomputable def tab_bb_row17 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 13 => (1/1:ℝ) + (3/1:ℝ)*h^2
  | 18 => (1/1:ℝ) + (-1/1:ℝ)*h^2
  | _ => 0
noncomputable def tab_bb_row18 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 13 => (1/1:ℝ) + (-1/1:ℝ)*h^2
  | 17 => (1/1:ℝ) + (-1/1:ℝ)*h^2
  | _ => 0
noncomputable def tab_bb_row19 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 11 => (1/1:ℝ) + (3/1:ℝ)*h^2
  | 12 => (-1/1:ℝ) + (1/1:ℝ)*h^2
  | _ => 0
noncomputable def tab_bb_row20 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 10 => (-1/1:ℝ) + (-3/1:ℝ)*h^2
  | 15 => (-1/1:ℝ) + (1/1:ℝ)*h^2
  | _ => 0
noncomputable def tab_bb_row21 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 2 => (-1/1:ℝ) + (1/1:ℝ)*h^2
  | 4 => (1/1:ℝ) + (-1/1:ℝ)*h^2
  | _ => 0
noncomputable def tab_bb_row22 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 3 => (-1/1:ℝ) + (1/1:ℝ)*h^2
  | 8 => (1/1:ℝ) + (3/1:ℝ)*h^2
  | _ => 0
noncomputable def tab_bb_row23 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 0 => (1/1:ℝ) + (-1/1:ℝ)*h^2
  | 7 => (-1/1:ℝ) + (-3/1:ℝ)*h^2
  | _ => 0
noncomputable def tab_bb (h r : ℝ) : Mat24 := fun i j =>
  match i.val with
  | 0 => tab_bb_row0 h r j
  | 1 => tab_bb_row1 h r j
  | 2 => tab_bb_row2 h r j
  | 3 => tab_bb_row3 h r j
  | 4 => tab_bb_row4 h r j
  | 5 => tab_bb_row5 h r j
  | 6 => tab_bb_row6 h r j
  | 7 => tab_bb_row7 h r j
  | 8 => tab_bb_row8 h r j
  | 9 => tab_bb_row9 h r j
  | 10 => tab_bb_row10 h r j
  | 11 => tab_bb_row11 h r j
  | 12 => tab_bb_row12 h r j
  | 13 => tab_bb_row13 h r j
  | 14 => tab_bb_row14 h r j
  | 15 => tab_bb_row15 h r j
  | 16 => tab_bb_row16 h r j
  | 17 => tab_bb_row17 h r j
  | 18 => tab_bb_row18 h r j
  | 19 => tab_bb_row19 h r j
  | 20 => tab_bb_row20 h r j
  | 21 => tab_bb_row21 h r j
  | 22 => tab_bb_row22 h r j
  | 23 => tab_bb_row23 h r j
  | _ => 0
noncomputable def yh (h r : ℝ) : Mat24 := yy h r * hh h r
noncomputable def tab_yh_row0 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 9 => (-1/1:ℝ) + (-1/3:ℝ)*h^2
  | _ => 0
noncomputable def tab_yh_row1 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 10 => (-1/1:ℝ) + (-1/3:ℝ)*h^2
  | 20 => (-1/1:ℝ) + (7/3:ℝ)*h^2
  | _ => 0
noncomputable def tab_yh_row2 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 11 => (-1/1:ℝ) + (-1/3:ℝ)*h^2
  | 19 => (1/1:ℝ) + (-7/3:ℝ)*h^2
  | _ => 0
noncomputable def tab_yh_row3 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 18 => (1/1:ℝ) + (1/3:ℝ)*h^2
  | _ => 0
noncomputable def tab_yh_row4 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 11 => (-1/1:ℝ) + (7/3:ℝ)*h^2
  | 19 => (1/1:ℝ) + (1/3:ℝ)*h^2
  | _ => 0
noncomputable def tab_yh_row5 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 10 => (1/1:ℝ) + (-7/3:ℝ)*h^2
  | 20 => (1/1:ℝ) + (1/3:ℝ)*h^2
  | _ => 0
noncomputable def tab_yh_row6 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | _ => 0
noncomputable def tab_yh_row7 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 14 => (1/1:ℝ) + (-7/3:ℝ)*h^2
  | _ => 0
noncomputable def tab_yh_row8 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 13 => (-1/1:ℝ) + (7/3:ℝ)*h^2
  | _ => 0
noncomputable def tab_yh_row9 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | _ => 0
noncomputable def tab_yh_row10 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 5 => (1/1:ℝ) + (-7/3:ℝ)*h^2
  | _ => 0
noncomputable def tab_yh_row11 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 4 => (-1/1:ℝ) + (7/3:ℝ)*h^2
  | _ => 0
noncomputable def tab_yh_row12 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 21 => (-1/1:ℝ) + (-1/3:ℝ)*h^2
  | _ => 0
noncomputable def tab_yh_row13 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 8 => (-1/1:ℝ) + (7/3:ℝ)*h^2
  | 22 => (-1/1:ℝ) + (-1/3:ℝ)*h^2
  | _ => 0
noncomputable def tab_yh_row14 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 7 => (1/1:ℝ) + (-7/3:ℝ)*h^2
  | 23 => (-1/1:ℝ) + (-1/3:ℝ)*h^2
  | _ => 0
noncomputable def tab_yh_row15 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 6 => (1/1:ℝ) + (1/3:ℝ)*h^2
  | _ => 0
noncomputable def tab_yh_row16 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 7 => (1/1:ℝ) + (1/3:ℝ)*h^2
  | 23 => (-1/1:ℝ) + (7/3:ℝ)*h^2
  | _ => 0
noncomputable def tab_yh_row17 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 8 => (1/1:ℝ) + (1/3:ℝ)*h^2
  | 22 => (1/1:ℝ) + (-7/3:ℝ)*h^2
  | _ => 0
noncomputable def tab_yh_row18 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | _ => 0
noncomputable def tab_yh_row19 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 2 => (1/1:ℝ) + (-7/3:ℝ)*h^2
  | _ => 0
noncomputable def tab_yh_row20 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 1 => (-1/1:ℝ) + (7/3:ℝ)*h^2
  | _ => 0
noncomputable def tab_yh_row21 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | _ => 0
noncomputable def tab_yh_row22 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 17 => (1/1:ℝ) + (-7/3:ℝ)*h^2
  | _ => 0
noncomputable def tab_yh_row23 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 16 => (-1/1:ℝ) + (7/3:ℝ)*h^2
  | _ => 0
noncomputable def tab_yh (h r : ℝ) : Mat24 := fun i j =>
  match i.val with
  | 0 => tab_yh_row0 h r j
  | 1 => tab_yh_row1 h r j
  | 2 => tab_yh_row2 h r j
  | 3 => tab_yh_row3 h r j
  | 4 => tab_yh_row4 h r j
  | 5 => tab_yh_row5 h r j
  | 6 => tab_yh_row6 h r j
  | 7 => tab_yh_row7 h r j
  | 8 => tab_yh_row8 h r j
  | 9 => tab_yh_row9 h r j
  | 10 => tab_yh_row10 h r j
  | 11 => tab_yh_row11 h r j
  | 12 => tab_yh_row12 h r j
  | 13 => tab_yh_row13 h r j
  | 14 => tab_yh_row14 h r j
  | 15 => tab_yh_row15 h r j
  | 16 => tab_yh_row16 h r j
  | 17 => tab_yh_row17 h r j
  | 18 => tab_yh_row18 h r j
  | 19 => tab_yh_row19 h r j
  | 20 => tab_yh_row20 h r j
  | 21 => tab_yh_row21 h r j
  | 22 => tab_yh_row22 h r j
  | 23 => tab_yh_row23 h r j
  | _ => 0
noncomputable def xyh (h r : ℝ) : Mat24 := xx h r * yh h r
noncomputable def tab_xyh_row0 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | _ => 0
noncomputable def tab_xyh_row1 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 5 => (-1/1:ℝ) + (7/3:ℝ)*h^2
  | _ => 0
noncomputable def tab_xyh_row2 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 4 => (1/1:ℝ) + (-7/3:ℝ)*h^2
  | _ => 0
noncomputable def tab_xyh_row3 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | _ => 0
noncomputable def tab_xyh_row4 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 2 => (1/1:ℝ) + (-7/3:ℝ)*h^2
  | _ => 0
noncomputable def tab_xyh_row5 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 1 => (-1/1:ℝ) + (7/3:ℝ)*h^2
  | _ => 0
noncomputable def tab_xyh_row6 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 6 => (-1/1:ℝ) + (-1/3:ℝ)*h^2
  | _ => 0
noncomputable def tab_xyh_row7 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 7 => (-1/1:ℝ) + (-1/3:ℝ)*h^2
  | 23 => (1/1:ℝ) + (-7/3:ℝ)*h^2
  | _ => 0
noncomputable def tab_xyh_row8 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 8 => (-1/1:ℝ) + (-1/3:ℝ)*h^2
  | 22 => (-1/1:ℝ) + (7/3:ℝ)*h^2
  | _ => 0
noncomputable def tab_xyh_row9 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 9 => (-1/1:ℝ) + (-1/3:ℝ)*h^2
  | _ => 0
noncomputable def tab_xyh_row10 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 10 => (-1/1:ℝ) + (-1/3:ℝ)*h^2
  | 20 => (-1/1:ℝ) + (7/3:ℝ)*h^2
  | _ => 0
noncomputable def tab_xyh_row11 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 11 => (-1/1:ℝ) + (-1/3:ℝ)*h^2
  | 19 => (1/1:ℝ) + (-7/3:ℝ)*h^2
  | _ => 0
noncomputable def tab_xyh_row12 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | _ => 0
noncomputable def tab_xyh_row13 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 17 => (-1/1:ℝ) + (7/3:ℝ)*h^2
  | _ => 0
noncomputable def tab_xyh_row14 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 16 => (1/1:ℝ) + (-7/3:ℝ)*h^2
  | _ => 0
noncomputable def tab_xyh_row15 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | _ => 0
noncomputable def tab_xyh_row16 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 14 => (1/1:ℝ) + (-7/3:ℝ)*h^2
  | _ => 0
noncomputable def tab_xyh_row17 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 13 => (-1/1:ℝ) + (7/3:ℝ)*h^2
  | _ => 0
noncomputable def tab_xyh_row18 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 18 => (-1/1:ℝ) + (-1/3:ℝ)*h^2
  | _ => 0
noncomputable def tab_xyh_row19 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 11 => (1/1:ℝ) + (-7/3:ℝ)*h^2
  | 19 => (-1/1:ℝ) + (-1/3:ℝ)*h^2
  | _ => 0
noncomputable def tab_xyh_row20 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 10 => (-1/1:ℝ) + (7/3:ℝ)*h^2
  | 20 => (-1/1:ℝ) + (-1/3:ℝ)*h^2
  | _ => 0
noncomputable def tab_xyh_row21 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 21 => (-1/1:ℝ) + (-1/3:ℝ)*h^2
  | _ => 0
noncomputable def tab_xyh_row22 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 8 => (-1/1:ℝ) + (7/3:ℝ)*h^2
  | 22 => (-1/1:ℝ) + (-1/3:ℝ)*h^2
  | _ => 0
noncomputable def tab_xyh_row23 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 7 => (1/1:ℝ) + (-7/3:ℝ)*h^2
  | 23 => (-1/1:ℝ) + (-1/3:ℝ)*h^2
  | _ => 0
noncomputable def tab_xyh (h r : ℝ) : Mat24 := fun i j =>
  match i.val with
  | 0 => tab_xyh_row0 h r j
  | 1 => tab_xyh_row1 h r j
  | 2 => tab_xyh_row2 h r j
  | 3 => tab_xyh_row3 h r j
  | 4 => tab_xyh_row4 h r j
  | 5 => tab_xyh_row5 h r j
  | 6 => tab_xyh_row6 h r j
  | 7 => tab_xyh_row7 h r j
  | 8 => tab_xyh_row8 h r j
  | 9 => tab_xyh_row9 h r j
  | 10 => tab_xyh_row10 h r j
  | 11 => tab_xyh_row11 h r j
  | 12 => tab_xyh_row12 h r j
  | 13 => tab_xyh_row13 h r j
  | 14 => tab_xyh_row14 h r j
  | 15 => tab_xyh_row15 h r j
  | 16 => tab_xyh_row16 h r j
  | 17 => tab_xyh_row17 h r j
  | 18 => tab_xyh_row18 h r j
  | 19 => tab_xyh_row19 h r j
  | 20 => tab_xyh_row20 h r j
  | 21 => tab_xyh_row21 h r j
  | 22 => tab_xyh_row22 h r j
  | 23 => tab_xyh_row23 h r j
  | _ => 0
noncomputable def xb (h r : ℝ) : Mat24 := xx h r * bb h r
noncomputable def tab_xb_row0 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 14 => (-1/1:ℝ) + (1/1:ℝ)*h^2
  | 16 => (1/1:ℝ) + (-1/1:ℝ)*h^2
  | _ => 0
noncomputable def tab_xb_row1 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 15 => (-1/1:ℝ) + (1/1:ℝ)*h^2
  | 20 => (1/1:ℝ) + (3/1:ℝ)*h^2
  | _ => 0
noncomputable def tab_xb_row2 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 12 => (1/1:ℝ) + (-1/1:ℝ)*h^2
  | 19 => (-1/1:ℝ) + (-3/1:ℝ)*h^2
  | _ => 0
noncomputable def tab_xb_row3 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 13 => (1/1:ℝ) + (-1/1:ℝ)*h^2
  | 17 => (1/1:ℝ) + (-1/1:ℝ)*h^2
  | _ => 0
noncomputable def tab_xb_row4 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 11 => (1/1:ℝ) + (3/1:ℝ)*h^2
  | 12 => (-1/1:ℝ) + (1/1:ℝ)*h^2
  | _ => 0
noncomputable def tab_xb_row5 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 10 => (-1/1:ℝ) + (-3/1:ℝ)*h^2
  | 15 => (-1/1:ℝ) + (1/1:ℝ)*h^2
  | _ => 0
noncomputable def tab_xb_row6 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 10 => (-1/1:ℝ) + (1/1:ℝ)*h^2
  | 20 => (1/1:ℝ) + (-1/1:ℝ)*h^2
  | _ => 0
noncomputable def tab_xb_row7 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 9 => (1/1:ℝ) + (-1/1:ℝ)*h^2
  | 14 => (1/1:ℝ) + (3/1:ℝ)*h^2
  | _ => 0
noncomputable def tab_xb_row8 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 13 => (-1/1:ℝ) + (-3/1:ℝ)*h^2
  | 18 => (-1/1:ℝ) + (1/1:ℝ)*h^2
  | _ => 0
noncomputable def tab_xb_row9 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 7 => (1/1:ℝ) + (-1/1:ℝ)*h^2
  | 23 => (1/1:ℝ) + (-1/1:ℝ)*h^2
  | _ => 0
noncomputable def tab_xb_row10 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 5 => (-1/1:ℝ) + (-3/1:ℝ)*h^2
  | 6 => (-1/1:ℝ) + (1/1:ℝ)*h^2
  | _ => 0
noncomputable def tab_xb_row11 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 4 => (1/1:ℝ) + (3/1:ℝ)*h^2
  | 21 => (-1/1:ℝ) + (1/1:ℝ)*h^2
  | _ => 0
noncomputable def tab_xb_row12 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 2 => (1/1:ℝ) + (-1/1:ℝ)*h^2
  | 4 => (-1/1:ℝ) + (1/1:ℝ)*h^2
  | _ => 0
noncomputable def tab_xb_row13 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 3 => (1/1:ℝ) + (-1/1:ℝ)*h^2
  | 8 => (-1/1:ℝ) + (-3/1:ℝ)*h^2
  | _ => 0
noncomputable def tab_xb_row14 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 0 => (-1/1:ℝ) + (1/1:ℝ)*h^2
  | 7 => (1/1:ℝ) + (3/1:ℝ)*h^2
  | _ => 0
noncomputable def tab_xb_row15 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 1 => (-1/1:ℝ) + (1/1:ℝ)*h^2
  | 5 => (-1/1:ℝ) + (1/1:ℝ)*h^2
  | _ => 0
noncomputable def tab_xb_row16 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 0 => (1/1:ℝ) + (-1/1:ℝ)*h^2
  | 23 => (-1/1:ℝ) + (-3/1:ℝ)*h^2
  | _ => 0
noncomputable def tab_xb_row17 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 3 => (1/1:ℝ) + (-1/1:ℝ)*h^2
  | 22 => (1/1:ℝ) + (3/1:ℝ)*h^2
  | _ => 0
noncomputable def tab_xb_row18 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 8 => (-1/1:ℝ) + (1/1:ℝ)*h^2
  | 22 => (1/1:ℝ) + (-1/1:ℝ)*h^2
  | _ => 0
noncomputable def tab_xb_row19 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 2 => (-1/1:ℝ) + (-3/1:ℝ)*h^2
  | 21 => (-1/1:ℝ) + (1/1:ℝ)*h^2
  | _ => 0
noncomputable def tab_xb_row20 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 1 => (1/1:ℝ) + (3/1:ℝ)*h^2
  | 6 => (1/1:ℝ) + (-1/1:ℝ)*h^2
  | _ => 0
noncomputable def tab_xb_row21 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 11 => (-1/1:ℝ) + (1/1:ℝ)*h^2
  | 19 => (-1/1:ℝ) + (1/1:ℝ)*h^2
  | _ => 0
noncomputable def tab_xb_row22 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 17 => (1/1:ℝ) + (3/1:ℝ)*h^2
  | 18 => (1/1:ℝ) + (-1/1:ℝ)*h^2
  | _ => 0
noncomputable def tab_xb_row23 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 9 => (1/1:ℝ) + (-1/1:ℝ)*h^2
  | 16 => (-1/1:ℝ) + (-3/1:ℝ)*h^2
  | _ => 0
noncomputable def tab_xb (h r : ℝ) : Mat24 := fun i j =>
  match i.val with
  | 0 => tab_xb_row0 h r j
  | 1 => tab_xb_row1 h r j
  | 2 => tab_xb_row2 h r j
  | 3 => tab_xb_row3 h r j
  | 4 => tab_xb_row4 h r j
  | 5 => tab_xb_row5 h r j
  | 6 => tab_xb_row6 h r j
  | 7 => tab_xb_row7 h r j
  | 8 => tab_xb_row8 h r j
  | 9 => tab_xb_row9 h r j
  | 10 => tab_xb_row10 h r j
  | 11 => tab_xb_row11 h r j
  | 12 => tab_xb_row12 h r j
  | 13 => tab_xb_row13 h r j
  | 14 => tab_xb_row14 h r j
  | 15 => tab_xb_row15 h r j
  | 16 => tab_xb_row16 h r j
  | 17 => tab_xb_row17 h r j
  | 18 => tab_xb_row18 h r j
  | 19 => tab_xb_row19 h r j
  | 20 => tab_xb_row20 h r j
  | 21 => tab_xb_row21 h r j
  | 22 => tab_xb_row22 h r j
  | 23 => tab_xb_row23 h r j
  | _ => 0
noncomputable def aa (h r : ℝ) : Mat24 := h^2 • yh h r - (h*r) • xyh h r + (h*r) • bb h r - r^2 • xb h r - (h*r*q h/2) • (1 : Mat24)
noncomputable def tab_aa_row0 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 0 => (-1/2:ℝ)*h*r + (-1/6:ℝ)*h^3*r
  | 7 => (1/1:ℝ)*h*r + (-1/1:ℝ)*h^3*r
  | 9 => (-1/1:ℝ)*h^2 + (-1/3:ℝ)*h^4
  | 14 => (1/1:ℝ)*r^2 + (-1/1:ℝ)*h^2*r^2
  | 16 => (-1/1:ℝ)*r^2 + (1/1:ℝ)*h^2*r^2
  | 23 => (1/1:ℝ)*h*r + (-1/1:ℝ)*h^3*r
  | _ => 0
noncomputable def tab_aa_row1 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 1 => (-1/2:ℝ)*h*r + (-1/6:ℝ)*h^3*r
  | 5 => (-16/3:ℝ)*h^3*r
  | 6 => (-1/1:ℝ)*h*r + (1/1:ℝ)*h^3*r
  | 10 => (-1/1:ℝ)*h^2 + (-1/3:ℝ)*h^4
  | 15 => (1/1:ℝ)*r^2 + (-1/1:ℝ)*h^2*r^2
  | 20 => (-1/1:ℝ)*r^2 + (-1/1:ℝ)*h^2 + (-3/1:ℝ)*h^2*r^2 + (7/3:ℝ)*h^4
  | _ => 0
noncomputable def tab_aa_row2 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 2 => (-1/2:ℝ)*h*r + (-1/6:ℝ)*h^3*r
  | 4 => (16/3:ℝ)*h^3*r
  | 11 => (-1/1:ℝ)*h^2 + (-1/3:ℝ)*h^4
  | 12 => (-1/1:ℝ)*r^2 + (1/1:ℝ)*h^2*r^2
  | 19 => (1/1:ℝ)*r^2 + (1/1:ℝ)*h^2 + (3/1:ℝ)*h^2*r^2 + (-7/3:ℝ)*h^4
  | 21 => (-1/1:ℝ)*h*r + (1/1:ℝ)*h^3*r
  | _ => 0
noncomputable def tab_aa_row3 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 3 => (-1/2:ℝ)*h*r + (-1/6:ℝ)*h^3*r
  | 8 => (1/1:ℝ)*h*r + (-1/1:ℝ)*h^3*r
  | 13 => (-1/1:ℝ)*r^2 + (1/1:ℝ)*h^2*r^2
  | 17 => (-1/1:ℝ)*r^2 + (1/1:ℝ)*h^2*r^2
  | 18 => (1/1:ℝ)*h^2 + (1/3:ℝ)*h^4
  | 22 => (-1/1:ℝ)*h*r + (1/1:ℝ)*h^3*r
  | _ => 0
noncomputable def tab_aa_row4 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 2 => (16/3:ℝ)*h^3*r
  | 4 => (-1/2:ℝ)*h*r + (-1/6:ℝ)*h^3*r
  | 11 => (-1/1:ℝ)*r^2 + (-1/1:ℝ)*h^2 + (-3/1:ℝ)*h^2*r^2 + (7/3:ℝ)*h^4
  | 12 => (1/1:ℝ)*r^2 + (-1/1:ℝ)*h^2*r^2
  | 19 => (1/1:ℝ)*h^2 + (1/3:ℝ)*h^4
  | 21 => (1/1:ℝ)*h*r + (-1/1:ℝ)*h^3*r
  | _ => 0
noncomputable def tab_aa_row5 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 1 => (-16/3:ℝ)*h^3*r
  | 5 => (-1/2:ℝ)*h*r + (-1/6:ℝ)*h^3*r
  | 6 => (-1/1:ℝ)*h*r + (1/1:ℝ)*h^3*r
  | 10 => (1/1:ℝ)*r^2 + (1/1:ℝ)*h^2 + (3/1:ℝ)*h^2*r^2 + (-7/3:ℝ)*h^4
  | 15 => (1/1:ℝ)*r^2 + (-1/1:ℝ)*h^2*r^2
  | 20 => (1/1:ℝ)*h^2 + (1/3:ℝ)*h^4
  | _ => 0
noncomputable def tab_aa_row6 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 1 => (-1/1:ℝ)*h*r + (1/1:ℝ)*h^3*r
  | 5 => (-1/1:ℝ)*h*r + (1/1:ℝ)*h^3*r
  | 6 => (1/2:ℝ)*h*r + (1/6:ℝ)*h^3*r
  | 10 => (1/1:ℝ)*r^2 + (-1/1:ℝ)*h^2*r^2
  | 20 => (-1/1:ℝ)*r^2 + (1/1:ℝ)*h^2*r^2
  | _ => 0
noncomputable def tab_aa_row7 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 0 => (1/1:ℝ)*h*r + (-1/1:ℝ)*h^3*r
  | 7 => (1/2:ℝ)*h*r + (1/6:ℝ)*h^3*r
  | 9 => (-1/1:ℝ)*r^2 + (1/1:ℝ)*h^2*r^2
  | 14 => (-1/1:ℝ)*r^2 + (1/1:ℝ)*h^2 + (-3/1:ℝ)*h^2*r^2 + (-7/3:ℝ)*h^4
  | 23 => (-2/1:ℝ)*h*r + (-2/3:ℝ)*h^3*r
  | _ => 0
noncomputable def tab_aa_row8 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 3 => (1/1:ℝ)*h*r + (-1/1:ℝ)*h^3*r
  | 8 => (1/2:ℝ)*h*r + (1/6:ℝ)*h^3*r
  | 13 => (1/1:ℝ)*r^2 + (-1/1:ℝ)*h^2 + (3/1:ℝ)*h^2*r^2 + (7/3:ℝ)*h^4
  | 18 => (1/1:ℝ)*r^2 + (-1/1:ℝ)*h^2*r^2
  | 22 => (2/1:ℝ)*h*r + (2/3:ℝ)*h^3*r
  | _ => 0
noncomputable def tab_aa_row9 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 7 => (-1/1:ℝ)*r^2 + (1/1:ℝ)*h^2*r^2
  | 9 => (1/2:ℝ)*h*r + (1/6:ℝ)*h^3*r
  | 14 => (1/1:ℝ)*h*r + (-1/1:ℝ)*h^3*r
  | 16 => (-1/1:ℝ)*h*r + (1/1:ℝ)*h^3*r
  | 23 => (-1/1:ℝ)*r^2 + (1/1:ℝ)*h^2*r^2
  | _ => 0
noncomputable def tab_aa_row10 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 5 => (1/1:ℝ)*r^2 + (1/1:ℝ)*h^2 + (3/1:ℝ)*h^2*r^2 + (-7/3:ℝ)*h^4
  | 6 => (1/1:ℝ)*r^2 + (-1/1:ℝ)*h^2*r^2
  | 10 => (1/2:ℝ)*h*r + (1/6:ℝ)*h^3*r
  | 15 => (1/1:ℝ)*h*r + (-1/1:ℝ)*h^3*r
  | 20 => (-16/3:ℝ)*h^3*r
  | _ => 0
noncomputable def tab_aa_row11 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 4 => (-1/1:ℝ)*r^2 + (-1/1:ℝ)*h^2 + (-3/1:ℝ)*h^2*r^2 + (7/3:ℝ)*h^4
  | 11 => (1/2:ℝ)*h*r + (1/6:ℝ)*h^3*r
  | 12 => (-1/1:ℝ)*h*r + (1/1:ℝ)*h^3*r
  | 19 => (16/3:ℝ)*h^3*r
  | 21 => (1/1:ℝ)*r^2 + (-1/1:ℝ)*h^2*r^2
  | _ => 0
noncomputable def tab_aa_row12 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 2 => (-1/1:ℝ)*r^2 + (1/1:ℝ)*h^2*r^2
  | 4 => (1/1:ℝ)*r^2 + (-1/1:ℝ)*h^2*r^2
  | 11 => (-1/1:ℝ)*h*r + (1/1:ℝ)*h^3*r
  | 12 => (-1/2:ℝ)*h*r + (-1/6:ℝ)*h^3*r
  | 19 => (-1/1:ℝ)*h*r + (1/1:ℝ)*h^3*r
  | 21 => (-1/1:ℝ)*h^2 + (-1/3:ℝ)*h^4
  | _ => 0
noncomputable def tab_aa_row13 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 3 => (-1/1:ℝ)*r^2 + (1/1:ℝ)*h^2*r^2
  | 8 => (1/1:ℝ)*r^2 + (-1/1:ℝ)*h^2 + (3/1:ℝ)*h^2*r^2 + (7/3:ℝ)*h^4
  | 13 => (-1/2:ℝ)*h*r + (-1/6:ℝ)*h^3*r
  | 17 => (2/1:ℝ)*h*r + (2/3:ℝ)*h^3*r
  | 18 => (1/1:ℝ)*h*r + (-1/1:ℝ)*h^3*r
  | 22 => (-1/1:ℝ)*h^2 + (-1/3:ℝ)*h^4
  | _ => 0
noncomputable def tab_aa_row14 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 0 => (1/1:ℝ)*r^2 + (-1/1:ℝ)*h^2*r^2
  | 7 => (-1/1:ℝ)*r^2 + (1/1:ℝ)*h^2 + (-3/1:ℝ)*h^2*r^2 + (-7/3:ℝ)*h^4
  | 9 => (1/1:ℝ)*h*r + (-1/1:ℝ)*h^3*r
  | 14 => (-1/2:ℝ)*h*r + (-1/6:ℝ)*h^3*r
  | 16 => (-2/1:ℝ)*h*r + (-2/3:ℝ)*h^3*r
  | 23 => (-1/1:ℝ)*h^2 + (-1/3:ℝ)*h^4
  | _ => 0
noncomputable def tab_aa_row15 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 1 => (1/1:ℝ)*r^2 + (-1/1:ℝ)*h^2*r^2
  | 5 => (1/1:ℝ)*r^2 + (-1/1:ℝ)*h^2*r^2
  | 6 => (1/1:ℝ)*h^2 + (1/3:ℝ)*h^4
  | 10 => (1/1:ℝ)*h*r + (-1/1:ℝ)*h^3*r
  | 15 => (-1/2:ℝ)*h*r + (-1/6:ℝ)*h^3*r
  | 20 => (-1/1:ℝ)*h*r + (1/1:ℝ)*h^3*r
  | _ => 0
noncomputable def tab_aa_row16 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 0 => (-1/1:ℝ)*r^2 + (1/1:ℝ)*h^2*r^2
  | 7 => (1/1:ℝ)*h^2 + (1/3:ℝ)*h^4
  | 9 => (-1/1:ℝ)*h*r + (1/1:ℝ)*h^3*r
  | 14 => (-2/1:ℝ)*h*r + (-2/3:ℝ)*h^3*r
  | 16 => (-1/2:ℝ)*h*r + (-1/6:ℝ)*h^3*r
  | 23 => (1/1:ℝ)*r^2 + (-1/1:ℝ)*h^2 + (3/1:ℝ)*h^2*r^2 + (7/3:ℝ)*h^4
  | _ => 0
noncomputable def tab_aa_row17 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 3 => (-1/1:ℝ)*r^2 + (1/1:ℝ)*h^2*r^2
  | 8 => (1/1:ℝ)*h^2 + (1/3:ℝ)*h^4
  | 13 => (2/1:ℝ)*h*r + (2/3:ℝ)*h^3*r
  | 17 => (-1/2:ℝ)*h*r + (-1/6:ℝ)*h^3*r
  | 18 => (1/1:ℝ)*h*r + (-1/1:ℝ)*h^3*r
  | 22 => (-1/1:ℝ)*r^2 + (1/1:ℝ)*h^2 + (-3/1:ℝ)*h^2*r^2 + (-7/3:ℝ)*h^4
  | _ => 0
noncomputable def tab_aa_row18 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 8 => (1/1:ℝ)*r^2 + (-1/1:ℝ)*h^2*r^2
  | 13 => (1/1:ℝ)*h*r + (-1/1:ℝ)*h^3*r
  | 17 => (1/1:ℝ)*h*r + (-1/1:ℝ)*h^3*r
  | 18 => (1/2:ℝ)*h*r + (1/6:ℝ)*h^3*r
  | 22 => (-1/1:ℝ)*r^2 + (1/1:ℝ)*h^2*r^2
  | _ => 0
noncomputable def tab_aa_row19 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 2 => (1/1:ℝ)*r^2 + (1/1:ℝ)*h^2 + (3/1:ℝ)*h^2*r^2 + (-7/3:ℝ)*h^4
  | 11 => (16/3:ℝ)*h^3*r
  | 12 => (-1/1:ℝ)*h*r + (1/1:ℝ)*h^3*r
  | 19 => (1/2:ℝ)*h*r + (1/6:ℝ)*h^3*r
  | 21 => (1/1:ℝ)*r^2 + (-1/1:ℝ)*h^2*r^2
  | _ => 0
noncomputable def tab_aa_row20 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 1 => (-1/1:ℝ)*r^2 + (-1/1:ℝ)*h^2 + (-3/1:ℝ)*h^2*r^2 + (7/3:ℝ)*h^4
  | 6 => (-1/1:ℝ)*r^2 + (1/1:ℝ)*h^2*r^2
  | 10 => (-16/3:ℝ)*h^3*r
  | 15 => (-1/1:ℝ)*h*r + (1/1:ℝ)*h^3*r
  | 20 => (1/2:ℝ)*h*r + (1/6:ℝ)*h^3*r
  | _ => 0
noncomputable def tab_aa_row21 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 2 => (-1/1:ℝ)*h*r + (1/1:ℝ)*h^3*r
  | 4 => (1/1:ℝ)*h*r + (-1/1:ℝ)*h^3*r
  | 11 => (1/1:ℝ)*r^2 + (-1/1:ℝ)*h^2*r^2
  | 19 => (1/1:ℝ)*r^2 + (-1/1:ℝ)*h^2*r^2
  | 21 => (1/2:ℝ)*h*r + (1/6:ℝ)*h^3*r
  | _ => 0
noncomputable def tab_aa_row22 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 3 => (-1/1:ℝ)*h*r + (1/1:ℝ)*h^3*r
  | 8 => (2/1:ℝ)*h*r + (2/3:ℝ)*h^3*r
  | 17 => (-1/1:ℝ)*r^2 + (1/1:ℝ)*h^2 + (-3/1:ℝ)*h^2*r^2 + (-7/3:ℝ)*h^4
  | 18 => (-1/1:ℝ)*r^2 + (1/1:ℝ)*h^2*r^2
  | 22 => (1/2:ℝ)*h*r + (1/6:ℝ)*h^3*r
  | _ => 0
noncomputable def tab_aa_row23 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 0 => (1/1:ℝ)*h*r + (-1/1:ℝ)*h^3*r
  | 7 => (-2/1:ℝ)*h*r + (-2/3:ℝ)*h^3*r
  | 9 => (-1/1:ℝ)*r^2 + (1/1:ℝ)*h^2*r^2
  | 16 => (1/1:ℝ)*r^2 + (-1/1:ℝ)*h^2 + (3/1:ℝ)*h^2*r^2 + (7/3:ℝ)*h^4
  | 23 => (1/2:ℝ)*h*r + (1/6:ℝ)*h^3*r
  | _ => 0
noncomputable def tab_aa (h r : ℝ) : Mat24 := fun i j =>
  match i.val with
  | 0 => tab_aa_row0 h r j
  | 1 => tab_aa_row1 h r j
  | 2 => tab_aa_row2 h r j
  | 3 => tab_aa_row3 h r j
  | 4 => tab_aa_row4 h r j
  | 5 => tab_aa_row5 h r j
  | 6 => tab_aa_row6 h r j
  | 7 => tab_aa_row7 h r j
  | 8 => tab_aa_row8 h r j
  | 9 => tab_aa_row9 h r j
  | 10 => tab_aa_row10 h r j
  | 11 => tab_aa_row11 h r j
  | 12 => tab_aa_row12 h r j
  | 13 => tab_aa_row13 h r j
  | 14 => tab_aa_row14 h r j
  | 15 => tab_aa_row15 h r j
  | 16 => tab_aa_row16 h r j
  | 17 => tab_aa_row17 h r j
  | 18 => tab_aa_row18 h r j
  | 19 => tab_aa_row19 h r j
  | 20 => tab_aa_row20 h r j
  | 21 => tab_aa_row21 h r j
  | 22 => tab_aa_row22 h r j
  | 23 => tab_aa_row23 h r j
  | _ => 0
noncomputable def yl (h r : ℝ) : Mat24 := yy h r * ll h r
noncomputable def tab_yl_row0 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | _ => 0
noncomputable def tab_yl_row1 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 20 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_yl_row2 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 19 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_yl_row9 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | _ => 0
noncomputable def tab_yl_row10 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 5 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_yl_row11 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 4 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_yl (h r : ℝ) : Mat24 := fun i j =>
  match i.val with
  | 0 => tab_yl_row0 h r j
  | 1 => tab_yl_row1 h r j
  | 2 => tab_yl_row2 h r j
  | 9 => tab_yl_row9 h r j
  | 10 => tab_yl_row10 h r j
  | 11 => tab_yl_row11 h r j
  | _ => 0
noncomputable def xyl (h r : ℝ) : Mat24 := xx h r * yl h r
noncomputable def tab_xyl_row0 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | _ => 0
noncomputable def tab_xyl_row1 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 5 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_xyl_row2 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 4 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_xyl (h r : ℝ) : Mat24 := fun i j =>
  match i.val with
  | 0 => tab_xyl_row0 h r j
  | 1 => tab_xyl_row1 h r j
  | 2 => tab_xyl_row2 h r j
  | _ => 0
noncomputable def xtx (h r : ℝ) : Mat24 := xx h r * tx h r
noncomputable def tab_xtx_row0 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 14 => (-1/1:ℝ)
  | 16 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_xtx_row1 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 15 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_xtx_row2 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 12 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_xtx (h r : ℝ) : Mat24 := fun i j =>
  match i.val with
  | 0 => tab_xtx_row0 h r j
  | 1 => tab_xtx_row1 h r j
  | 2 => tab_xtx_row2 h r j
  | _ => 0
noncomputable def xtt (h r : ℝ) : Mat24 := xx h r * tt h r
noncomputable def tab_xtt_row0 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | _ => 0
noncomputable def tab_xtt_row1 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 20 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_xtt_row2 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 19 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_xtt (h r : ℝ) : Mat24 := fun i j =>
  match i.val with
  | 0 => tab_xtt_row0 h r j
  | 1 => tab_xtt_row1 h r j
  | 2 => tab_xtt_row2 h r j
  | _ => 0
noncomputable def jj (h r : ℝ) : Mat24 := (h^2*r^2*q h) • xyh h r - (h^3*r*q h) • yh h r + ((16/3:ℝ)*h^4*r^2) • xyl h r + ((16/3:ℝ)*h^3*r^3) • yl h r - (2*h^2*r^2*q h) • bb h r + (h*r*q h*(1-2*h^2)) • xb h r + (r^2*p h*bs h) • tx h r + (r^2*p h*cs h) • tt h r + (h*r^3*bs h) • xtx h r + (h*r^3*cs h) • xtt h r + (h^3*r*(q h)^2/2) • xx h r
noncomputable def tab_jj_row0 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 7 => (-1/1:ℝ)*r^2 + (-3/1:ℝ)*h^2*r^2 + (11/3:ℝ)*h^4*r^2 + (1/3:ℝ)*h^6*r^2
  | 9 => (1/2:ℝ)*h^3*r + (1/3:ℝ)*h^5*r + (1/18:ℝ)*h^7*r
  | 14 => (-1/1:ℝ)*h*r + (1/1:ℝ)*h*r^3 + (8/3:ℝ)*h^3*r + (2/1:ℝ)*h^3*r^3 + (-1/1:ℝ)*h^5*r + (-1/3:ℝ)*h^5*r^3 + (-2/3:ℝ)*h^7*r
  | 16 => (1/1:ℝ)*h*r + (-1/1:ℝ)*h*r^3 + (-8/3:ℝ)*h^3*r + (-2/1:ℝ)*h^3*r^3 + (1/1:ℝ)*h^5*r + (1/3:ℝ)*h^5*r^3 + (2/3:ℝ)*h^7*r
  | 23 => (-1/1:ℝ)*r^2 + (-3/1:ℝ)*h^2*r^2 + (11/3:ℝ)*h^4*r^2 + (1/3:ℝ)*h^6*r^2
  | _ => 0
noncomputable def tab_jj_row1 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 5 => (1/1:ℝ)*r^2 + (-2/1:ℝ)*h^2*r^2 + (17/1:ℝ)*h^4*r^2 + (16/9:ℝ)*h^6*r^2
  | 6 => (1/1:ℝ)*r^2 + (3/1:ℝ)*h^2*r^2 + (-11/3:ℝ)*h^4*r^2 + (-1/3:ℝ)*h^6*r^2
  | 10 => (1/2:ℝ)*h^3*r + (1/3:ℝ)*h^5*r + (1/18:ℝ)*h^7*r
  | 15 => (-1/1:ℝ)*h*r + (1/1:ℝ)*h*r^3 + (8/3:ℝ)*h^3*r + (2/1:ℝ)*h^3*r^3 + (-1/1:ℝ)*h^5*r + (-1/3:ℝ)*h^5*r^3 + (-2/3:ℝ)*h^7*r
  | 20 => (1/1:ℝ)*h*r + (-1/1:ℝ)*h*r^3 + (7/3:ℝ)*h^3*r + (22/3:ℝ)*h^3*r^3 + (-23/3:ℝ)*h^5*r + (-1/1:ℝ)*h^5*r^3 + (-25/9:ℝ)*h^7*r
  | _ => 0
noncomputable def tab_jj_row2 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 4 => (-1/1:ℝ)*r^2 + (2/1:ℝ)*h^2*r^2 + (-17/1:ℝ)*h^4*r^2 + (-16/9:ℝ)*h^6*r^2
  | 11 => (1/2:ℝ)*h^3*r + (1/3:ℝ)*h^5*r + (1/18:ℝ)*h^7*r
  | 12 => (1/1:ℝ)*h*r + (-1/1:ℝ)*h*r^3 + (-8/3:ℝ)*h^3*r + (-2/1:ℝ)*h^3*r^3 + (1/1:ℝ)*h^5*r + (1/3:ℝ)*h^5*r^3 + (2/3:ℝ)*h^7*r
  | 19 => (-1/1:ℝ)*h*r + (1/1:ℝ)*h*r^3 + (-7/3:ℝ)*h^3*r + (-22/3:ℝ)*h^3*r^3 + (23/3:ℝ)*h^5*r + (1/1:ℝ)*h^5*r^3 + (25/9:ℝ)*h^7*r
  | 21 => (1/1:ℝ)*r^2 + (3/1:ℝ)*h^2*r^2 + (-11/3:ℝ)*h^4*r^2 + (-1/3:ℝ)*h^6*r^2
  | _ => 0
noncomputable def tab_jj (h r : ℝ) : Mat24 := fun i j =>
  match i.val with
  | 0 => tab_jj_row0 h r j
  | 1 => tab_jj_row1 h r j
  | 2 => tab_jj_row2 h r j
  | _ => 0
noncomputable def bc (h r : ℝ) : Mat24 := r^2 • tx h r + (r^2+4*h^2) • tt h r
noncomputable def tab_bc_row0 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 7 => (1/1:ℝ)*r^2
  | 23 => (1/1:ℝ)*r^2
  | _ => 0
noncomputable def tab_bc_row1 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 5 => (-1/1:ℝ)*r^2 + (-4/1:ℝ)*h^2
  | 6 => (-1/1:ℝ)*r^2
  | _ => 0
noncomputable def tab_bc_row2 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 4 => (1/1:ℝ)*r^2 + (4/1:ℝ)*h^2
  | 21 => (-1/1:ℝ)*r^2
  | _ => 0
noncomputable def tab_bc_row4 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 2 => (1/1:ℝ)*r^2 + (4/1:ℝ)*h^2
  | 21 => (1/1:ℝ)*r^2
  | _ => 0
noncomputable def tab_bc_row5 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 1 => (-1/1:ℝ)*r^2 + (-4/1:ℝ)*h^2
  | 6 => (-1/1:ℝ)*r^2
  | _ => 0
noncomputable def tab_bc_row6 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 1 => (-1/1:ℝ)*r^2
  | 5 => (-1/1:ℝ)*r^2
  | _ => 0
noncomputable def tab_bc_row7 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 0 => (1/1:ℝ)*r^2
  | 23 => (-1/1:ℝ)*r^2 + (-4/1:ℝ)*h^2
  | _ => 0
noncomputable def tab_bc_row9 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 14 => (1/1:ℝ)*r^2
  | 16 => (-1/1:ℝ)*r^2
  | _ => 0
noncomputable def tab_bc_row10 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 15 => (1/1:ℝ)*r^2
  | 20 => (-1/1:ℝ)*r^2 + (-4/1:ℝ)*h^2
  | _ => 0
noncomputable def tab_bc_row11 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 12 => (-1/1:ℝ)*r^2
  | 19 => (1/1:ℝ)*r^2 + (4/1:ℝ)*h^2
  | _ => 0
noncomputable def tab_bc_row18 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 13 => (1/1:ℝ)*r^2
  | 17 => (1/1:ℝ)*r^2
  | _ => 0
noncomputable def tab_bc_row19 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 11 => (1/1:ℝ)*r^2 + (4/1:ℝ)*h^2
  | 12 => (-1/1:ℝ)*r^2
  | _ => 0
noncomputable def tab_bc_row20 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 10 => (-1/1:ℝ)*r^2 + (-4/1:ℝ)*h^2
  | 15 => (-1/1:ℝ)*r^2
  | _ => 0
noncomputable def tab_bc_row21 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 2 => (-1/1:ℝ)*r^2
  | 4 => (1/1:ℝ)*r^2
  | _ => 0
noncomputable def tab_bc_row23 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 0 => (1/1:ℝ)*r^2
  | 7 => (-1/1:ℝ)*r^2 + (-4/1:ℝ)*h^2
  | _ => 0
noncomputable def tab_bc (h r : ℝ) : Mat24 := fun i j =>
  match i.val with
  | 0 => tab_bc_row0 h r j
  | 1 => tab_bc_row1 h r j
  | 2 => tab_bc_row2 h r j
  | 4 => tab_bc_row4 h r j
  | 5 => tab_bc_row5 h r j
  | 6 => tab_bc_row6 h r j
  | 7 => tab_bc_row7 h r j
  | 9 => tab_bc_row9 h r j
  | 10 => tab_bc_row10 h r j
  | 11 => tab_bc_row11 h r j
  | 18 => tab_bc_row18 h r j
  | 19 => tab_bc_row19 h r j
  | 20 => tab_bc_row20 h r j
  | 21 => tab_bc_row21 h r j
  | 23 => tab_bc_row23 h r j
  | _ => 0
noncomputable def ltx (h r : ℝ) : Mat24 := ll h r * tx h r
noncomputable def tab_ltx_row18 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | _ => 0
noncomputable def tab_ltx_row19 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 15 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_ltx_row20 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 12 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_ltx (h r : ℝ) : Mat24 := fun i j =>
  match i.val with
  | 18 => tab_ltx_row18 h r j
  | 19 => tab_ltx_row19 h r j
  | 20 => tab_ltx_row20 h r j
  | _ => 0
noncomputable def txl (h r : ℝ) : Mat24 := tx h r * ll h r
noncomputable def tab_txl_row18 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 14 => (-1/1:ℝ)
  | 16 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_txl_row19 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | _ => 0
noncomputable def tab_txl_row20 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | _ => 0
noncomputable def tab_txl (h r : ℝ) : Mat24 := fun i j =>
  match i.val with
  | 18 => tab_txl_row18 h r j
  | 19 => tab_txl_row19 h r j
  | 20 => tab_txl_row20 h r j
  | _ => 0
noncomputable def lbc (h r : ℝ) : Mat24 := ll h r * bc h r
noncomputable def tab_lbc_row18 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | _ => 0
noncomputable def tab_lbc_row19 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 10 => (1/1:ℝ)*r^2 + (4/1:ℝ)*h^2
  | 15 => (1/1:ℝ)*r^2
  | _ => 0
noncomputable def tab_lbc_row20 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 11 => (1/1:ℝ)*r^2 + (4/1:ℝ)*h^2
  | 12 => (-1/1:ℝ)*r^2
  | _ => 0
noncomputable def tab_lbc (h r : ℝ) : Mat24 := fun i j =>
  match i.val with
  | 18 => tab_lbc_row18 h r j
  | 19 => tab_lbc_row19 h r j
  | 20 => tab_lbc_row20 h r j
  | _ => 0
noncomputable def bcl (h r : ℝ) : Mat24 := bc h r * ll h r
noncomputable def tab_bcl_row18 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 14 => (-1/1:ℝ)*r^2
  | 16 => (1/1:ℝ)*r^2
  | _ => 0
noncomputable def tab_bcl_row19 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 10 => (1/1:ℝ)*r^2 + (4/1:ℝ)*h^2
  | _ => 0
noncomputable def tab_bcl_row20 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 11 => (1/1:ℝ)*r^2 + (4/1:ℝ)*h^2
  | _ => 0
noncomputable def tab_bcl (h r : ℝ) : Mat24 := fun i j =>
  match i.val with
  | 18 => tab_bcl_row18 h r j
  | 19 => tab_bcl_row19 h r j
  | 20 => tab_bcl_row20 h r j
  | _ => 0
noncomputable def xbc (h r : ℝ) : Mat24 := xx h r * bc h r
noncomputable def tab_xbc_row0 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 14 => (-1/1:ℝ)*r^2
  | 16 => (1/1:ℝ)*r^2
  | _ => 0
noncomputable def tab_xbc_row1 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 15 => (-1/1:ℝ)*r^2
  | 20 => (1/1:ℝ)*r^2 + (4/1:ℝ)*h^2
  | _ => 0
noncomputable def tab_xbc_row2 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 12 => (1/1:ℝ)*r^2
  | 19 => (-1/1:ℝ)*r^2 + (-4/1:ℝ)*h^2
  | _ => 0
noncomputable def tab_xbc (h r : ℝ) : Mat24 := fun i j =>
  match i.val with
  | 0 => tab_xbc_row0 h r j
  | 1 => tab_xbc_row1 h r j
  | 2 => tab_xbc_row2 h r j
  | _ => 0
noncomputable def comtx (h r : ℝ) : Mat24 := ltx h r - txl h r
noncomputable def tab_comtx_row18 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 14 => (1/1:ℝ)
  | 16 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_comtx_row19 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 15 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_comtx_row20 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 12 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_comtx (h r : ℝ) : Mat24 := fun i j =>
  match i.val with
  | 18 => tab_comtx_row18 h r j
  | 19 => tab_comtx_row19 h r j
  | 20 => tab_comtx_row20 h r j
  | _ => 0
noncomputable def combc (h r : ℝ) : Mat24 := lbc h r - bcl h r
noncomputable def tab_combc_row18 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 14 => (1/1:ℝ)*r^2
  | 16 => (-1/1:ℝ)*r^2
  | _ => 0
noncomputable def tab_combc_row19 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 15 => (1/1:ℝ)*r^2
  | _ => 0
noncomputable def tab_combc_row20 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 12 => (-1/1:ℝ)*r^2
  | _ => 0
noncomputable def tab_combc (h r : ℝ) : Mat24 := fun i j =>
  match i.val with
  | 18 => tab_combc_row18 h r j
  | 19 => tab_combc_row19 h r j
  | 20 => tab_combc_row20 h r j
  | _ => 0
noncomputable def yctx (h r : ℝ) : Mat24 := yy h r * comtx h r
noncomputable def tab_yctx_row0 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 14 => (-1/1:ℝ)
  | 16 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_yctx_row1 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 15 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_yctx_row2 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 12 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_yctx (h r : ℝ) : Mat24 := fun i j =>
  match i.val with
  | 0 => tab_yctx_row0 h r j
  | 1 => tab_yctx_row1 h r j
  | 2 => tab_yctx_row2 h r j
  | _ => 0
noncomputable def ycbc (h r : ℝ) : Mat24 := yy h r * combc h r
noncomputable def tab_ycbc_row0 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 14 => (-1/1:ℝ)*r^2
  | 16 => (1/1:ℝ)*r^2
  | _ => 0
noncomputable def tab_ycbc_row1 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 15 => (-1/1:ℝ)*r^2
  | _ => 0
noncomputable def tab_ycbc_row2 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 12 => (1/1:ℝ)*r^2
  | _ => 0
noncomputable def tab_ycbc (h r : ℝ) : Mat24 := fun i j =>
  match i.val with
  | 0 => tab_ycbc_row0 h r j
  | 1 => tab_ycbc_row1 h r j
  | 2 => tab_ycbc_row2 h r j
  | _ => 0
noncomputable def bcsq (h r : ℝ) : Mat24 := bc h r * bc h r
noncomputable def tab_bcsq_row0 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 0 => (2/1:ℝ)*r^4
  | 7 => (-1/1:ℝ)*r^4 + (-4/1:ℝ)*h^2*r^2
  | 23 => (-1/1:ℝ)*r^4 + (-4/1:ℝ)*h^2*r^2
  | _ => 0
noncomputable def tab_bcsq_row1 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 1 => (2/1:ℝ)*r^4 + (8/1:ℝ)*h^2*r^2 + (16/1:ℝ)*h^4
  | 5 => (1/1:ℝ)*r^4
  | 6 => (1/1:ℝ)*r^4 + (4/1:ℝ)*h^2*r^2
  | _ => 0
noncomputable def tab_bcsq_row2 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 2 => (2/1:ℝ)*r^4 + (8/1:ℝ)*h^2*r^2 + (16/1:ℝ)*h^4
  | 4 => (-1/1:ℝ)*r^4
  | 21 => (1/1:ℝ)*r^4 + (4/1:ℝ)*h^2*r^2
  | _ => 0
noncomputable def tab_bcsq (h r : ℝ) : Mat24 := fun i j =>
  match i.val with
  | 0 => tab_bcsq_row0 h r j
  | 1 => tab_bcsq_row1 h r j
  | 2 => tab_bcsq_row2 h r j
  | _ => 0
noncomputable def nn (h r : ℝ) : Mat24 := (-8*h^2*qb h r) • tt h r + (qb h r+8*h^2/3) • bc h r - (16*r*h^3/3) • yl h r - (16*h^4/3) • xyl h r + (2*r*h*qb h r) • xtx h r + (2*r*h*qb h r) • xtt h r - (2*r*h) • xbc h r + (2*r*h*qb h r) • yctx h r - (2*r*h) • ycbc h r + bcsq h r
noncomputable def tab_nn_row0 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 0 => (2/1:ℝ)*r^4
  | 14 => (-16/3:ℝ)*h^3*r
  | 16 => (16/3:ℝ)*h^3*r
  | _ => 0
noncomputable def tab_nn_row1 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 1 => (2/1:ℝ)*r^4 + (8/1:ℝ)*h^2*r^2 + (16/1:ℝ)*h^4
  | 5 => (-32/3:ℝ)*h^4
  | 15 => (-16/3:ℝ)*h^3*r
  | 20 => (-32/3:ℝ)*h^3*r
  | _ => 0
noncomputable def tab_nn_row2 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 2 => (2/1:ℝ)*r^4 + (8/1:ℝ)*h^2*r^2 + (16/1:ℝ)*h^4
  | 4 => (32/3:ℝ)*h^4
  | 12 => (16/3:ℝ)*h^3*r
  | 19 => (32/3:ℝ)*h^3*r
  | _ => 0
noncomputable def tab_nn (h r : ℝ) : Mat24 := fun i j =>
  match i.val with
  | 0 => tab_nn_row0 h r j
  | 1 => tab_nn_row1 h r j
  | 2 => tab_nn_row2 h r j
  | _ => 0
noncomputable def hsq (h r : ℝ) : Mat24 := hh h r * hh h r
noncomputable def tab_hsq_row0 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | _ => 0
noncomputable def tab_hsq_row1 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 1 => (-1/1:ℝ) + (14/3:ℝ)*h^2 + (-49/9:ℝ)*h^4
  | _ => 0
noncomputable def tab_hsq_row2 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 2 => (-1/1:ℝ) + (14/3:ℝ)*h^2 + (-49/9:ℝ)*h^4
  | _ => 0
noncomputable def tab_hsq (h r : ℝ) : Mat24 := fun i j =>
  match i.val with
  | 0 => tab_hsq_row0 h r j
  | 1 => tab_hsq_row1 h r j
  | 2 => tab_hsq_row2 h r j
  | _ => 0
noncomputable def gram (h r : ℝ) : Mat24 := (aa h r).transpose * aa h r
noncomputable def tab_gram_row0 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 0 => (2/1:ℝ)*r^4 + (9/4:ℝ)*h^2*r^2 + (-4/1:ℝ)*h^2*r^4 + (-23/6:ℝ)*h^4*r^2 + (2/1:ℝ)*h^4*r^4 + (73/36:ℝ)*h^6*r^2
  | 7 => (-1/1:ℝ)*r^4 + (-2/1:ℝ)*h^2*r^2 + (-2/1:ℝ)*h^2*r^4 + (-4/3:ℝ)*h^4*r^2 + (3/1:ℝ)*h^4*r^4 + (10/3:ℝ)*h^6*r^2
  | 9 => (1/2:ℝ)*h^3*r + (1/3:ℝ)*h^5*r + (1/18:ℝ)*h^7*r
  | 14 => (1/1:ℝ)*h^3*r + (-8/3:ℝ)*h^3*r^3 + (-10/3:ℝ)*h^5*r + (8/3:ℝ)*h^5*r^3 + (7/3:ℝ)*h^7*r
  | 16 => (-1/1:ℝ)*h^3*r + (8/3:ℝ)*h^3*r^3 + (10/3:ℝ)*h^5*r + (-8/3:ℝ)*h^5*r^3 + (-7/3:ℝ)*h^7*r
  | 23 => (-1/1:ℝ)*r^4 + (-2/1:ℝ)*h^2*r^2 + (-2/1:ℝ)*h^2*r^4 + (-4/3:ℝ)*h^4*r^2 + (3/1:ℝ)*h^4*r^4 + (10/3:ℝ)*h^6*r^2
  | _ => 0
noncomputable def tab_gram_row1 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 1 => (2/1:ℝ)*r^4 + (13/4:ℝ)*h^2*r^2 + (4/1:ℝ)*h^2*r^4 + (1/1:ℝ)*h^4 + (-1/2:ℝ)*h^4*r^2 + (10/1:ℝ)*h^4*r^4 + (-14/3:ℝ)*h^6 + (557/36:ℝ)*h^6*r^2 + (49/9:ℝ)*h^8
  | 5 => (1/1:ℝ)*r^4 + (1/1:ℝ)*h^2*r^2 + (-2/1:ℝ)*h^2*r^4 + (10/3:ℝ)*h^4*r^2 + (1/1:ℝ)*h^4*r^4 + (25/9:ℝ)*h^6*r^2
  | 6 => (1/1:ℝ)*r^4 + (2/1:ℝ)*h^2*r^2 + (2/1:ℝ)*h^2*r^4 + (4/3:ℝ)*h^4*r^2 + (-3/1:ℝ)*h^4*r^4 + (-10/3:ℝ)*h^6*r^2
  | 10 => (1/2:ℝ)*h^3*r + (1/3:ℝ)*h^5*r + (1/18:ℝ)*h^7*r
  | 15 => (1/1:ℝ)*h^3*r + (-8/3:ℝ)*h^3*r^3 + (-10/3:ℝ)*h^5*r + (8/3:ℝ)*h^5*r^3 + (7/3:ℝ)*h^7*r
  | 20 => (-16/3:ℝ)*h^5*r + (-16/9:ℝ)*h^7*r
  | _ => 0
noncomputable def tab_gram_row2 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 2 => (2/1:ℝ)*r^4 + (13/4:ℝ)*h^2*r^2 + (4/1:ℝ)*h^2*r^4 + (1/1:ℝ)*h^4 + (-1/2:ℝ)*h^4*r^2 + (10/1:ℝ)*h^4*r^4 + (-14/3:ℝ)*h^6 + (557/36:ℝ)*h^6*r^2 + (49/9:ℝ)*h^8
  | 4 => (-1/1:ℝ)*r^4 + (-1/1:ℝ)*h^2*r^2 + (2/1:ℝ)*h^2*r^4 + (-10/3:ℝ)*h^4*r^2 + (-1/1:ℝ)*h^4*r^4 + (-25/9:ℝ)*h^6*r^2
  | 11 => (1/2:ℝ)*h^3*r + (1/3:ℝ)*h^5*r + (1/18:ℝ)*h^7*r
  | 12 => (-1/1:ℝ)*h^3*r + (8/3:ℝ)*h^3*r^3 + (10/3:ℝ)*h^5*r + (-8/3:ℝ)*h^5*r^3 + (-7/3:ℝ)*h^7*r
  | 19 => (16/3:ℝ)*h^5*r + (16/9:ℝ)*h^7*r
  | 21 => (1/1:ℝ)*r^4 + (2/1:ℝ)*h^2*r^2 + (2/1:ℝ)*h^2*r^4 + (4/3:ℝ)*h^4*r^2 + (-3/1:ℝ)*h^4*r^4 + (-10/3:ℝ)*h^6*r^2
  | _ => 0
noncomputable def tab_gram (h r : ℝ) : Mat24 := fun i j =>
  match i.val with
  | 0 => tab_gram_row0 h r j
  | 1 => tab_gram_row1 h r j
  | 2 => tab_gram_row2 h r j
  | _ => 0
noncomputable def dd (h r : ℝ) : Mat24 := gram h r - jj h r + h^2 • hsq h r - (h^2*r^2*(q h)^2/4) • (1 : Mat24) - r^2 • nn h r
noncomputable def tab_dd_row0 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 0 => (2/1:ℝ)*r^4 + (-2/1:ℝ)*r^6 + (2/1:ℝ)*h^2*r^2 + (-4/1:ℝ)*h^2*r^4 + (-4/1:ℝ)*h^4*r^2 + (2/1:ℝ)*h^4*r^4 + (2/1:ℝ)*h^6*r^2
  | 7 => (1/1:ℝ)*r^2 + (-1/1:ℝ)*r^4 + (1/1:ℝ)*h^2*r^2 + (-2/1:ℝ)*h^2*r^4 + (-5/1:ℝ)*h^4*r^2 + (3/1:ℝ)*h^4*r^4 + (3/1:ℝ)*h^6*r^2
  | 14 => (1/1:ℝ)*h*r + (-1/1:ℝ)*h*r^3 + (-5/3:ℝ)*h^3*r + (2/3:ℝ)*h^3*r^3 + (-7/3:ℝ)*h^5*r + (3/1:ℝ)*h^5*r^3 + (3/1:ℝ)*h^7*r
  | 16 => (-1/1:ℝ)*h*r + (1/1:ℝ)*h*r^3 + (5/3:ℝ)*h^3*r + (-2/3:ℝ)*h^3*r^3 + (7/3:ℝ)*h^5*r + (-3/1:ℝ)*h^5*r^3 + (-3/1:ℝ)*h^7*r
  | 23 => (1/1:ℝ)*r^2 + (-1/1:ℝ)*r^4 + (1/1:ℝ)*h^2*r^2 + (-2/1:ℝ)*h^2*r^4 + (-5/1:ℝ)*h^4*r^2 + (3/1:ℝ)*h^4*r^4 + (3/1:ℝ)*h^6*r^2
  | _ => 0
noncomputable def tab_dd_row1 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 1 => (2/1:ℝ)*r^4 + (-2/1:ℝ)*r^6 + (-1/1:ℝ)*h^2 + (3/1:ℝ)*h^2*r^2 + (-4/1:ℝ)*h^2*r^4 + (17/3:ℝ)*h^4 + (-50/3:ℝ)*h^4*r^2 + (10/1:ℝ)*h^4*r^4 + (-91/9:ℝ)*h^6 + (139/9:ℝ)*h^6*r^2 + (49/9:ℝ)*h^8
  | 5 => (-1/1:ℝ)*r^2 + (1/1:ℝ)*r^4 + (3/1:ℝ)*h^2*r^2 + (-2/1:ℝ)*h^2*r^4 + (-3/1:ℝ)*h^4*r^2 + (1/1:ℝ)*h^4*r^4 + (1/1:ℝ)*h^6*r^2
  | 6 => (-1/1:ℝ)*r^2 + (1/1:ℝ)*r^4 + (-1/1:ℝ)*h^2*r^2 + (2/1:ℝ)*h^2*r^4 + (5/1:ℝ)*h^4*r^2 + (-3/1:ℝ)*h^4*r^4 + (-3/1:ℝ)*h^6*r^2
  | 15 => (1/1:ℝ)*h*r + (-1/1:ℝ)*h*r^3 + (-5/3:ℝ)*h^3*r + (2/3:ℝ)*h^3*r^3 + (-7/3:ℝ)*h^5*r + (3/1:ℝ)*h^5*r^3 + (3/1:ℝ)*h^7*r
  | 20 => (-1/1:ℝ)*h*r + (1/1:ℝ)*h*r^3 + (-7/3:ℝ)*h^3*r + (10/3:ℝ)*h^3*r^3 + (7/3:ℝ)*h^5*r + (1/1:ℝ)*h^5*r^3 + (1/1:ℝ)*h^7*r
  | _ => 0
noncomputable def tab_dd_row2 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 2 => (2/1:ℝ)*r^4 + (-2/1:ℝ)*r^6 + (-1/1:ℝ)*h^2 + (3/1:ℝ)*h^2*r^2 + (-4/1:ℝ)*h^2*r^4 + (17/3:ℝ)*h^4 + (-50/3:ℝ)*h^4*r^2 + (10/1:ℝ)*h^4*r^4 + (-91/9:ℝ)*h^6 + (139/9:ℝ)*h^6*r^2 + (49/9:ℝ)*h^8
  | 4 => (1/1:ℝ)*r^2 + (-1/1:ℝ)*r^4 + (-3/1:ℝ)*h^2*r^2 + (2/1:ℝ)*h^2*r^4 + (3/1:ℝ)*h^4*r^2 + (-1/1:ℝ)*h^4*r^4 + (-1/1:ℝ)*h^6*r^2
  | 12 => (-1/1:ℝ)*h*r + (1/1:ℝ)*h*r^3 + (5/3:ℝ)*h^3*r + (-2/3:ℝ)*h^3*r^3 + (7/3:ℝ)*h^5*r + (-3/1:ℝ)*h^5*r^3 + (-3/1:ℝ)*h^7*r
  | 19 => (1/1:ℝ)*h*r + (-1/1:ℝ)*h*r^3 + (7/3:ℝ)*h^3*r + (-10/3:ℝ)*h^3*r^3 + (-7/3:ℝ)*h^5*r + (-1/1:ℝ)*h^5*r^3 + (-1/1:ℝ)*h^7*r
  | 21 => (-1/1:ℝ)*r^2 + (1/1:ℝ)*r^4 + (-1/1:ℝ)*h^2*r^2 + (2/1:ℝ)*h^2*r^4 + (5/1:ℝ)*h^4*r^2 + (-3/1:ℝ)*h^4*r^4 + (-3/1:ℝ)*h^6*r^2
  | _ => 0
noncomputable def tab_dd (h r : ℝ) : Mat24 := fun i j =>
  match i.val with
  | 0 => tab_dd_row0 h r j
  | 1 => tab_dd_row1 h r j
  | 2 => tab_dd_row2 h r j
  | _ => 0
end ZPN209
