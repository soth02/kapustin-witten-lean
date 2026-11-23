import ZPNImporter209
set_option autoImplicit false
open scoped Matrix BigOperators
open KWCPhys363
namespace Z1R03216
noncomputable def z1tab_yl_row3 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | _ => 0
noncomputable def z1tab_yl_row4 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 11 => (1/1:ℝ)
  | _ => 0
noncomputable def z1tab_yl_row5 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 10 => (-1/1:ℝ)
  | _ => 0
noncomputable def z1tab_yl_row18 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | _ => 0
noncomputable def z1tab_yl_row19 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 2 => (-1/1:ℝ)
  | _ => 0
noncomputable def z1tab_yl_row20 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 1 => (1/1:ℝ)
  | _ => 0
noncomputable def z1tab_yl (h r : ℝ) : Mat24 := fun i j =>
  match i.val with
  | 3 => z1tab_yl_row3 h r j
  | 4 => z1tab_yl_row4 h r j
  | 5 => z1tab_yl_row5 h r j
  | 18 => z1tab_yl_row18 h r j
  | 19 => z1tab_yl_row19 h r j
  | 20 => z1tab_yl_row20 h r j
  | _ => 0
noncomputable def z1tab_xyl_row3 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | _ => 0
noncomputable def z1tab_xyl_row4 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 2 => (-1/1:ℝ)
  | _ => 0
noncomputable def z1tab_xyl_row5 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 1 => (1/1:ℝ)
  | _ => 0
noncomputable def z1tab_xyl (h r : ℝ) : Mat24 := fun i j =>
  match i.val with
  | 3 => z1tab_xyl_row3 h r j
  | 4 => z1tab_xyl_row4 h r j
  | 5 => z1tab_xyl_row5 h r j
  | _ => 0
noncomputable def z1tab_xtx_row3 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 13 => (1/1:ℝ)
  | 17 => (1/1:ℝ)
  | _ => 0
noncomputable def z1tab_xtx_row4 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 12 => (-1/1:ℝ)
  | _ => 0
noncomputable def z1tab_xtx_row5 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 15 => (-1/1:ℝ)
  | _ => 0
noncomputable def z1tab_xtx (h r : ℝ) : Mat24 := fun i j =>
  match i.val with
  | 3 => z1tab_xtx_row3 h r j
  | 4 => z1tab_xtx_row4 h r j
  | 5 => z1tab_xtx_row5 h r j
  | _ => 0
noncomputable def z1tab_xtt_row3 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | _ => 0
noncomputable def z1tab_xtt_row4 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 11 => (1/1:ℝ)
  | _ => 0
noncomputable def z1tab_xtt_row5 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 10 => (-1/1:ℝ)
  | _ => 0
noncomputable def z1tab_xtt (h r : ℝ) : Mat24 := fun i j =>
  match i.val with
  | 3 => z1tab_xtt_row3 h r j
  | 4 => z1tab_xtt_row4 h r j
  | 5 => z1tab_xtt_row5 h r j
  | _ => 0
noncomputable def z1tab_jj_row3 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 8 => (-1/1:ℝ)*r^2 + (-3/1:ℝ)*h^2*r^2 + (11/3:ℝ)*h^4*r^2 + (1/3:ℝ)*h^6*r^2
  | 13 => (1/1:ℝ)*h*r + (-1/1:ℝ)*h*r^3 + (-8/3:ℝ)*h^3*r + (-2/1:ℝ)*h^3*r^3 + (1/1:ℝ)*h^5*r + (1/3:ℝ)*h^5*r^3 + (2/3:ℝ)*h^7*r
  | 17 => (1/1:ℝ)*h*r + (-1/1:ℝ)*h*r^3 + (-8/3:ℝ)*h^3*r + (-2/1:ℝ)*h^3*r^3 + (1/1:ℝ)*h^5*r + (1/3:ℝ)*h^5*r^3 + (2/3:ℝ)*h^7*r
  | 18 => (-1/2:ℝ)*h^3*r + (-1/3:ℝ)*h^5*r + (-1/18:ℝ)*h^7*r
  | 22 => (1/1:ℝ)*r^2 + (3/1:ℝ)*h^2*r^2 + (-11/3:ℝ)*h^4*r^2 + (-1/3:ℝ)*h^6*r^2
  | _ => 0
noncomputable def z1tab_jj_row4 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 2 => (-1/1:ℝ)*r^2 + (2/1:ℝ)*h^2*r^2 + (-17/1:ℝ)*h^4*r^2 + (-16/9:ℝ)*h^6*r^2
  | 11 => (1/1:ℝ)*h*r + (-1/1:ℝ)*h*r^3 + (7/3:ℝ)*h^3*r + (22/3:ℝ)*h^3*r^3 + (-23/3:ℝ)*h^5*r + (-1/1:ℝ)*h^5*r^3 + (-25/9:ℝ)*h^7*r
  | 12 => (-1/1:ℝ)*h*r + (1/1:ℝ)*h*r^3 + (8/3:ℝ)*h^3*r + (2/1:ℝ)*h^3*r^3 + (-1/1:ℝ)*h^5*r + (-1/3:ℝ)*h^5*r^3 + (-2/3:ℝ)*h^7*r
  | 19 => (-1/2:ℝ)*h^3*r + (-1/3:ℝ)*h^5*r + (-1/18:ℝ)*h^7*r
  | 21 => (-1/1:ℝ)*r^2 + (-3/1:ℝ)*h^2*r^2 + (11/3:ℝ)*h^4*r^2 + (1/3:ℝ)*h^6*r^2
  | _ => 0
noncomputable def z1tab_jj_row5 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 1 => (1/1:ℝ)*r^2 + (-2/1:ℝ)*h^2*r^2 + (17/1:ℝ)*h^4*r^2 + (16/9:ℝ)*h^6*r^2
  | 6 => (1/1:ℝ)*r^2 + (3/1:ℝ)*h^2*r^2 + (-11/3:ℝ)*h^4*r^2 + (-1/3:ℝ)*h^6*r^2
  | 10 => (-1/1:ℝ)*h*r + (1/1:ℝ)*h*r^3 + (-7/3:ℝ)*h^3*r + (-22/3:ℝ)*h^3*r^3 + (23/3:ℝ)*h^5*r + (1/1:ℝ)*h^5*r^3 + (25/9:ℝ)*h^7*r
  | 15 => (-1/1:ℝ)*h*r + (1/1:ℝ)*h*r^3 + (8/3:ℝ)*h^3*r + (2/1:ℝ)*h^3*r^3 + (-1/1:ℝ)*h^5*r + (-1/3:ℝ)*h^5*r^3 + (-2/3:ℝ)*h^7*r
  | 20 => (-1/2:ℝ)*h^3*r + (-1/3:ℝ)*h^5*r + (-1/18:ℝ)*h^7*r
  | _ => 0
noncomputable def z1tab_jj (h r : ℝ) : Mat24 := fun i j =>
  match i.val with
  | 3 => z1tab_jj_row3 h r j
  | 4 => z1tab_jj_row4 h r j
  | 5 => z1tab_jj_row5 h r j
  | _ => 0
noncomputable def z1tab_bc_row1 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 5 => (-1/1:ℝ)*r^2 + (-4/1:ℝ)*h^2
  | 6 => (-1/1:ℝ)*r^2
  | _ => 0
noncomputable def z1tab_bc_row2 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 4 => (1/1:ℝ)*r^2 + (4/1:ℝ)*h^2
  | 21 => (-1/1:ℝ)*r^2
  | _ => 0
noncomputable def z1tab_bc_row3 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 8 => (1/1:ℝ)*r^2
  | 22 => (-1/1:ℝ)*r^2
  | _ => 0
noncomputable def z1tab_bc_row4 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 2 => (1/1:ℝ)*r^2 + (4/1:ℝ)*h^2
  | 21 => (1/1:ℝ)*r^2
  | _ => 0
noncomputable def z1tab_bc_row5 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 1 => (-1/1:ℝ)*r^2 + (-4/1:ℝ)*h^2
  | 6 => (-1/1:ℝ)*r^2
  | _ => 0
noncomputable def z1tab_bc_row6 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 1 => (-1/1:ℝ)*r^2
  | 5 => (-1/1:ℝ)*r^2
  | _ => 0
noncomputable def z1tab_bc_row8 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 3 => (1/1:ℝ)*r^2
  | 22 => (1/1:ℝ)*r^2 + (4/1:ℝ)*h^2
  | _ => 0
noncomputable def z1tab_bc_row9 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 14 => (1/1:ℝ)*r^2
  | 16 => (-1/1:ℝ)*r^2
  | _ => 0
noncomputable def z1tab_bc_row10 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 15 => (1/1:ℝ)*r^2
  | 20 => (-1/1:ℝ)*r^2 + (-4/1:ℝ)*h^2
  | _ => 0
noncomputable def z1tab_bc_row11 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 12 => (-1/1:ℝ)*r^2
  | 19 => (1/1:ℝ)*r^2 + (4/1:ℝ)*h^2
  | _ => 0
noncomputable def z1tab_bc_row18 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 13 => (1/1:ℝ)*r^2
  | 17 => (1/1:ℝ)*r^2
  | _ => 0
noncomputable def z1tab_bc_row19 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 11 => (1/1:ℝ)*r^2 + (4/1:ℝ)*h^2
  | 12 => (-1/1:ℝ)*r^2
  | _ => 0
noncomputable def z1tab_bc_row20 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 10 => (-1/1:ℝ)*r^2 + (-4/1:ℝ)*h^2
  | 15 => (-1/1:ℝ)*r^2
  | _ => 0
noncomputable def z1tab_bc_row21 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 2 => (-1/1:ℝ)*r^2
  | 4 => (1/1:ℝ)*r^2
  | _ => 0
noncomputable def z1tab_bc_row22 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 3 => (-1/1:ℝ)*r^2
  | 8 => (1/1:ℝ)*r^2 + (4/1:ℝ)*h^2
  | _ => 0
noncomputable def z1tab_bc (h r : ℝ) : Mat24 := fun i j =>
  match i.val with
  | 1 => z1tab_bc_row1 h r j
  | 2 => z1tab_bc_row2 h r j
  | 3 => z1tab_bc_row3 h r j
  | 4 => z1tab_bc_row4 h r j
  | 5 => z1tab_bc_row5 h r j
  | 6 => z1tab_bc_row6 h r j
  | 8 => z1tab_bc_row8 h r j
  | 9 => z1tab_bc_row9 h r j
  | 10 => z1tab_bc_row10 h r j
  | 11 => z1tab_bc_row11 h r j
  | 18 => z1tab_bc_row18 h r j
  | 19 => z1tab_bc_row19 h r j
  | 20 => z1tab_bc_row20 h r j
  | 21 => z1tab_bc_row21 h r j
  | 22 => z1tab_bc_row22 h r j
  | _ => 0
noncomputable def z1tab_ltx_row9 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | _ => 0
noncomputable def z1tab_ltx_row10 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 12 => (1/1:ℝ)
  | _ => 0
noncomputable def z1tab_ltx_row11 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 15 => (1/1:ℝ)
  | _ => 0
noncomputable def z1tab_ltx (h r : ℝ) : Mat24 := fun i j =>
  match i.val with
  | 9 => z1tab_ltx_row9 h r j
  | 10 => z1tab_ltx_row10 h r j
  | 11 => z1tab_ltx_row11 h r j
  | _ => 0
noncomputable def z1tab_txl_row9 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 13 => (1/1:ℝ)
  | 17 => (1/1:ℝ)
  | _ => 0
noncomputable def z1tab_txl_row10 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | _ => 0
noncomputable def z1tab_txl_row11 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | _ => 0
noncomputable def z1tab_txl (h r : ℝ) : Mat24 := fun i j =>
  match i.val with
  | 9 => z1tab_txl_row9 h r j
  | 10 => z1tab_txl_row10 h r j
  | 11 => z1tab_txl_row11 h r j
  | _ => 0
noncomputable def z1tab_lbc_row9 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | _ => 0
noncomputable def z1tab_lbc_row10 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 12 => (1/1:ℝ)*r^2
  | 19 => (-1/1:ℝ)*r^2 + (-4/1:ℝ)*h^2
  | _ => 0
noncomputable def z1tab_lbc_row11 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 15 => (1/1:ℝ)*r^2
  | 20 => (-1/1:ℝ)*r^2 + (-4/1:ℝ)*h^2
  | _ => 0
noncomputable def z1tab_lbc (h r : ℝ) : Mat24 := fun i j =>
  match i.val with
  | 9 => z1tab_lbc_row9 h r j
  | 10 => z1tab_lbc_row10 h r j
  | 11 => z1tab_lbc_row11 h r j
  | _ => 0
noncomputable def z1tab_bcl_row9 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 13 => (1/1:ℝ)*r^2
  | 17 => (1/1:ℝ)*r^2
  | _ => 0
noncomputable def z1tab_bcl_row10 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 19 => (-1/1:ℝ)*r^2 + (-4/1:ℝ)*h^2
  | _ => 0
noncomputable def z1tab_bcl_row11 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 20 => (-1/1:ℝ)*r^2 + (-4/1:ℝ)*h^2
  | _ => 0
noncomputable def z1tab_bcl (h r : ℝ) : Mat24 := fun i j =>
  match i.val with
  | 9 => z1tab_bcl_row9 h r j
  | 10 => z1tab_bcl_row10 h r j
  | 11 => z1tab_bcl_row11 h r j
  | _ => 0
noncomputable def z1tab_xbc_row3 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 13 => (1/1:ℝ)*r^2
  | 17 => (1/1:ℝ)*r^2
  | _ => 0
noncomputable def z1tab_xbc_row4 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 11 => (1/1:ℝ)*r^2 + (4/1:ℝ)*h^2
  | 12 => (-1/1:ℝ)*r^2
  | _ => 0
noncomputable def z1tab_xbc_row5 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 10 => (-1/1:ℝ)*r^2 + (-4/1:ℝ)*h^2
  | 15 => (-1/1:ℝ)*r^2
  | _ => 0
noncomputable def z1tab_xbc (h r : ℝ) : Mat24 := fun i j =>
  match i.val with
  | 3 => z1tab_xbc_row3 h r j
  | 4 => z1tab_xbc_row4 h r j
  | 5 => z1tab_xbc_row5 h r j
  | _ => 0
noncomputable def z1tab_comtx_row9 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 13 => (-1/1:ℝ)
  | 17 => (-1/1:ℝ)
  | _ => 0
noncomputable def z1tab_comtx_row10 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 12 => (1/1:ℝ)
  | _ => 0
noncomputable def z1tab_comtx_row11 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 15 => (1/1:ℝ)
  | _ => 0
noncomputable def z1tab_comtx (h r : ℝ) : Mat24 := fun i j =>
  match i.val with
  | 9 => z1tab_comtx_row9 h r j
  | 10 => z1tab_comtx_row10 h r j
  | 11 => z1tab_comtx_row11 h r j
  | _ => 0
noncomputable def z1tab_combc_row9 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 13 => (-1/1:ℝ)*r^2
  | 17 => (-1/1:ℝ)*r^2
  | _ => 0
noncomputable def z1tab_combc_row10 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 12 => (1/1:ℝ)*r^2
  | _ => 0
noncomputable def z1tab_combc_row11 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 15 => (1/1:ℝ)*r^2
  | _ => 0
noncomputable def z1tab_combc (h r : ℝ) : Mat24 := fun i j =>
  match i.val with
  | 9 => z1tab_combc_row9 h r j
  | 10 => z1tab_combc_row10 h r j
  | 11 => z1tab_combc_row11 h r j
  | _ => 0
noncomputable def z1tab_yctx_row3 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 13 => (1/1:ℝ)
  | 17 => (1/1:ℝ)
  | _ => 0
noncomputable def z1tab_yctx_row4 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 12 => (-1/1:ℝ)
  | _ => 0
noncomputable def z1tab_yctx_row5 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 15 => (-1/1:ℝ)
  | _ => 0
noncomputable def z1tab_yctx (h r : ℝ) : Mat24 := fun i j =>
  match i.val with
  | 3 => z1tab_yctx_row3 h r j
  | 4 => z1tab_yctx_row4 h r j
  | 5 => z1tab_yctx_row5 h r j
  | _ => 0
noncomputable def z1tab_ycbc_row3 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 13 => (1/1:ℝ)*r^2
  | 17 => (1/1:ℝ)*r^2
  | _ => 0
noncomputable def z1tab_ycbc_row4 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 12 => (-1/1:ℝ)*r^2
  | _ => 0
noncomputable def z1tab_ycbc_row5 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 15 => (-1/1:ℝ)*r^2
  | _ => 0
noncomputable def z1tab_ycbc (h r : ℝ) : Mat24 := fun i j =>
  match i.val with
  | 3 => z1tab_ycbc_row3 h r j
  | 4 => z1tab_ycbc_row4 h r j
  | 5 => z1tab_ycbc_row5 h r j
  | _ => 0
noncomputable def z1tab_bcsq_row3 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 3 => (2/1:ℝ)*r^4
  | 8 => (-1/1:ℝ)*r^4 + (-4/1:ℝ)*h^2*r^2
  | 22 => (1/1:ℝ)*r^4 + (4/1:ℝ)*h^2*r^2
  | _ => 0
noncomputable def z1tab_bcsq_row4 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 2 => (-1/1:ℝ)*r^4
  | 4 => (2/1:ℝ)*r^4 + (8/1:ℝ)*h^2*r^2 + (16/1:ℝ)*h^4
  | 21 => (-1/1:ℝ)*r^4 + (-4/1:ℝ)*h^2*r^2
  | _ => 0
noncomputable def z1tab_bcsq_row5 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 1 => (1/1:ℝ)*r^4
  | 5 => (2/1:ℝ)*r^4 + (8/1:ℝ)*h^2*r^2 + (16/1:ℝ)*h^4
  | 6 => (1/1:ℝ)*r^4 + (4/1:ℝ)*h^2*r^2
  | _ => 0
noncomputable def z1tab_bcsq (h r : ℝ) : Mat24 := fun i j =>
  match i.val with
  | 3 => z1tab_bcsq_row3 h r j
  | 4 => z1tab_bcsq_row4 h r j
  | 5 => z1tab_bcsq_row5 h r j
  | _ => 0
noncomputable def z1tab_nn_row3 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 3 => (2/1:ℝ)*r^4
  | 13 => (16/3:ℝ)*h^3*r
  | 17 => (16/3:ℝ)*h^3*r
  | _ => 0
noncomputable def z1tab_nn_row4 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 2 => (32/3:ℝ)*h^4
  | 4 => (2/1:ℝ)*r^4 + (8/1:ℝ)*h^2*r^2 + (16/1:ℝ)*h^4
  | 11 => (-32/3:ℝ)*h^3*r
  | 12 => (-16/3:ℝ)*h^3*r
  | _ => 0
noncomputable def z1tab_nn_row5 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 1 => (-32/3:ℝ)*h^4
  | 5 => (2/1:ℝ)*r^4 + (8/1:ℝ)*h^2*r^2 + (16/1:ℝ)*h^4
  | 10 => (32/3:ℝ)*h^3*r
  | 15 => (-16/3:ℝ)*h^3*r
  | _ => 0
noncomputable def z1tab_nn (h r : ℝ) : Mat24 := fun i j =>
  match i.val with
  | 3 => z1tab_nn_row3 h r j
  | 4 => z1tab_nn_row4 h r j
  | 5 => z1tab_nn_row5 h r j
  | _ => 0
noncomputable def z1tab_hsq_row3 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | _ => 0
noncomputable def z1tab_hsq_row4 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 4 => (-1/1:ℝ) + (14/3:ℝ)*h^2 + (-49/9:ℝ)*h^4
  | _ => 0
noncomputable def z1tab_hsq_row5 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 5 => (-1/1:ℝ) + (14/3:ℝ)*h^2 + (-49/9:ℝ)*h^4
  | _ => 0
noncomputable def z1tab_hsq (h r : ℝ) : Mat24 := fun i j =>
  match i.val with
  | 3 => z1tab_hsq_row3 h r j
  | 4 => z1tab_hsq_row4 h r j
  | 5 => z1tab_hsq_row5 h r j
  | _ => 0
noncomputable def z1tab_gram_row3 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 3 => (2/1:ℝ)*r^4 + (9/4:ℝ)*h^2*r^2 + (-4/1:ℝ)*h^2*r^4 + (-23/6:ℝ)*h^4*r^2 + (2/1:ℝ)*h^4*r^4 + (73/36:ℝ)*h^6*r^2
  | 8 => (-1/1:ℝ)*r^4 + (-2/1:ℝ)*h^2*r^2 + (-2/1:ℝ)*h^2*r^4 + (-4/3:ℝ)*h^4*r^2 + (3/1:ℝ)*h^4*r^4 + (10/3:ℝ)*h^6*r^2
  | 13 => (-1/1:ℝ)*h^3*r + (8/3:ℝ)*h^3*r^3 + (10/3:ℝ)*h^5*r + (-8/3:ℝ)*h^5*r^3 + (-7/3:ℝ)*h^7*r
  | 17 => (-1/1:ℝ)*h^3*r + (8/3:ℝ)*h^3*r^3 + (10/3:ℝ)*h^5*r + (-8/3:ℝ)*h^5*r^3 + (-7/3:ℝ)*h^7*r
  | 18 => (-1/2:ℝ)*h^3*r + (-1/3:ℝ)*h^5*r + (-1/18:ℝ)*h^7*r
  | 22 => (1/1:ℝ)*r^4 + (2/1:ℝ)*h^2*r^2 + (2/1:ℝ)*h^2*r^4 + (4/3:ℝ)*h^4*r^2 + (-3/1:ℝ)*h^4*r^4 + (-10/3:ℝ)*h^6*r^2
  | _ => 0
noncomputable def z1tab_gram_row4 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 2 => (-1/1:ℝ)*r^4 + (-1/1:ℝ)*h^2*r^2 + (2/1:ℝ)*h^2*r^4 + (-10/3:ℝ)*h^4*r^2 + (-1/1:ℝ)*h^4*r^4 + (-25/9:ℝ)*h^6*r^2
  | 4 => (2/1:ℝ)*r^4 + (13/4:ℝ)*h^2*r^2 + (4/1:ℝ)*h^2*r^4 + (1/1:ℝ)*h^4 + (-1/2:ℝ)*h^4*r^2 + (10/1:ℝ)*h^4*r^4 + (-14/3:ℝ)*h^6 + (557/36:ℝ)*h^6*r^2 + (49/9:ℝ)*h^8
  | 11 => (-16/3:ℝ)*h^5*r + (-16/9:ℝ)*h^7*r
  | 12 => (1/1:ℝ)*h^3*r + (-8/3:ℝ)*h^3*r^3 + (-10/3:ℝ)*h^5*r + (8/3:ℝ)*h^5*r^3 + (7/3:ℝ)*h^7*r
  | 19 => (-1/2:ℝ)*h^3*r + (-1/3:ℝ)*h^5*r + (-1/18:ℝ)*h^7*r
  | 21 => (-1/1:ℝ)*r^4 + (-2/1:ℝ)*h^2*r^2 + (-2/1:ℝ)*h^2*r^4 + (-4/3:ℝ)*h^4*r^2 + (3/1:ℝ)*h^4*r^4 + (10/3:ℝ)*h^6*r^2
  | _ => 0
noncomputable def z1tab_gram_row5 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 1 => (1/1:ℝ)*r^4 + (1/1:ℝ)*h^2*r^2 + (-2/1:ℝ)*h^2*r^4 + (10/3:ℝ)*h^4*r^2 + (1/1:ℝ)*h^4*r^4 + (25/9:ℝ)*h^6*r^2
  | 5 => (2/1:ℝ)*r^4 + (13/4:ℝ)*h^2*r^2 + (4/1:ℝ)*h^2*r^4 + (1/1:ℝ)*h^4 + (-1/2:ℝ)*h^4*r^2 + (10/1:ℝ)*h^4*r^4 + (-14/3:ℝ)*h^6 + (557/36:ℝ)*h^6*r^2 + (49/9:ℝ)*h^8
  | 6 => (1/1:ℝ)*r^4 + (2/1:ℝ)*h^2*r^2 + (2/1:ℝ)*h^2*r^4 + (4/3:ℝ)*h^4*r^2 + (-3/1:ℝ)*h^4*r^4 + (-10/3:ℝ)*h^6*r^2
  | 10 => (16/3:ℝ)*h^5*r + (16/9:ℝ)*h^7*r
  | 15 => (1/1:ℝ)*h^3*r + (-8/3:ℝ)*h^3*r^3 + (-10/3:ℝ)*h^5*r + (8/3:ℝ)*h^5*r^3 + (7/3:ℝ)*h^7*r
  | 20 => (-1/2:ℝ)*h^3*r + (-1/3:ℝ)*h^5*r + (-1/18:ℝ)*h^7*r
  | _ => 0
noncomputable def z1tab_gram (h r : ℝ) : Mat24 := fun i j =>
  match i.val with
  | 3 => z1tab_gram_row3 h r j
  | 4 => z1tab_gram_row4 h r j
  | 5 => z1tab_gram_row5 h r j
  | _ => 0
noncomputable def z1tab_dd_row3 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 3 => (2/1:ℝ)*r^4 + (-2/1:ℝ)*r^6 + (2/1:ℝ)*h^2*r^2 + (-4/1:ℝ)*h^2*r^4 + (-4/1:ℝ)*h^4*r^2 + (2/1:ℝ)*h^4*r^4 + (2/1:ℝ)*h^6*r^2
  | 8 => (1/1:ℝ)*r^2 + (-1/1:ℝ)*r^4 + (1/1:ℝ)*h^2*r^2 + (-2/1:ℝ)*h^2*r^4 + (-5/1:ℝ)*h^4*r^2 + (3/1:ℝ)*h^4*r^4 + (3/1:ℝ)*h^6*r^2
  | 13 => (-1/1:ℝ)*h*r + (1/1:ℝ)*h*r^3 + (5/3:ℝ)*h^3*r + (-2/3:ℝ)*h^3*r^3 + (7/3:ℝ)*h^5*r + (-3/1:ℝ)*h^5*r^3 + (-3/1:ℝ)*h^7*r
  | 17 => (-1/1:ℝ)*h*r + (1/1:ℝ)*h*r^3 + (5/3:ℝ)*h^3*r + (-2/3:ℝ)*h^3*r^3 + (7/3:ℝ)*h^5*r + (-3/1:ℝ)*h^5*r^3 + (-3/1:ℝ)*h^7*r
  | 22 => (-1/1:ℝ)*r^2 + (1/1:ℝ)*r^4 + (-1/1:ℝ)*h^2*r^2 + (2/1:ℝ)*h^2*r^4 + (5/1:ℝ)*h^4*r^2 + (-3/1:ℝ)*h^4*r^4 + (-3/1:ℝ)*h^6*r^2
  | _ => 0
noncomputable def z1tab_dd_row4 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 2 => (1/1:ℝ)*r^2 + (-1/1:ℝ)*r^4 + (-3/1:ℝ)*h^2*r^2 + (2/1:ℝ)*h^2*r^4 + (3/1:ℝ)*h^4*r^2 + (-1/1:ℝ)*h^4*r^4 + (-1/1:ℝ)*h^6*r^2
  | 4 => (2/1:ℝ)*r^4 + (-2/1:ℝ)*r^6 + (-1/1:ℝ)*h^2 + (3/1:ℝ)*h^2*r^2 + (-4/1:ℝ)*h^2*r^4 + (17/3:ℝ)*h^4 + (-50/3:ℝ)*h^4*r^2 + (10/1:ℝ)*h^4*r^4 + (-91/9:ℝ)*h^6 + (139/9:ℝ)*h^6*r^2 + (49/9:ℝ)*h^8
  | 11 => (-1/1:ℝ)*h*r + (1/1:ℝ)*h*r^3 + (-7/3:ℝ)*h^3*r + (10/3:ℝ)*h^3*r^3 + (7/3:ℝ)*h^5*r + (1/1:ℝ)*h^5*r^3 + (1/1:ℝ)*h^7*r
  | 12 => (1/1:ℝ)*h*r + (-1/1:ℝ)*h*r^3 + (-5/3:ℝ)*h^3*r + (2/3:ℝ)*h^3*r^3 + (-7/3:ℝ)*h^5*r + (3/1:ℝ)*h^5*r^3 + (3/1:ℝ)*h^7*r
  | 21 => (1/1:ℝ)*r^2 + (-1/1:ℝ)*r^4 + (1/1:ℝ)*h^2*r^2 + (-2/1:ℝ)*h^2*r^4 + (-5/1:ℝ)*h^4*r^2 + (3/1:ℝ)*h^4*r^4 + (3/1:ℝ)*h^6*r^2
  | _ => 0
noncomputable def z1tab_dd_row5 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 1 => (-1/1:ℝ)*r^2 + (1/1:ℝ)*r^4 + (3/1:ℝ)*h^2*r^2 + (-2/1:ℝ)*h^2*r^4 + (-3/1:ℝ)*h^4*r^2 + (1/1:ℝ)*h^4*r^4 + (1/1:ℝ)*h^6*r^2
  | 5 => (2/1:ℝ)*r^4 + (-2/1:ℝ)*r^6 + (-1/1:ℝ)*h^2 + (3/1:ℝ)*h^2*r^2 + (-4/1:ℝ)*h^2*r^4 + (17/3:ℝ)*h^4 + (-50/3:ℝ)*h^4*r^2 + (10/1:ℝ)*h^4*r^4 + (-91/9:ℝ)*h^6 + (139/9:ℝ)*h^6*r^2 + (49/9:ℝ)*h^8
  | 6 => (-1/1:ℝ)*r^2 + (1/1:ℝ)*r^4 + (-1/1:ℝ)*h^2*r^2 + (2/1:ℝ)*h^2*r^4 + (5/1:ℝ)*h^4*r^2 + (-3/1:ℝ)*h^4*r^4 + (-3/1:ℝ)*h^6*r^2
  | 10 => (1/1:ℝ)*h*r + (-1/1:ℝ)*h*r^3 + (7/3:ℝ)*h^3*r + (-10/3:ℝ)*h^3*r^3 + (-7/3:ℝ)*h^5*r + (-1/1:ℝ)*h^5*r^3 + (-1/1:ℝ)*h^7*r
  | 15 => (1/1:ℝ)*h*r + (-1/1:ℝ)*h*r^3 + (-5/3:ℝ)*h^3*r + (2/3:ℝ)*h^3*r^3 + (-7/3:ℝ)*h^5*r + (3/1:ℝ)*h^5*r^3 + (3/1:ℝ)*h^7*r
  | _ => 0
noncomputable def z1tab_dd (h r : ℝ) : Mat24 := fun i j =>
  match i.val with
  | 3 => z1tab_dd_row3 h r j
  | 4 => z1tab_dd_row4 h r j
  | 5 => z1tab_dd_row5 h r j
  | _ => 0
end Z1R03216
