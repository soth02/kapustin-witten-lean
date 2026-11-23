import ZPNImporter209
set_option autoImplicit false
open scoped Matrix BigOperators
open KWCPhys363
open ZPN209
namespace ZPN7214
noncomputable def tab_yl_row12 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | _ => 0
noncomputable def tab_yl_row13 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 8 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_yl_row14 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 7 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_yl_row21 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | _ => 0
noncomputable def tab_yl_row22 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 17 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_yl_row23 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 16 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_xyl_row21 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | _ => 0
noncomputable def tab_xyl_row22 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 8 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_xyl_row23 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 7 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_xtx_row21 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 11 => (-1/1:ℝ)
  | 19 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_xtx_row22 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 18 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_xtx_row23 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 9 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_xtt_row21 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | _ => 0
noncomputable def tab_xtt_row22 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 17 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_xtt_row23 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 16 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_jj_row21 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 2 => (1/1:ℝ)*r^2 + (3/1:ℝ)*h^2*r^2 + (-11/3:ℝ)*h^4*r^2 + (-1/3:ℝ)*h^6*r^2
  | 4 => (-1/1:ℝ)*r^2 + (-3/1:ℝ)*h^2*r^2 + (11/3:ℝ)*h^4*r^2 + (1/3:ℝ)*h^6*r^2
  | 11 => (-1/1:ℝ)*h*r + (1/1:ℝ)*h*r^3 + (8/3:ℝ)*h^3*r + (2/1:ℝ)*h^3*r^3 + (-1/1:ℝ)*h^5*r + (-1/3:ℝ)*h^5*r^3 + (-2/3:ℝ)*h^7*r
  | 12 => (1/2:ℝ)*h^3*r + (1/3:ℝ)*h^5*r + (1/18:ℝ)*h^7*r
  | 19 => (-1/1:ℝ)*h*r + (1/1:ℝ)*h*r^3 + (8/3:ℝ)*h^3*r + (2/1:ℝ)*h^3*r^3 + (-1/1:ℝ)*h^5*r + (-1/3:ℝ)*h^5*r^3 + (-2/3:ℝ)*h^7*r
  | 21 => (-1/1:ℝ)*h^2*r^2 + (-2/3:ℝ)*h^4*r^2 + (-1/9:ℝ)*h^6*r^2
  | _ => 0
noncomputable def tab_jj_row22 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 3 => (1/1:ℝ)*r^2 + (3/1:ℝ)*h^2*r^2 + (-11/3:ℝ)*h^4*r^2 + (-1/3:ℝ)*h^6*r^2
  | 8 => (-1/1:ℝ)*r^2 + (-7/3:ℝ)*h^4*r^2 + (-2/9:ℝ)*h^6*r^2
  | 13 => (1/2:ℝ)*h^3*r + (1/3:ℝ)*h^5*r + (1/18:ℝ)*h^7*r
  | 17 => (1/1:ℝ)*h*r + (-1/1:ℝ)*h*r^3 + (1/3:ℝ)*h^3*r + (-10/3:ℝ)*h^3*r^3 + (-11/3:ℝ)*h^5*r + (-1/1:ℝ)*h^5*r^3 + (-11/9:ℝ)*h^7*r
  | 18 => (1/1:ℝ)*h*r + (-1/1:ℝ)*h*r^3 + (-8/3:ℝ)*h^3*r + (-2/1:ℝ)*h^3*r^3 + (1/1:ℝ)*h^5*r + (1/3:ℝ)*h^5*r^3 + (2/3:ℝ)*h^7*r
  | 22 => (-1/1:ℝ)*h^2*r^2 + (-2/3:ℝ)*h^4*r^2 + (-1/9:ℝ)*h^6*r^2
  | _ => 0
noncomputable def tab_jj_row23 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 0 => (-1/1:ℝ)*r^2 + (-3/1:ℝ)*h^2*r^2 + (11/3:ℝ)*h^4*r^2 + (1/3:ℝ)*h^6*r^2
  | 7 => (1/1:ℝ)*r^2 + (7/3:ℝ)*h^4*r^2 + (2/9:ℝ)*h^6*r^2
  | 9 => (1/1:ℝ)*h*r + (-1/1:ℝ)*h*r^3 + (-8/3:ℝ)*h^3*r + (-2/1:ℝ)*h^3*r^3 + (1/1:ℝ)*h^5*r + (1/3:ℝ)*h^5*r^3 + (2/3:ℝ)*h^7*r
  | 14 => (1/2:ℝ)*h^3*r + (1/3:ℝ)*h^5*r + (1/18:ℝ)*h^7*r
  | 16 => (-1/1:ℝ)*h*r + (1/1:ℝ)*h*r^3 + (-1/3:ℝ)*h^3*r + (10/3:ℝ)*h^3*r^3 + (11/3:ℝ)*h^5*r + (1/1:ℝ)*h^5*r^3 + (11/9:ℝ)*h^7*r
  | 23 => (-1/1:ℝ)*h^2*r^2 + (-2/3:ℝ)*h^4*r^2 + (-1/9:ℝ)*h^6*r^2
  | _ => 0
noncomputable def tab_bc_row3 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 8 => (1/1:ℝ)*r^2
  | 22 => (-1/1:ℝ)*r^2
  | _ => 0
noncomputable def tab_bc_row8 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 3 => (1/1:ℝ)*r^2
  | 22 => (1/1:ℝ)*r^2 + (4/1:ℝ)*h^2
  | _ => 0
noncomputable def tab_bc_row12 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 11 => (-1/1:ℝ)*r^2
  | 19 => (-1/1:ℝ)*r^2
  | _ => 0
noncomputable def tab_bc_row13 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 17 => (1/1:ℝ)*r^2 + (4/1:ℝ)*h^2
  | 18 => (1/1:ℝ)*r^2
  | _ => 0
noncomputable def tab_bc_row14 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 9 => (1/1:ℝ)*r^2
  | 16 => (-1/1:ℝ)*r^2 + (-4/1:ℝ)*h^2
  | _ => 0
noncomputable def tab_bc_row15 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 10 => (1/1:ℝ)*r^2
  | 20 => (-1/1:ℝ)*r^2
  | _ => 0
noncomputable def tab_bc_row16 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 9 => (-1/1:ℝ)*r^2
  | 14 => (-1/1:ℝ)*r^2 + (-4/1:ℝ)*h^2
  | _ => 0
noncomputable def tab_bc_row17 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 13 => (1/1:ℝ)*r^2 + (4/1:ℝ)*h^2
  | 18 => (1/1:ℝ)*r^2
  | _ => 0
noncomputable def tab_bc_row22 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 3 => (-1/1:ℝ)*r^2
  | 8 => (1/1:ℝ)*r^2 + (4/1:ℝ)*h^2
  | _ => 0
noncomputable def tab_ltx_row15 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | _ => 0
noncomputable def tab_ltx_row16 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 18 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_ltx_row17 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 9 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_txl_row15 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 11 => (-1/1:ℝ)
  | 19 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_txl_row16 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | _ => 0
noncomputable def tab_txl_row17 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | _ => 0
noncomputable def tab_lbc_row15 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | _ => 0
noncomputable def tab_lbc_row16 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 13 => (-1/1:ℝ)*r^2 + (-4/1:ℝ)*h^2
  | 18 => (-1/1:ℝ)*r^2
  | _ => 0
noncomputable def tab_lbc_row17 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 9 => (-1/1:ℝ)*r^2
  | 14 => (-1/1:ℝ)*r^2 + (-4/1:ℝ)*h^2
  | _ => 0
noncomputable def tab_bcl_row15 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 11 => (-1/1:ℝ)*r^2
  | 19 => (-1/1:ℝ)*r^2
  | _ => 0
noncomputable def tab_bcl_row16 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 13 => (-1/1:ℝ)*r^2 + (-4/1:ℝ)*h^2
  | _ => 0
noncomputable def tab_bcl_row17 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 14 => (-1/1:ℝ)*r^2 + (-4/1:ℝ)*h^2
  | _ => 0
noncomputable def tab_xbc_row21 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 11 => (-1/1:ℝ)*r^2
  | 19 => (-1/1:ℝ)*r^2
  | _ => 0
noncomputable def tab_xbc_row22 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 17 => (1/1:ℝ)*r^2 + (4/1:ℝ)*h^2
  | 18 => (1/1:ℝ)*r^2
  | _ => 0
noncomputable def tab_xbc_row23 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 9 => (1/1:ℝ)*r^2
  | 16 => (-1/1:ℝ)*r^2 + (-4/1:ℝ)*h^2
  | _ => 0
noncomputable def tab_comtx_row15 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 11 => (1/1:ℝ)
  | 19 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_comtx_row16 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 18 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_comtx_row17 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 9 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_combc_row15 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 11 => (1/1:ℝ)*r^2
  | 19 => (1/1:ℝ)*r^2
  | _ => 0
noncomputable def tab_combc_row16 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 18 => (-1/1:ℝ)*r^2
  | _ => 0
noncomputable def tab_combc_row17 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 9 => (-1/1:ℝ)*r^2
  | _ => 0
noncomputable def tab_yctx_row21 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 11 => (1/1:ℝ)
  | 19 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_yctx_row22 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 18 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_yctx_row23 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 9 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_ycbc_row21 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 11 => (1/1:ℝ)*r^2
  | 19 => (1/1:ℝ)*r^2
  | _ => 0
noncomputable def tab_ycbc_row22 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 18 => (-1/1:ℝ)*r^2
  | _ => 0
noncomputable def tab_ycbc_row23 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 9 => (-1/1:ℝ)*r^2
  | _ => 0
noncomputable def tab_bcsq_row21 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 2 => (1/1:ℝ)*r^4 + (4/1:ℝ)*h^2*r^2
  | 4 => (-1/1:ℝ)*r^4 + (-4/1:ℝ)*h^2*r^2
  | 21 => (2/1:ℝ)*r^4
  | _ => 0
noncomputable def tab_bcsq_row22 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 3 => (1/1:ℝ)*r^4 + (4/1:ℝ)*h^2*r^2
  | 8 => (-1/1:ℝ)*r^4
  | 22 => (2/1:ℝ)*r^4 + (8/1:ℝ)*h^2*r^2 + (16/1:ℝ)*h^4
  | _ => 0
noncomputable def tab_bcsq_row23 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 0 => (-1/1:ℝ)*r^4 + (-4/1:ℝ)*h^2*r^2
  | 7 => (1/1:ℝ)*r^4
  | 23 => (2/1:ℝ)*r^4 + (8/1:ℝ)*h^2*r^2 + (16/1:ℝ)*h^4
  | _ => 0
noncomputable def tab_nn_row21 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 21 => (2/1:ℝ)*r^4
  | _ => 0
noncomputable def tab_nn_row22 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 22 => (2/1:ℝ)*r^4 + (8/1:ℝ)*h^2*r^2 + (16/1:ℝ)*h^4
  | _ => 0
noncomputable def tab_nn_row23 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 23 => (2/1:ℝ)*r^4 + (8/1:ℝ)*h^2*r^2 + (16/1:ℝ)*h^4
  | _ => 0
noncomputable def tab_hsq_row21 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 21 => (-1/1:ℝ) + (-2/3:ℝ)*h^2 + (-1/9:ℝ)*h^4
  | _ => 0
noncomputable def tab_hsq_row22 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 8 => (-2/1:ℝ) + (4/1:ℝ)*h^2 + (14/9:ℝ)*h^4
  | 22 => (-2/1:ℝ) + (4/1:ℝ)*h^2 + (-50/9:ℝ)*h^4
  | _ => 0
noncomputable def tab_hsq_row23 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 7 => (2/1:ℝ) + (-4/1:ℝ)*h^2 + (-14/9:ℝ)*h^4
  | 23 => (-2/1:ℝ) + (4/1:ℝ)*h^2 + (-50/9:ℝ)*h^4
  | _ => 0
noncomputable def tab_gram_row21 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 2 => (1/1:ℝ)*r^4 + (2/1:ℝ)*h^2*r^2 + (2/1:ℝ)*h^2*r^4 + (4/3:ℝ)*h^4*r^2 + (-3/1:ℝ)*h^4*r^4 + (-10/3:ℝ)*h^6*r^2
  | 4 => (-1/1:ℝ)*r^4 + (-2/1:ℝ)*h^2*r^2 + (-2/1:ℝ)*h^2*r^4 + (-4/3:ℝ)*h^4*r^2 + (3/1:ℝ)*h^4*r^4 + (10/3:ℝ)*h^6*r^2
  | 11 => (1/1:ℝ)*h^3*r + (8/3:ℝ)*h^3*r^3 + (2/1:ℝ)*h^5*r + (-8/3:ℝ)*h^5*r^3 + (-3/1:ℝ)*h^7*r
  | 12 => (1/2:ℝ)*h^3*r + (1/3:ℝ)*h^5*r + (1/18:ℝ)*h^7*r
  | 19 => (1/1:ℝ)*h^3*r + (8/3:ℝ)*h^3*r^3 + (2/1:ℝ)*h^5*r + (-8/3:ℝ)*h^5*r^3 + (-3/1:ℝ)*h^7*r
  | 21 => (2/1:ℝ)*r^4 + (9/4:ℝ)*h^2*r^2 + (-4/1:ℝ)*h^2*r^4 + (1/1:ℝ)*h^4 + (-23/6:ℝ)*h^4*r^2 + (2/1:ℝ)*h^4*r^4 + (2/3:ℝ)*h^6 + (73/36:ℝ)*h^6*r^2 + (1/9:ℝ)*h^8
  | _ => 0
noncomputable def tab_gram_row22 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 3 => (1/1:ℝ)*r^4 + (2/1:ℝ)*h^2*r^2 + (2/1:ℝ)*h^2*r^4 + (4/3:ℝ)*h^4*r^2 + (-3/1:ℝ)*h^4*r^4 + (-10/3:ℝ)*h^6*r^2
  | 8 => (-1/1:ℝ)*r^4 + (-1/1:ℝ)*h^2*r^2 + (2/1:ℝ)*h^2*r^4 + (2/1:ℝ)*h^4 + (-10/3:ℝ)*h^4*r^2 + (-1/1:ℝ)*h^4*r^4 + (-4/1:ℝ)*h^6 + (-25/9:ℝ)*h^6*r^2 + (-14/9:ℝ)*h^8
  | 13 => (1/2:ℝ)*h^3*r + (1/3:ℝ)*h^5*r + (1/18:ℝ)*h^7*r
  | 17 => (-2/1:ℝ)*h^3*r + (-4/3:ℝ)*h^5*r + (-2/9:ℝ)*h^7*r
  | 18 => (-1/1:ℝ)*h^3*r + (-8/3:ℝ)*h^3*r^3 + (-2/1:ℝ)*h^5*r + (8/3:ℝ)*h^5*r^3 + (3/1:ℝ)*h^7*r
  | 22 => (2/1:ℝ)*r^4 + (13/4:ℝ)*h^2*r^2 + (4/1:ℝ)*h^2*r^4 + (2/1:ℝ)*h^4 + (-1/2:ℝ)*h^4*r^2 + (10/1:ℝ)*h^4*r^4 + (-4/1:ℝ)*h^6 + (557/36:ℝ)*h^6*r^2 + (50/9:ℝ)*h^8
  | _ => 0
noncomputable def tab_gram_row23 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 0 => (-1/1:ℝ)*r^4 + (-2/1:ℝ)*h^2*r^2 + (-2/1:ℝ)*h^2*r^4 + (-4/3:ℝ)*h^4*r^2 + (3/1:ℝ)*h^4*r^4 + (10/3:ℝ)*h^6*r^2
  | 7 => (1/1:ℝ)*r^4 + (1/1:ℝ)*h^2*r^2 + (-2/1:ℝ)*h^2*r^4 + (-2/1:ℝ)*h^4 + (10/3:ℝ)*h^4*r^2 + (1/1:ℝ)*h^4*r^4 + (4/1:ℝ)*h^6 + (25/9:ℝ)*h^6*r^2 + (14/9:ℝ)*h^8
  | 9 => (-1/1:ℝ)*h^3*r + (-8/3:ℝ)*h^3*r^3 + (-2/1:ℝ)*h^5*r + (8/3:ℝ)*h^5*r^3 + (3/1:ℝ)*h^7*r
  | 14 => (1/2:ℝ)*h^3*r + (1/3:ℝ)*h^5*r + (1/18:ℝ)*h^7*r
  | 16 => (2/1:ℝ)*h^3*r + (4/3:ℝ)*h^5*r + (2/9:ℝ)*h^7*r
  | 23 => (2/1:ℝ)*r^4 + (13/4:ℝ)*h^2*r^2 + (4/1:ℝ)*h^2*r^4 + (2/1:ℝ)*h^4 + (-1/2:ℝ)*h^4*r^2 + (10/1:ℝ)*h^4*r^4 + (-4/1:ℝ)*h^6 + (557/36:ℝ)*h^6*r^2 + (50/9:ℝ)*h^8
  | _ => 0
noncomputable def tab_dd_row21 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 2 => (-1/1:ℝ)*r^2 + (1/1:ℝ)*r^4 + (-1/1:ℝ)*h^2*r^2 + (2/1:ℝ)*h^2*r^4 + (5/1:ℝ)*h^4*r^2 + (-3/1:ℝ)*h^4*r^4 + (-3/1:ℝ)*h^6*r^2
  | 4 => (1/1:ℝ)*r^2 + (-1/1:ℝ)*r^4 + (1/1:ℝ)*h^2*r^2 + (-2/1:ℝ)*h^2*r^4 + (-5/1:ℝ)*h^4*r^2 + (3/1:ℝ)*h^4*r^4 + (3/1:ℝ)*h^6*r^2
  | 11 => (1/1:ℝ)*h*r + (-1/1:ℝ)*h*r^3 + (-5/3:ℝ)*h^3*r + (2/3:ℝ)*h^3*r^3 + (3/1:ℝ)*h^5*r + (-7/3:ℝ)*h^5*r^3 + (-7/3:ℝ)*h^7*r
  | 19 => (1/1:ℝ)*h*r + (-1/1:ℝ)*h*r^3 + (-5/3:ℝ)*h^3*r + (2/3:ℝ)*h^3*r^3 + (3/1:ℝ)*h^5*r + (-7/3:ℝ)*h^5*r^3 + (-7/3:ℝ)*h^7*r
  | 21 => (2/1:ℝ)*r^4 + (-2/1:ℝ)*r^6 + (-1/1:ℝ)*h^2 + (3/1:ℝ)*h^2*r^2 + (-4/1:ℝ)*h^2*r^4 + (1/3:ℝ)*h^4 + (-10/3:ℝ)*h^4*r^2 + (2/1:ℝ)*h^4*r^4 + (5/9:ℝ)*h^6 + (19/9:ℝ)*h^6*r^2 + (1/9:ℝ)*h^8
  | _ => 0
noncomputable def tab_dd_row22 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 3 => (-1/1:ℝ)*r^2 + (1/1:ℝ)*r^4 + (-1/1:ℝ)*h^2*r^2 + (2/1:ℝ)*h^2*r^4 + (5/1:ℝ)*h^4*r^2 + (-3/1:ℝ)*h^4*r^4 + (-3/1:ℝ)*h^6*r^2
  | 8 => (1/1:ℝ)*r^2 + (-1/1:ℝ)*r^4 + (-2/1:ℝ)*h^2 + (-1/1:ℝ)*h^2*r^2 + (2/1:ℝ)*h^2*r^4 + (6/1:ℝ)*h^4 + (-1/1:ℝ)*h^4*r^2 + (-1/1:ℝ)*h^4*r^4 + (-22/9:ℝ)*h^6 + (-23/9:ℝ)*h^6*r^2 + (-14/9:ℝ)*h^8
  | 17 => (-1/1:ℝ)*h*r + (1/1:ℝ)*h*r^3 + (-7/3:ℝ)*h^3*r + (10/3:ℝ)*h^3*r^3 + (7/3:ℝ)*h^5*r + (1/1:ℝ)*h^5*r^3 + (1/1:ℝ)*h^7*r
  | 18 => (-1/1:ℝ)*h*r + (1/1:ℝ)*h*r^3 + (5/3:ℝ)*h^3*r + (-2/3:ℝ)*h^3*r^3 + (-3/1:ℝ)*h^5*r + (7/3:ℝ)*h^5*r^3 + (7/3:ℝ)*h^7*r
  | 22 => (2/1:ℝ)*r^4 + (-2/1:ℝ)*r^6 + (-2/1:ℝ)*h^2 + (4/1:ℝ)*h^2*r^2 + (-4/1:ℝ)*h^2*r^4 + (6/1:ℝ)*h^4 + (-16/1:ℝ)*h^4*r^2 + (10/1:ℝ)*h^4*r^4 + (-86/9:ℝ)*h^6 + (140/9:ℝ)*h^6*r^2 + (50/9:ℝ)*h^8
  | _ => 0
noncomputable def tab_dd_row23 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 0 => (1/1:ℝ)*r^2 + (-1/1:ℝ)*r^4 + (1/1:ℝ)*h^2*r^2 + (-2/1:ℝ)*h^2*r^4 + (-5/1:ℝ)*h^4*r^2 + (3/1:ℝ)*h^4*r^4 + (3/1:ℝ)*h^6*r^2
  | 7 => (-1/1:ℝ)*r^2 + (1/1:ℝ)*r^4 + (2/1:ℝ)*h^2 + (1/1:ℝ)*h^2*r^2 + (-2/1:ℝ)*h^2*r^4 + (-6/1:ℝ)*h^4 + (1/1:ℝ)*h^4*r^2 + (1/1:ℝ)*h^4*r^4 + (22/9:ℝ)*h^6 + (23/9:ℝ)*h^6*r^2 + (14/9:ℝ)*h^8
  | 9 => (-1/1:ℝ)*h*r + (1/1:ℝ)*h*r^3 + (5/3:ℝ)*h^3*r + (-2/3:ℝ)*h^3*r^3 + (-3/1:ℝ)*h^5*r + (7/3:ℝ)*h^5*r^3 + (7/3:ℝ)*h^7*r
  | 16 => (1/1:ℝ)*h*r + (-1/1:ℝ)*h*r^3 + (7/3:ℝ)*h^3*r + (-10/3:ℝ)*h^3*r^3 + (-7/3:ℝ)*h^5*r + (-1/1:ℝ)*h^5*r^3 + (-1/1:ℝ)*h^7*r
  | 23 => (2/1:ℝ)*r^4 + (-2/1:ℝ)*r^6 + (-2/1:ℝ)*h^2 + (4/1:ℝ)*h^2*r^2 + (-4/1:ℝ)*h^2*r^4 + (6/1:ℝ)*h^4 + (-16/1:ℝ)*h^4*r^2 + (10/1:ℝ)*h^4*r^4 + (-86/9:ℝ)*h^6 + (140/9:ℝ)*h^6*r^2 + (50/9:ℝ)*h^8
  | _ => 0
end ZPN7214
