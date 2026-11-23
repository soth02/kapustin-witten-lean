import ZPNImporter209
set_option autoImplicit false
open scoped Matrix BigOperators
open KWCPhys363 ZPN209
namespace ZPNRows12To14214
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
noncomputable def tab_xyl_row12 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | _ => 0
noncomputable def tab_xyl_row13 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 17 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_xyl_row14 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 16 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_xtx_row12 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 2 => (1/1:ℝ)
  | 4 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_xtx_row13 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 3 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_xtx_row14 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 0 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_xtt_row12 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | _ => 0
noncomputable def tab_xtt_row13 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 8 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_xtt_row14 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 7 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_jj_row12 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 2 => (1/1:ℝ)*h*r + (-1/1:ℝ)*h*r^3 + (-8/3:ℝ)*h^3*r + (-2/1:ℝ)*h^3*r^3 + (1/1:ℝ)*h^5*r + (1/3:ℝ)*h^5*r^3 + (2/3:ℝ)*h^7*r
  | 4 => (-1/1:ℝ)*h*r + (1/1:ℝ)*h*r^3 + (8/3:ℝ)*h^3*r + (2/1:ℝ)*h^3*r^3 + (-1/1:ℝ)*h^5*r + (-1/3:ℝ)*h^5*r^3 + (-2/3:ℝ)*h^7*r
  | 11 => (1/1:ℝ)*r^2 + (3/1:ℝ)*h^2*r^2 + (-11/3:ℝ)*h^4*r^2 + (-1/3:ℝ)*h^6*r^2
  | 19 => (1/1:ℝ)*r^2 + (3/1:ℝ)*h^2*r^2 + (-11/3:ℝ)*h^4*r^2 + (-1/3:ℝ)*h^6*r^2
  | 21 => (1/2:ℝ)*h^3*r + (1/3:ℝ)*h^5*r + (1/18:ℝ)*h^7*r
  | _ => 0
noncomputable def tab_jj_row13 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 3 => (1/1:ℝ)*h*r + (-1/1:ℝ)*h*r^3 + (-8/3:ℝ)*h^3*r + (-2/1:ℝ)*h^3*r^3 + (1/1:ℝ)*h^5*r + (1/3:ℝ)*h^5*r^3 + (2/3:ℝ)*h^7*r
  | 8 => (-1/1:ℝ)*h*r + (1/1:ℝ)*h*r^3 + (-1/3:ℝ)*h^3*r + (10/3:ℝ)*h^3*r^3 + (11/3:ℝ)*h^5*r + (1/1:ℝ)*h^5*r^3 + (11/9:ℝ)*h^7*r
  | 17 => (-1/1:ℝ)*r^2 + (-7/3:ℝ)*h^4*r^2 + (-2/9:ℝ)*h^6*r^2
  | 18 => (-1/1:ℝ)*r^2 + (-3/1:ℝ)*h^2*r^2 + (11/3:ℝ)*h^4*r^2 + (1/3:ℝ)*h^6*r^2
  | 22 => (1/2:ℝ)*h^3*r + (1/3:ℝ)*h^5*r + (1/18:ℝ)*h^7*r
  | _ => 0
noncomputable def tab_jj_row14 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 0 => (-1/1:ℝ)*h*r + (1/1:ℝ)*h*r^3 + (8/3:ℝ)*h^3*r + (2/1:ℝ)*h^3*r^3 + (-1/1:ℝ)*h^5*r + (-1/3:ℝ)*h^5*r^3 + (-2/3:ℝ)*h^7*r
  | 7 => (1/1:ℝ)*h*r + (-1/1:ℝ)*h*r^3 + (1/3:ℝ)*h^3*r + (-10/3:ℝ)*h^3*r^3 + (-11/3:ℝ)*h^5*r + (-1/1:ℝ)*h^5*r^3 + (-11/9:ℝ)*h^7*r
  | 9 => (-1/1:ℝ)*r^2 + (-3/1:ℝ)*h^2*r^2 + (11/3:ℝ)*h^4*r^2 + (1/3:ℝ)*h^6*r^2
  | 16 => (1/1:ℝ)*r^2 + (7/3:ℝ)*h^4*r^2 + (2/9:ℝ)*h^6*r^2
  | 23 => (1/2:ℝ)*h^3*r + (1/3:ℝ)*h^5*r + (1/18:ℝ)*h^7*r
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
noncomputable def tab_ltx_row6 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | _ => 0
noncomputable def tab_ltx_row7 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 3 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_ltx_row8 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 0 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_txl_row6 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 2 => (1/1:ℝ)
  | 4 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_txl_row7 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | _ => 0
noncomputable def tab_txl_row8 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | _ => 0
noncomputable def tab_lbc_row6 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | _ => 0
noncomputable def tab_lbc_row7 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 3 => (-1/1:ℝ)*r^2
  | 22 => (-1/1:ℝ)*r^2 + (-4/1:ℝ)*h^2
  | _ => 0
noncomputable def tab_lbc_row8 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 0 => (1/1:ℝ)*r^2
  | 23 => (-1/1:ℝ)*r^2 + (-4/1:ℝ)*h^2
  | _ => 0
noncomputable def tab_bcl_row6 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 2 => (1/1:ℝ)*r^2
  | 4 => (-1/1:ℝ)*r^2
  | _ => 0
noncomputable def tab_bcl_row7 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 22 => (-1/1:ℝ)*r^2 + (-4/1:ℝ)*h^2
  | _ => 0
noncomputable def tab_bcl_row8 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 23 => (-1/1:ℝ)*r^2 + (-4/1:ℝ)*h^2
  | _ => 0
noncomputable def tab_xbc_row12 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 2 => (1/1:ℝ)*r^2
  | 4 => (-1/1:ℝ)*r^2
  | _ => 0
noncomputable def tab_xbc_row13 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 3 => (1/1:ℝ)*r^2
  | 8 => (-1/1:ℝ)*r^2 + (-4/1:ℝ)*h^2
  | _ => 0
noncomputable def tab_xbc_row14 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 0 => (-1/1:ℝ)*r^2
  | 7 => (1/1:ℝ)*r^2 + (4/1:ℝ)*h^2
  | _ => 0
noncomputable def tab_comtx_row6 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 2 => (-1/1:ℝ)
  | 4 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_comtx_row7 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 3 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_comtx_row8 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 0 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_combc_row6 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 2 => (-1/1:ℝ)*r^2
  | 4 => (1/1:ℝ)*r^2
  | _ => 0
noncomputable def tab_combc_row7 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 3 => (-1/1:ℝ)*r^2
  | _ => 0
noncomputable def tab_combc_row8 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 0 => (1/1:ℝ)*r^2
  | _ => 0
noncomputable def tab_yctx_row12 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 2 => (1/1:ℝ)
  | 4 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_yctx_row13 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 3 => (1/1:ℝ)
  | _ => 0
noncomputable def tab_yctx_row14 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 0 => (-1/1:ℝ)
  | _ => 0
noncomputable def tab_ycbc_row12 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 2 => (1/1:ℝ)*r^2
  | 4 => (-1/1:ℝ)*r^2
  | _ => 0
noncomputable def tab_ycbc_row13 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 3 => (1/1:ℝ)*r^2
  | _ => 0
noncomputable def tab_ycbc_row14 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 0 => (-1/1:ℝ)*r^2
  | _ => 0
noncomputable def tab_bcsq_row12 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 11 => (-1/1:ℝ)*r^4 + (-4/1:ℝ)*h^2*r^2
  | 12 => (2/1:ℝ)*r^4
  | 19 => (-1/1:ℝ)*r^4 + (-4/1:ℝ)*h^2*r^2
  | _ => 0
noncomputable def tab_bcsq_row13 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 13 => (2/1:ℝ)*r^4 + (8/1:ℝ)*h^2*r^2 + (16/1:ℝ)*h^4
  | 17 => (1/1:ℝ)*r^4
  | 18 => (1/1:ℝ)*r^4 + (4/1:ℝ)*h^2*r^2
  | _ => 0
noncomputable def tab_bcsq_row14 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 9 => (1/1:ℝ)*r^4 + (4/1:ℝ)*h^2*r^2
  | 14 => (2/1:ℝ)*r^4 + (8/1:ℝ)*h^2*r^2 + (16/1:ℝ)*h^4
  | 16 => (-1/1:ℝ)*r^4
  | _ => 0
noncomputable def tab_nn_row12 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 2 => (16/3:ℝ)*h^3*r
  | 4 => (-16/3:ℝ)*h^3*r
  | 11 => (-2/1:ℝ)*r^4 + (-8/1:ℝ)*h^2*r^2
  | 12 => (2/1:ℝ)*r^4
  | 19 => (-2/1:ℝ)*r^4 + (-8/1:ℝ)*h^2*r^2
  | _ => 0
noncomputable def tab_nn_row13 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 3 => (16/3:ℝ)*h^3*r
  | 13 => (2/1:ℝ)*r^4 + (8/1:ℝ)*h^2*r^2 + (16/1:ℝ)*h^4
  | 17 => (2/1:ℝ)*r^4
  | 18 => (2/1:ℝ)*r^4 + (8/1:ℝ)*h^2*r^2
  | _ => 0
noncomputable def tab_nn_row14 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 0 => (-16/3:ℝ)*h^3*r
  | 9 => (2/1:ℝ)*r^4 + (8/1:ℝ)*h^2*r^2
  | 14 => (2/1:ℝ)*r^4 + (8/1:ℝ)*h^2*r^2 + (16/1:ℝ)*h^4
  | 16 => (-2/1:ℝ)*r^4
  | _ => 0
noncomputable def tab_hsq_row12 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | _ => 0
noncomputable def tab_hsq_row13 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 13 => (-1/1:ℝ) + (14/3:ℝ)*h^2 + (-49/9:ℝ)*h^4
  | _ => 0
noncomputable def tab_hsq_row14 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 14 => (-1/1:ℝ) + (14/3:ℝ)*h^2 + (-49/9:ℝ)*h^4
  | _ => 0
noncomputable def tab_gram_row12 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 2 => (-1/1:ℝ)*h^3*r + (8/3:ℝ)*h^3*r^3 + (10/3:ℝ)*h^5*r + (-8/3:ℝ)*h^5*r^3 + (-7/3:ℝ)*h^7*r
  | 4 => (1/1:ℝ)*h^3*r + (-8/3:ℝ)*h^3*r^3 + (-10/3:ℝ)*h^5*r + (8/3:ℝ)*h^5*r^3 + (7/3:ℝ)*h^7*r
  | 11 => (-1/1:ℝ)*r^4 + (-2/1:ℝ)*h^2*r^4 + (-8/3:ℝ)*h^4*r^2 + (3/1:ℝ)*h^4*r^4 + (8/3:ℝ)*h^6*r^2
  | 12 => (2/1:ℝ)*r^4 + (9/4:ℝ)*h^2*r^2 + (-4/1:ℝ)*h^2*r^4 + (-23/6:ℝ)*h^4*r^2 + (2/1:ℝ)*h^4*r^4 + (73/36:ℝ)*h^6*r^2
  | 19 => (-1/1:ℝ)*r^4 + (-2/1:ℝ)*h^2*r^4 + (-8/3:ℝ)*h^4*r^2 + (3/1:ℝ)*h^4*r^4 + (8/3:ℝ)*h^6*r^2
  | 21 => (1/2:ℝ)*h^3*r + (1/3:ℝ)*h^5*r + (1/18:ℝ)*h^7*r
  | _ => 0
noncomputable def tab_gram_row13 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 3 => (-1/1:ℝ)*h^3*r + (8/3:ℝ)*h^3*r^3 + (10/3:ℝ)*h^5*r + (-8/3:ℝ)*h^5*r^3 + (-7/3:ℝ)*h^7*r
  | 8 => (2/1:ℝ)*h^3*r + (4/3:ℝ)*h^5*r + (2/9:ℝ)*h^7*r
  | 13 => (2/1:ℝ)*r^4 + (13/4:ℝ)*h^2*r^2 + (4/1:ℝ)*h^2*r^4 + (1/1:ℝ)*h^4 + (-1/2:ℝ)*h^4*r^2 + (10/1:ℝ)*h^4*r^4 + (-14/3:ℝ)*h^6 + (557/36:ℝ)*h^6*r^2 + (49/9:ℝ)*h^8
  | 17 => (1/1:ℝ)*r^4 + (-1/1:ℝ)*h^2*r^2 + (-2/1:ℝ)*h^2*r^4 + (-10/3:ℝ)*h^4*r^2 + (1/1:ℝ)*h^4*r^4 + (7/9:ℝ)*h^6*r^2
  | 18 => (1/1:ℝ)*r^4 + (2/1:ℝ)*h^2*r^4 + (8/3:ℝ)*h^4*r^2 + (-3/1:ℝ)*h^4*r^4 + (-8/3:ℝ)*h^6*r^2
  | 22 => (1/2:ℝ)*h^3*r + (1/3:ℝ)*h^5*r + (1/18:ℝ)*h^7*r
  | _ => 0
noncomputable def tab_gram_row14 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 0 => (1/1:ℝ)*h^3*r + (-8/3:ℝ)*h^3*r^3 + (-10/3:ℝ)*h^5*r + (8/3:ℝ)*h^5*r^3 + (7/3:ℝ)*h^7*r
  | 7 => (-2/1:ℝ)*h^3*r + (-4/3:ℝ)*h^5*r + (-2/9:ℝ)*h^7*r
  | 9 => (1/1:ℝ)*r^4 + (2/1:ℝ)*h^2*r^4 + (8/3:ℝ)*h^4*r^2 + (-3/1:ℝ)*h^4*r^4 + (-8/3:ℝ)*h^6*r^2
  | 14 => (2/1:ℝ)*r^4 + (13/4:ℝ)*h^2*r^2 + (4/1:ℝ)*h^2*r^4 + (1/1:ℝ)*h^4 + (-1/2:ℝ)*h^4*r^2 + (10/1:ℝ)*h^4*r^4 + (-14/3:ℝ)*h^6 + (557/36:ℝ)*h^6*r^2 + (49/9:ℝ)*h^8
  | 16 => (-1/1:ℝ)*r^4 + (1/1:ℝ)*h^2*r^2 + (2/1:ℝ)*h^2*r^4 + (10/3:ℝ)*h^4*r^2 + (-1/1:ℝ)*h^4*r^4 + (-7/9:ℝ)*h^6*r^2
  | 23 => (1/2:ℝ)*h^3*r + (1/3:ℝ)*h^5*r + (1/18:ℝ)*h^7*r
  | _ => 0
noncomputable def tab_dd_row12 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 2 => (-1/1:ℝ)*h*r + (1/1:ℝ)*h*r^3 + (5/3:ℝ)*h^3*r + (-2/3:ℝ)*h^3*r^3 + (7/3:ℝ)*h^5*r + (-3/1:ℝ)*h^5*r^3 + (-3/1:ℝ)*h^7*r
  | 4 => (1/1:ℝ)*h*r + (-1/1:ℝ)*h*r^3 + (-5/3:ℝ)*h^3*r + (2/3:ℝ)*h^3*r^3 + (-7/3:ℝ)*h^5*r + (3/1:ℝ)*h^5*r^3 + (3/1:ℝ)*h^7*r
  | 11 => (-1/1:ℝ)*r^2 + (-1/1:ℝ)*r^4 + (2/1:ℝ)*r^6 + (-3/1:ℝ)*h^2*r^2 + (6/1:ℝ)*h^2*r^4 + (1/1:ℝ)*h^4*r^2 + (3/1:ℝ)*h^4*r^4 + (3/1:ℝ)*h^6*r^2
  | 12 => (2/1:ℝ)*r^4 + (-2/1:ℝ)*r^6 + (2/1:ℝ)*h^2*r^2 + (-4/1:ℝ)*h^2*r^4 + (-4/1:ℝ)*h^4*r^2 + (2/1:ℝ)*h^4*r^4 + (2/1:ℝ)*h^6*r^2
  | 19 => (-1/1:ℝ)*r^2 + (-1/1:ℝ)*r^4 + (2/1:ℝ)*r^6 + (-3/1:ℝ)*h^2*r^2 + (6/1:ℝ)*h^2*r^4 + (1/1:ℝ)*h^4*r^2 + (3/1:ℝ)*h^4*r^4 + (3/1:ℝ)*h^6*r^2
  | _ => 0
noncomputable def tab_dd_row13 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 3 => (-1/1:ℝ)*h*r + (1/1:ℝ)*h*r^3 + (5/3:ℝ)*h^3*r + (-2/3:ℝ)*h^3*r^3 + (7/3:ℝ)*h^5*r + (-3/1:ℝ)*h^5*r^3 + (-3/1:ℝ)*h^7*r
  | 8 => (1/1:ℝ)*h*r + (-1/1:ℝ)*h*r^3 + (7/3:ℝ)*h^3*r + (-10/3:ℝ)*h^3*r^3 + (-7/3:ℝ)*h^5*r + (-1/1:ℝ)*h^5*r^3 + (-1/1:ℝ)*h^7*r
  | 13 => (2/1:ℝ)*r^4 + (-2/1:ℝ)*r^6 + (-1/1:ℝ)*h^2 + (3/1:ℝ)*h^2*r^2 + (-4/1:ℝ)*h^2*r^4 + (17/3:ℝ)*h^4 + (-50/3:ℝ)*h^4*r^2 + (10/1:ℝ)*h^4*r^4 + (-91/9:ℝ)*h^6 + (139/9:ℝ)*h^6*r^2 + (49/9:ℝ)*h^8
  | 17 => (1/1:ℝ)*r^2 + (1/1:ℝ)*r^4 + (-2/1:ℝ)*r^6 + (-1/1:ℝ)*h^2*r^2 + (-2/1:ℝ)*h^2*r^4 + (-1/1:ℝ)*h^4*r^2 + (1/1:ℝ)*h^4*r^4 + (1/1:ℝ)*h^6*r^2
  | 18 => (1/1:ℝ)*r^2 + (1/1:ℝ)*r^4 + (-2/1:ℝ)*r^6 + (3/1:ℝ)*h^2*r^2 + (-6/1:ℝ)*h^2*r^4 + (-1/1:ℝ)*h^4*r^2 + (-3/1:ℝ)*h^4*r^4 + (-3/1:ℝ)*h^6*r^2
  | _ => 0
noncomputable def tab_dd_row14 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 0 => (1/1:ℝ)*h*r + (-1/1:ℝ)*h*r^3 + (-5/3:ℝ)*h^3*r + (2/3:ℝ)*h^3*r^3 + (-7/3:ℝ)*h^5*r + (3/1:ℝ)*h^5*r^3 + (3/1:ℝ)*h^7*r
  | 7 => (-1/1:ℝ)*h*r + (1/1:ℝ)*h*r^3 + (-7/3:ℝ)*h^3*r + (10/3:ℝ)*h^3*r^3 + (7/3:ℝ)*h^5*r + (1/1:ℝ)*h^5*r^3 + (1/1:ℝ)*h^7*r
  | 9 => (1/1:ℝ)*r^2 + (1/1:ℝ)*r^4 + (-2/1:ℝ)*r^6 + (3/1:ℝ)*h^2*r^2 + (-6/1:ℝ)*h^2*r^4 + (-1/1:ℝ)*h^4*r^2 + (-3/1:ℝ)*h^4*r^4 + (-3/1:ℝ)*h^6*r^2
  | 14 => (2/1:ℝ)*r^4 + (-2/1:ℝ)*r^6 + (-1/1:ℝ)*h^2 + (3/1:ℝ)*h^2*r^2 + (-4/1:ℝ)*h^2*r^4 + (17/3:ℝ)*h^4 + (-50/3:ℝ)*h^4*r^2 + (10/1:ℝ)*h^4*r^4 + (-91/9:ℝ)*h^6 + (139/9:ℝ)*h^6*r^2 + (49/9:ℝ)*h^8
  | 16 => (-1/1:ℝ)*r^2 + (-1/1:ℝ)*r^4 + (2/1:ℝ)*r^6 + (1/1:ℝ)*h^2*r^2 + (2/1:ℝ)*h^2*r^4 + (1/1:ℝ)*h^4*r^2 + (-1/1:ℝ)*h^4*r^4 + (-1/1:ℝ)*h^6*r^2
  | _ => 0
noncomputable def cof (h r : ℝ) : Mat24 := fun u v =>
      match u.val, v.val with
      | 12, 2 => h * r - (2 / 3 : ℝ) * h ^ 3 * r - 3 * h ^ 5 * r
      | 12, 4 => -h * r + (2 / 3 : ℝ) * h ^ 3 * r + 3 * h ^ 5 * r
      | 12, 11 => r ^ 2 + 2 * r ^ 4 + 4 * h ^ 2 * r ^ 2 + 3 * h ^ 4 * r ^ 2
      | 12, 12 => -2 * r ^ 4 - 2 * h ^ 2 * r ^ 2 + 2 * h ^ 4 * r ^ 2
      | 12, 19 => r ^ 2 + 2 * r ^ 4 + 4 * h ^ 2 * r ^ 2 + 3 * h ^ 4 * r ^ 2
      | 13, 3 => h * r - (2 / 3 : ℝ) * h ^ 3 * r - 3 * h ^ 5 * r
      | 13, 8 => -h * r - (10 / 3 : ℝ) * h ^ 3 * r - h ^ 5 * r
      | 13, 13 => -2 * r ^ 4 + h ^ 2 - 2 * h ^ 2 * r ^ 2 - (14 / 3 : ℝ) * h ^ 4 + 10 * h ^ 4 * r ^ 2 + (49 / 9 : ℝ) * h ^ 6
      | 13, 17 => -r ^ 2 - 2 * r ^ 4 + h ^ 4 * r ^ 2
      | 13, 18 => -r ^ 2 - 2 * r ^ 4 - 4 * h ^ 2 * r ^ 2 - 3 * h ^ 4 * r ^ 2
      | 14, 0 => -h * r + (2 / 3 : ℝ) * h ^ 3 * r + 3 * h ^ 5 * r
      | 14, 7 => h * r + (10 / 3 : ℝ) * h ^ 3 * r + h ^ 5 * r
      | 14, 9 => -r ^ 2 - 2 * r ^ 4 - 4 * h ^ 2 * r ^ 2 - 3 * h ^ 4 * r ^ 2
      | 14, 14 => -2 * r ^ 4 + h ^ 2 - 2 * h ^ 2 * r ^ 2 - (14 / 3 : ℝ) * h ^ 4 + 10 * h ^ 4 * r ^ 2 + (49 / 9 : ℝ) * h ^ 6
      | 14, 16 => r ^ 2 + 2 * r ^ 4 - h ^ 4 * r ^ 2
      | _, _ => 0
end ZPNRows12To14214
