import ZPNImporter209
set_option autoImplicit false
open scoped Matrix BigOperators
open KWCPhys363
open ZPN209
namespace ZPN3Rows214
noncomputable def tab_gram_row9 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 0 => (1/18:ℝ) * h^7 * r^1 + (1/3:ℝ) * h^5 * r^1 + (1/2:ℝ) * h^3 * r^1
  | 7 => (3/1:ℝ) * h^7 * r^1 + (8/3:ℝ) * h^5 * r^3 + (-2/1:ℝ) * h^5 * r^1 + (-8/3:ℝ) * h^3 * r^3 + (-1/1:ℝ) * h^3 * r^1
  | 9 => (1/9:ℝ) * h^8 + (73/36:ℝ) * h^6 * r^2 + (2/3:ℝ) * h^6 + (2/1:ℝ) * h^4 * r^4 + (-23/6:ℝ) * h^4 * r^2 + (1/1:ℝ) * h^4 + (-4/1:ℝ) * h^2 * r^4 + (9/4:ℝ) * h^2 * r^2 + (2/1:ℝ) * r^4
  | 14 => (-8/3:ℝ) * h^6 * r^2 + (-3/1:ℝ) * h^4 * r^4 + (8/3:ℝ) * h^4 * r^2 + (2/1:ℝ) * h^2 * r^4 + (1/1:ℝ) * r^4
  | 16 => (8/3:ℝ) * h^6 * r^2 + (3/1:ℝ) * h^4 * r^4 + (-8/3:ℝ) * h^4 * r^2 + (-2/1:ℝ) * h^2 * r^4 + (-1/1:ℝ) * r^4
  | 23 => (3/1:ℝ) * h^7 * r^1 + (8/3:ℝ) * h^5 * r^3 + (-2/1:ℝ) * h^5 * r^1 + (-8/3:ℝ) * h^3 * r^3 + (-1/1:ℝ) * h^3 * r^1
  | _ => 0

noncomputable def tab_xyl_row9 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with

  | _ => 0

noncomputable def tab_xtx_row9 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 7 => (1/1:ℝ)
  | 23 => (1/1:ℝ)
  | _ => 0

noncomputable def tab_xtt_row9 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with

  | _ => 0

noncomputable def tab_jj_row9 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 0 => (1/18:ℝ) * h^7 * r^1 + (1/3:ℝ) * h^5 * r^1 + (1/2:ℝ) * h^3 * r^1
  | 7 => (2/3:ℝ) * h^7 * r^1 + (1/3:ℝ) * h^5 * r^3 + (1/1:ℝ) * h^5 * r^1 + (-2/1:ℝ) * h^3 * r^3 + (-8/3:ℝ) * h^3 * r^1 + (-1/1:ℝ) * h^1 * r^3 + (1/1:ℝ) * h^1 * r^1
  | 9 => (-1/9:ℝ) * h^6 * r^2 + (-2/3:ℝ) * h^4 * r^2 + (-1/1:ℝ) * h^2 * r^2
  | 14 => (1/3:ℝ) * h^6 * r^2 + (11/3:ℝ) * h^4 * r^2 + (-3/1:ℝ) * h^2 * r^2 + (-1/1:ℝ) * r^2
  | 16 => (-1/3:ℝ) * h^6 * r^2 + (-11/3:ℝ) * h^4 * r^2 + (3/1:ℝ) * h^2 * r^2 + (1/1:ℝ) * r^2
  | 23 => (2/3:ℝ) * h^7 * r^1 + (1/3:ℝ) * h^5 * r^3 + (1/1:ℝ) * h^5 * r^1 + (-2/1:ℝ) * h^3 * r^3 + (-8/3:ℝ) * h^3 * r^1 + (-1/1:ℝ) * h^1 * r^3 + (1/1:ℝ) * h^1 * r^1
  | _ => 0

noncomputable def tab_hsq_row9 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 9 => (-1/9:ℝ) * h^4 + (-2/3:ℝ) * h^2 + (-1/1:ℝ)
  | _ => 0

noncomputable def tab_xbc_row9 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 7 => (1/1:ℝ) * r^2
  | 23 => (1/1:ℝ) * r^2
  | _ => 0

noncomputable def tab_ltx_row3 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with

  | _ => 0

noncomputable def tab_txl_row3 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 7 => (1/1:ℝ)
  | 23 => (1/1:ℝ)
  | _ => 0

noncomputable def tab_comtx_row3 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 7 => (-1/1:ℝ)
  | 23 => (-1/1:ℝ)
  | _ => 0

noncomputable def tab_yctx_row9 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 7 => (-1/1:ℝ)
  | 23 => (-1/1:ℝ)
  | _ => 0

noncomputable def tab_lbc_row3 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with

  | _ => 0

noncomputable def tab_bc_row3 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 8 => (1/1:ℝ) * r^2
  | 22 => (-1/1:ℝ) * r^2
  | _ => 0

noncomputable def tab_bcl_row3 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 7 => (1/1:ℝ) * r^2
  | 23 => (1/1:ℝ) * r^2
  | _ => 0

noncomputable def tab_combc_row3 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 7 => (-1/1:ℝ) * r^2
  | 23 => (-1/1:ℝ) * r^2
  | _ => 0

noncomputable def tab_ycbc_row9 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 7 => (-1/1:ℝ) * r^2
  | 23 => (-1/1:ℝ) * r^2
  | _ => 0

noncomputable def tab_bc_row14 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 9 => (1/1:ℝ) * r^2
  | 16 => (-4/1:ℝ) * h^2 + (-1/1:ℝ) * r^2
  | _ => 0

noncomputable def tab_bc_row16 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 9 => (-1/1:ℝ) * r^2
  | 14 => (-4/1:ℝ) * h^2 + (-1/1:ℝ) * r^2
  | _ => 0

noncomputable def tab_bcsq_row9 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 9 => (2/1:ℝ) * r^4
  | 14 => (4/1:ℝ) * h^2 * r^2 + (1/1:ℝ) * r^4
  | 16 => (-4/1:ℝ) * h^2 * r^2 + (-1/1:ℝ) * r^4
  | _ => 0

noncomputable def tab_nn_row9 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 9 => (2/1:ℝ) * r^4
  | 14 => (8/1:ℝ) * h^2 * r^2 + (2/1:ℝ) * r^4
  | 16 => (-8/1:ℝ) * h^2 * r^2 + (-2/1:ℝ) * r^4
  | _ => 0

noncomputable def tab_dd_row9 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 7 => (7/3:ℝ) * h^7 * r^1 + (7/3:ℝ) * h^5 * r^3 + (-3/1:ℝ) * h^5 * r^1 + (-2/3:ℝ) * h^3 * r^3 + (5/3:ℝ) * h^3 * r^1 + (1/1:ℝ) * h^1 * r^3 + (-1/1:ℝ) * h^1 * r^1
  | 9 => (1/9:ℝ) * h^8 + (19/9:ℝ) * h^6 * r^2 + (5/9:ℝ) * h^6 + (2/1:ℝ) * h^4 * r^4 + (-10/3:ℝ) * h^4 * r^2 + (1/3:ℝ) * h^4 + (-4/1:ℝ) * h^2 * r^4 + (3/1:ℝ) * h^2 * r^2 + (-1/1:ℝ) * h^2 + (-2/1:ℝ) * r^6 + (2/1:ℝ) * r^4
  | 14 => (-3/1:ℝ) * h^6 * r^2 + (-3/1:ℝ) * h^4 * r^4 + (-1/1:ℝ) * h^4 * r^2 + (-6/1:ℝ) * h^2 * r^4 + (3/1:ℝ) * h^2 * r^2 + (-2/1:ℝ) * r^6 + (1/1:ℝ) * r^4 + (1/1:ℝ) * r^2
  | 16 => (3/1:ℝ) * h^6 * r^2 + (3/1:ℝ) * h^4 * r^4 + (1/1:ℝ) * h^4 * r^2 + (6/1:ℝ) * h^2 * r^4 + (-3/1:ℝ) * h^2 * r^2 + (2/1:ℝ) * r^6 + (-1/1:ℝ) * r^4 + (-1/1:ℝ) * r^2
  | 23 => (7/3:ℝ) * h^7 * r^1 + (7/3:ℝ) * h^5 * r^3 + (-3/1:ℝ) * h^5 * r^1 + (-2/3:ℝ) * h^3 * r^3 + (5/3:ℝ) * h^3 * r^1 + (1/1:ℝ) * h^1 * r^3 + (-1/1:ℝ) * h^1 * r^1
  | _ => 0

noncomputable def tab_gram_row10 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 1 => (1/18:ℝ) * h^7 * r^1 + (1/3:ℝ) * h^5 * r^1 + (1/2:ℝ) * h^3 * r^1
  | 5 => (16/9:ℝ) * h^7 * r^1 + (16/3:ℝ) * h^5 * r^1
  | 6 => (-3/1:ℝ) * h^7 * r^1 + (-8/3:ℝ) * h^5 * r^3 + (2/1:ℝ) * h^5 * r^1 + (8/3:ℝ) * h^3 * r^3 + (1/1:ℝ) * h^3 * r^1
  | 10 => (50/9:ℝ) * h^8 + (557/36:ℝ) * h^6 * r^2 + (-4/1:ℝ) * h^6 + (10/1:ℝ) * h^4 * r^4 + (-1/2:ℝ) * h^4 * r^2 + (2/1:ℝ) * h^4 + (4/1:ℝ) * h^2 * r^4 + (13/4:ℝ) * h^2 * r^2 + (2/1:ℝ) * r^4
  | 15 => (-8/3:ℝ) * h^6 * r^2 + (-3/1:ℝ) * h^4 * r^4 + (8/3:ℝ) * h^4 * r^2 + (2/1:ℝ) * h^2 * r^4 + (1/1:ℝ) * r^4
  | 20 => (-14/9:ℝ) * h^8 + (-7/9:ℝ) * h^6 * r^2 + (-4/1:ℝ) * h^6 + (-1/1:ℝ) * h^4 * r^4 + (10/3:ℝ) * h^4 * r^2 + (2/1:ℝ) * h^4 + (2/1:ℝ) * h^2 * r^4 + (1/1:ℝ) * h^2 * r^2 + (-1/1:ℝ) * r^4
  | _ => 0

noncomputable def tab_xyl_row10 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 20 => (1/1:ℝ)
  | _ => 0

noncomputable def tab_xtx_row10 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 6 => (-1/1:ℝ)
  | _ => 0

noncomputable def tab_xtt_row10 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 5 => (-1/1:ℝ)
  | _ => 0

noncomputable def tab_jj_row10 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 1 => (1/18:ℝ) * h^7 * r^1 + (1/3:ℝ) * h^5 * r^1 + (1/2:ℝ) * h^3 * r^1
  | 5 => (25/9:ℝ) * h^7 * r^1 + (1/1:ℝ) * h^5 * r^3 + (23/3:ℝ) * h^5 * r^1 + (-22/3:ℝ) * h^3 * r^3 + (-7/3:ℝ) * h^3 * r^1 + (1/1:ℝ) * h^1 * r^3 + (-1/1:ℝ) * h^1 * r^1
  | 6 => (-2/3:ℝ) * h^7 * r^1 + (-1/3:ℝ) * h^5 * r^3 + (-1/1:ℝ) * h^5 * r^1 + (2/1:ℝ) * h^3 * r^3 + (8/3:ℝ) * h^3 * r^1 + (1/1:ℝ) * h^1 * r^3 + (-1/1:ℝ) * h^1 * r^1
  | 10 => (-1/9:ℝ) * h^6 * r^2 + (-2/3:ℝ) * h^4 * r^2 + (-1/1:ℝ) * h^2 * r^2
  | 15 => (1/3:ℝ) * h^6 * r^2 + (11/3:ℝ) * h^4 * r^2 + (-3/1:ℝ) * h^2 * r^2 + (-1/1:ℝ) * r^2
  | 20 => (16/9:ℝ) * h^6 * r^2 + (17/1:ℝ) * h^4 * r^2 + (-2/1:ℝ) * h^2 * r^2 + (1/1:ℝ) * r^2
  | _ => 0

noncomputable def tab_hsq_row10 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 10 => (-50/9:ℝ) * h^4 + (4/1:ℝ) * h^2 + (-2/1:ℝ)
  | 20 => (14/9:ℝ) * h^4 + (4/1:ℝ) * h^2 + (-2/1:ℝ)
  | _ => 0

noncomputable def tab_xbc_row10 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 5 => (-4/1:ℝ) * h^2 + (-1/1:ℝ) * r^2
  | 6 => (-1/1:ℝ) * r^2
  | _ => 0

noncomputable def tab_ltx_row4 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 6 => (1/1:ℝ)
  | _ => 0

noncomputable def tab_txl_row4 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with

  | _ => 0

noncomputable def tab_comtx_row4 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 6 => (1/1:ℝ)
  | _ => 0

noncomputable def tab_yctx_row10 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 6 => (1/1:ℝ)
  | _ => 0

noncomputable def tab_lbc_row4 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 1 => (4/1:ℝ) * h^2 + (1/1:ℝ) * r^2
  | 6 => (1/1:ℝ) * r^2
  | _ => 0

noncomputable def tab_bcl_row4 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 1 => (4/1:ℝ) * h^2 + (1/1:ℝ) * r^2
  | _ => 0

noncomputable def tab_combc_row4 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 6 => (1/1:ℝ) * r^2
  | _ => 0

noncomputable def tab_ycbc_row10 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 6 => (1/1:ℝ) * r^2
  | _ => 0

noncomputable def tab_bc_row15 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 10 => (1/1:ℝ) * r^2
  | 20 => (-1/1:ℝ) * r^2
  | _ => 0

noncomputable def tab_bcsq_row10 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 10 => (16/1:ℝ) * h^4 + (8/1:ℝ) * h^2 * r^2 + (2/1:ℝ) * r^4
  | 15 => (4/1:ℝ) * h^2 * r^2 + (1/1:ℝ) * r^4
  | 20 => (-1/1:ℝ) * r^4
  | _ => 0

noncomputable def tab_nn_row10 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 5 => (32/3:ℝ) * h^3 * r^1
  | 10 => (16/1:ℝ) * h^4 + (8/1:ℝ) * h^2 * r^2 + (2/1:ℝ) * r^4
  | 15 => (8/1:ℝ) * h^2 * r^2 + (2/1:ℝ) * r^4
  | 20 => (-32/3:ℝ) * h^4 + (-2/1:ℝ) * r^4
  | _ => 0

noncomputable def tab_dd_row10 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 5 => (-1/1:ℝ) * h^7 * r^1 + (-1/1:ℝ) * h^5 * r^3 + (-7/3:ℝ) * h^5 * r^1 + (-10/3:ℝ) * h^3 * r^3 + (7/3:ℝ) * h^3 * r^1 + (-1/1:ℝ) * h^1 * r^3 + (1/1:ℝ) * h^1 * r^1
  | 6 => (-7/3:ℝ) * h^7 * r^1 + (-7/3:ℝ) * h^5 * r^3 + (3/1:ℝ) * h^5 * r^1 + (2/3:ℝ) * h^3 * r^3 + (-5/3:ℝ) * h^3 * r^1 + (-1/1:ℝ) * h^1 * r^3 + (1/1:ℝ) * h^1 * r^1
  | 10 => (50/9:ℝ) * h^8 + (140/9:ℝ) * h^6 * r^2 + (-86/9:ℝ) * h^6 + (10/1:ℝ) * h^4 * r^4 + (-16/1:ℝ) * h^4 * r^2 + (6/1:ℝ) * h^4 + (-4/1:ℝ) * h^2 * r^4 + (4/1:ℝ) * h^2 * r^2 + (-2/1:ℝ) * h^2 + (-2/1:ℝ) * r^6 + (2/1:ℝ) * r^4
  | 15 => (-3/1:ℝ) * h^6 * r^2 + (-3/1:ℝ) * h^4 * r^4 + (-1/1:ℝ) * h^4 * r^2 + (-6/1:ℝ) * h^2 * r^4 + (3/1:ℝ) * h^2 * r^2 + (-2/1:ℝ) * r^6 + (1/1:ℝ) * r^4 + (1/1:ℝ) * r^2
  | 20 => (-14/9:ℝ) * h^8 + (-23/9:ℝ) * h^6 * r^2 + (-22/9:ℝ) * h^6 + (-1/1:ℝ) * h^4 * r^4 + (-3/1:ℝ) * h^4 * r^2 + (6/1:ℝ) * h^4 + (2/1:ℝ) * h^2 * r^4 + (3/1:ℝ) * h^2 * r^2 + (-2/1:ℝ) * h^2 + (2/1:ℝ) * r^6 + (-1/1:ℝ) * r^4 + (-1/1:ℝ) * r^2
  | _ => 0

noncomputable def tab_gram_row11 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 2 => (1/18:ℝ) * h^7 * r^1 + (1/3:ℝ) * h^5 * r^1 + (1/2:ℝ) * h^3 * r^1
  | 4 => (-16/9:ℝ) * h^7 * r^1 + (-16/3:ℝ) * h^5 * r^1
  | 11 => (50/9:ℝ) * h^8 + (557/36:ℝ) * h^6 * r^2 + (-4/1:ℝ) * h^6 + (10/1:ℝ) * h^4 * r^4 + (-1/2:ℝ) * h^4 * r^2 + (2/1:ℝ) * h^4 + (4/1:ℝ) * h^2 * r^4 + (13/4:ℝ) * h^2 * r^2 + (2/1:ℝ) * r^4
  | 12 => (8/3:ℝ) * h^6 * r^2 + (3/1:ℝ) * h^4 * r^4 + (-8/3:ℝ) * h^4 * r^2 + (-2/1:ℝ) * h^2 * r^4 + (-1/1:ℝ) * r^4
  | 19 => (14/9:ℝ) * h^8 + (7/9:ℝ) * h^6 * r^2 + (4/1:ℝ) * h^6 + (1/1:ℝ) * h^4 * r^4 + (-10/3:ℝ) * h^4 * r^2 + (-2/1:ℝ) * h^4 + (-2/1:ℝ) * h^2 * r^4 + (-1/1:ℝ) * h^2 * r^2 + (1/1:ℝ) * r^4
  | 21 => (-3/1:ℝ) * h^7 * r^1 + (-8/3:ℝ) * h^5 * r^3 + (2/1:ℝ) * h^5 * r^1 + (8/3:ℝ) * h^3 * r^3 + (1/1:ℝ) * h^3 * r^1
  | _ => 0

noncomputable def tab_xyl_row11 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 19 => (-1/1:ℝ)
  | _ => 0

noncomputable def tab_xtx_row11 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 21 => (-1/1:ℝ)
  | _ => 0

noncomputable def tab_xtt_row11 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 4 => (1/1:ℝ)
  | _ => 0

noncomputable def tab_jj_row11 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 2 => (1/18:ℝ) * h^7 * r^1 + (1/3:ℝ) * h^5 * r^1 + (1/2:ℝ) * h^3 * r^1
  | 4 => (-25/9:ℝ) * h^7 * r^1 + (-1/1:ℝ) * h^5 * r^3 + (-23/3:ℝ) * h^5 * r^1 + (22/3:ℝ) * h^3 * r^3 + (7/3:ℝ) * h^3 * r^1 + (-1/1:ℝ) * h^1 * r^3 + (1/1:ℝ) * h^1 * r^1
  | 11 => (-1/9:ℝ) * h^6 * r^2 + (-2/3:ℝ) * h^4 * r^2 + (-1/1:ℝ) * h^2 * r^2
  | 12 => (-1/3:ℝ) * h^6 * r^2 + (-11/3:ℝ) * h^4 * r^2 + (3/1:ℝ) * h^2 * r^2 + (1/1:ℝ) * r^2
  | 19 => (-16/9:ℝ) * h^6 * r^2 + (-17/1:ℝ) * h^4 * r^2 + (2/1:ℝ) * h^2 * r^2 + (-1/1:ℝ) * r^2
  | 21 => (-2/3:ℝ) * h^7 * r^1 + (-1/3:ℝ) * h^5 * r^3 + (-1/1:ℝ) * h^5 * r^1 + (2/1:ℝ) * h^3 * r^3 + (8/3:ℝ) * h^3 * r^1 + (1/1:ℝ) * h^1 * r^3 + (-1/1:ℝ) * h^1 * r^1
  | _ => 0

noncomputable def tab_hsq_row11 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 11 => (-50/9:ℝ) * h^4 + (4/1:ℝ) * h^2 + (-2/1:ℝ)
  | 19 => (-14/9:ℝ) * h^4 + (-4/1:ℝ) * h^2 + (2/1:ℝ)
  | _ => 0

noncomputable def tab_xbc_row11 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 4 => (4/1:ℝ) * h^2 + (1/1:ℝ) * r^2
  | 21 => (-1/1:ℝ) * r^2
  | _ => 0

noncomputable def tab_ltx_row5 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 21 => (1/1:ℝ)
  | _ => 0

noncomputable def tab_txl_row5 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with

  | _ => 0

noncomputable def tab_comtx_row5 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 21 => (1/1:ℝ)
  | _ => 0

noncomputable def tab_yctx_row11 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 21 => (1/1:ℝ)
  | _ => 0

noncomputable def tab_lbc_row5 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 2 => (4/1:ℝ) * h^2 + (1/1:ℝ) * r^2
  | 21 => (1/1:ℝ) * r^2
  | _ => 0

noncomputable def tab_bcl_row5 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 2 => (4/1:ℝ) * h^2 + (1/1:ℝ) * r^2
  | _ => 0

noncomputable def tab_combc_row5 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 21 => (1/1:ℝ) * r^2
  | _ => 0

noncomputable def tab_ycbc_row11 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 21 => (1/1:ℝ) * r^2
  | _ => 0

noncomputable def tab_bc_row12 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 11 => (-1/1:ℝ) * r^2
  | 19 => (-1/1:ℝ) * r^2
  | _ => 0

noncomputable def tab_bcsq_row11 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 11 => (16/1:ℝ) * h^4 + (8/1:ℝ) * h^2 * r^2 + (2/1:ℝ) * r^4
  | 12 => (-4/1:ℝ) * h^2 * r^2 + (-1/1:ℝ) * r^4
  | 19 => (1/1:ℝ) * r^4
  | _ => 0

noncomputable def tab_nn_row11 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 4 => (-32/3:ℝ) * h^3 * r^1
  | 11 => (16/1:ℝ) * h^4 + (8/1:ℝ) * h^2 * r^2 + (2/1:ℝ) * r^4
  | 12 => (-8/1:ℝ) * h^2 * r^2 + (-2/1:ℝ) * r^4
  | 19 => (32/3:ℝ) * h^4 + (2/1:ℝ) * r^4
  | _ => 0

noncomputable def tab_dd_row11 (h r : ℝ) (j : Fin 24) : ℝ :=
  match j.val with
  | 4 => (1/1:ℝ) * h^7 * r^1 + (1/1:ℝ) * h^5 * r^3 + (7/3:ℝ) * h^5 * r^1 + (10/3:ℝ) * h^3 * r^3 + (-7/3:ℝ) * h^3 * r^1 + (1/1:ℝ) * h^1 * r^3 + (-1/1:ℝ) * h^1 * r^1
  | 11 => (50/9:ℝ) * h^8 + (140/9:ℝ) * h^6 * r^2 + (-86/9:ℝ) * h^6 + (10/1:ℝ) * h^4 * r^4 + (-16/1:ℝ) * h^4 * r^2 + (6/1:ℝ) * h^4 + (-4/1:ℝ) * h^2 * r^4 + (4/1:ℝ) * h^2 * r^2 + (-2/1:ℝ) * h^2 + (-2/1:ℝ) * r^6 + (2/1:ℝ) * r^4
  | 12 => (3/1:ℝ) * h^6 * r^2 + (3/1:ℝ) * h^4 * r^4 + (1/1:ℝ) * h^4 * r^2 + (6/1:ℝ) * h^2 * r^4 + (-3/1:ℝ) * h^2 * r^2 + (2/1:ℝ) * r^6 + (-1/1:ℝ) * r^4 + (-1/1:ℝ) * r^2
  | 19 => (14/9:ℝ) * h^8 + (23/9:ℝ) * h^6 * r^2 + (22/9:ℝ) * h^6 + (1/1:ℝ) * h^4 * r^4 + (3/1:ℝ) * h^4 * r^2 + (-6/1:ℝ) * h^4 + (-2/1:ℝ) * h^2 * r^4 + (-3/1:ℝ) * h^2 * r^2 + (2/1:ℝ) * h^2 + (-2/1:ℝ) * r^6 + (1/1:ℝ) * r^4 + (1/1:ℝ) * r^2
  | 21 => (-7/3:ℝ) * h^7 * r^1 + (-7/3:ℝ) * h^5 * r^3 + (3/1:ℝ) * h^5 * r^1 + (2/3:ℝ) * h^3 * r^3 + (-5/3:ℝ) * h^3 * r^1 + (-1/1:ℝ) * h^1 * r^3 + (1/1:ℝ) * h^1 * r^1
  | _ => 0

noncomputable def cof (h r : ℝ) : Mat24 := fun u v =>
      match u.val, v.val with
      | 9, 7 => h * r - (2 / 3 : ℝ) * h ^ 3 * r + (7 / 3 : ℝ) * h ^ 5 * r
      | 9, 9 => -2 * r ^ 4 + h ^ 2 - 2 * h ^ 2 * r ^ 2 + (2 / 3 : ℝ) * h ^ 4 + 2 * h ^ 4 * r ^ 2 + (1 / 9 : ℝ) * h ^ 6
      | 9, 14 => -r ^ 2 - 2 * r ^ 4 - 4 * h ^ 2 * r ^ 2 - 3 * h ^ 4 * r ^ 2
      | 9, 16 => r ^ 2 + 2 * r ^ 4 + 4 * h ^ 2 * r ^ 2 + 3 * h ^ 4 * r ^ 2
      | 9, 23 => h * r - (2 / 3 : ℝ) * h ^ 3 * r + (7 / 3 : ℝ) * h ^ 5 * r
      | 10, 5 => -h * r - (10 / 3 : ℝ) * h ^ 3 * r - h ^ 5 * r
      | 10, 6 => -h * r + (2 / 3 : ℝ) * h ^ 3 * r - (7 / 3 : ℝ) * h ^ 5 * r
      | 10, 10 => -2 * r ^ 4 + 2 * h ^ 2 - 2 * h ^ 2 * r ^ 2 - 4 * h ^ 4 + 10 * h ^ 4 * r ^ 2 + (50 / 9 : ℝ) * h ^ 6
      | 10, 15 => -r ^ 2 - 2 * r ^ 4 - 4 * h ^ 2 * r ^ 2 - 3 * h ^ 4 * r ^ 2
      | 10, 20 => r ^ 2 + 2 * r ^ 4 + 2 * h ^ 2 - 4 * h ^ 4 - h ^ 4 * r ^ 2 - (14 / 9 : ℝ) * h ^ 6
      | 11, 4 => h * r + (10 / 3 : ℝ) * h ^ 3 * r + h ^ 5 * r
      | 11, 11 => -2 * r ^ 4 + 2 * h ^ 2 - 2 * h ^ 2 * r ^ 2 - 4 * h ^ 4 + 10 * h ^ 4 * r ^ 2 + (50 / 9 : ℝ) * h ^ 6
      | 11, 12 => r ^ 2 + 2 * r ^ 4 + 4 * h ^ 2 * r ^ 2 + 3 * h ^ 4 * r ^ 2
      | 11, 19 => -r ^ 2 - 2 * r ^ 4 - 2 * h ^ 2 + 4 * h ^ 4 + h ^ 4 * r ^ 2 + (14 / 9 : ℝ) * h ^ 6
      | 11, 21 => -h * r + (2 / 3 : ℝ) * h ^ 3 * r - (7 / 3 : ℝ) * h ^ 5 * r
      | _, _ => 0
end ZPN3Rows214
