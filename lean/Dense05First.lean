import Dense05Data
set_option autoImplicit false
open Dense05 KWCPhys363
open scoped Matrix BigOperators
namespace Dense05
set_option maxHeartbeats 800000 in
theorem table_half : Q (1/2) 5 5 = 3743372697818739169545098199511691/170254977514602496000000000000 := by
  simp (config := { decide := true }) [Q, Fin.sum_univ_eight, Fin.coe_ofNat_eq_mod, List.idxOf_cons]
  norm_num [B557.pget, B557.P_g1, B557.pev, B557.dz]
end Dense05
