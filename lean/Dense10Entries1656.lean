import Dense10First657
import Dense10Pairs1656
set_option autoImplicit false
open KWCPhys363 CPhysUnit557Rows10_11Clearing272 CPhysUnit557ModeBlockCompression275
open scoped Matrix BigOperators
namespace CPhysUnit557Dense10Polynomial656

theorem table_10_5 (z : ℝ) : Q z 10 5 =
    B557.pev [0, 0, -1876501251000000, 7396983045318000000, 62174292837984030, 140509385604889888836, 1580053284979000304, 1257564588272956931292, 14206728012845671444, 7036263536911967714044, 66121907740133136624, 27517932225862838824996, 144106178057412715846, 79586404864613619038544, -147665248769412025216, 175274059174278954990000, -2255421797542239556880, 296891929481679243825264, -8684256231607024481600, 382015589330688063915536, -20548413609481668873828, 351717589577720900488888, -33701351561315809760608, 177976329651327390382600, -39640630343844965620232, -71699838284672609617400, -33701351561315809760608, -272472830262279099511112, -20548413609481668873828, -338204125869311936084464, -8684256231607024481600, -279283842678320756174736, -2255421797542239556880, -170431404121721045010000, -147665248769412025216, -78861932479386380961456, 144106178057412715846, -27557693054137161175004, 66121907740133136624, -7085691663088032285956, 14206728012845671444, -1269522131727043068708, 1580053284979000304, -141929718395110111164, 62174292837984030, -7468232954682000000, -1876501251000000, 0, 0] z / 9677875000000000 := by
  rw [Q_sum_local]
  norm_num [Fin.coe_ofNat_eq_mod, B557.pget, B557.P_g1, B557.dz, List.idxOf_cons]

set_option maxHeartbeats 800000 in
theorem dense_10_5 (z : ℝ) : Q z 10 5 = Pclear z 10 5 := by
  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) 10 5 = (32/3 : ℝ) * ((b z) * (2*z)^3) := by
    change ZPN209.litN (2*z) (b z) 10 5 = _
    norm_num [N_row_10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hm : (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) 10 5 = (0 : ℝ) := by
    change (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (10 : Fin 24)) (Fin.castAdd 24 (5 : Fin 24)) = _
    norm_num [mode_square_rr, gg_10, G_row_10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hl : Λ 10 5 = (0 : ℝ) := by
    norm_num [lam_10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hx : rho (Complex.I • ((1 - Complex.I • Gc) *
      CPhysOutputHermitianSymmetries134.lift L)) 10 5 = (0 : ℝ) := by
    change ((Complex.I • ((1 - Complex.I • Gc) *
      CPhysOutputHermitianSymmetries134.lift L)) 10 5).re = _
    rw [complex_extra]
    have hgl : (G * L) 10 5 = (0 : ℝ) := by
      simpa [Fin.ext_iff, Fin.coe_ofNat_eq_mod] using GL_row_10 (5 : Fin 24)
    have hL : L 10 5 = (0 : ℝ) := by
      simpa [Fin.ext_iff, Fin.coe_ofNat_eq_mod] using L_row_10 (5 : Fin 24)
    norm_num [hgl, hL]
  have hll : rho (CPhysOutputHermitianSymmetries134.lift L *
      CPhysOutputHermitianSymmetries134.lift L) 10 5 = (0 : ℝ) := by
    rw [← CPhysOutputHermitianSymmetries134.lift_mul]
    change (L * L) 10 5 = _
    simpa [Fin.ext_iff, Fin.coe_ofNat_eq_mod] using LL_row_10 (5 : Fin 24)
  have hla : (Λ * A48 z) 10 5 + (A48 z * Λ) 10 5 = (3 / 2 : ℝ) * A48 z 10 5 + (-1 / 2 : ℝ) * A48 z 35 5 + (-1 / 2 : ℝ) * A48 z 43 5 + (-1 / 2 : ℝ) * A48 z 20 5 + A48 z 10 1 * Λ 1 5 + A48 z 10 5 * Λ 5 5 + A48 z 10 10 * Λ 10 5 + A48 z 10 15 * Λ 15 5 + A48 z 10 20 * Λ 20 5 + A48 z 10 26 * Λ 26 5 + A48 z 10 28 * Λ 28 5 + A48 z 10 35 * Λ 35 5 + A48 z 10 36 * Λ 36 5 + A48 z 10 43 * Λ 43 5 := lambda_owned_10 z 5
  have hjcol (t : Fin 48) : Λ t 5 = Λ 5 t := lambda_symm t 5
  rw [table_10_5]
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hn, hm, hl, hx, hll, square_owned_10, hla]
  simp only [hjcol, lam_5]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  simp only [pairA_1_1, pairA_1_5, pairA_1_10, pairA_1_15, pairA_1_20, pairA_1_26, pairA_1_28, pairA_1_35, pairA_1_36, pairA_1_43, pairA_5_1, pairA_5_5, pairA_5_10, pairA_5_15, pairA_5_20, pairA_5_26, pairA_5_28, pairA_5_35, pairA_5_36, pairA_5_43, pairA_10_1, pairA_10_5, pairA_10_10, pairA_10_15, pairA_10_20, pairA_10_26, pairA_10_28, pairA_10_35, pairA_10_36, pairA_10_43, pairA_15_1, pairA_15_5, pairA_15_10, pairA_15_15, pairA_15_20, pairA_15_26, pairA_15_28, pairA_15_35, pairA_15_36, pairA_15_43, pairA_20_1, pairA_20_5, pairA_20_10, pairA_20_15, pairA_20_20, pairA_20_26, pairA_20_28, pairA_20_35, pairA_20_36, pairA_20_43, pairA_26_1, pairA_26_5, pairA_26_10, pairA_26_15, pairA_26_20, pairA_26_26, pairA_26_28, pairA_26_35, pairA_26_36, pairA_26_43, pairA_28_1, pairA_28_5, pairA_28_10, pairA_28_15, pairA_28_20, pairA_28_26, pairA_28_28, pairA_28_35, pairA_28_36, pairA_28_43, pairA_35_1, pairA_35_5, pairA_35_10, pairA_35_15, pairA_35_20, pairA_35_26, pairA_35_28, pairA_35_35, pairA_35_36, pairA_35_43, pairA_36_1, pairA_36_5, pairA_36_10, pairA_36_15, pairA_36_20, pairA_36_26, pairA_36_28, pairA_36_35, pairA_36_36, pairA_36_43, pairA_43_1, pairA_43_5, pairA_43_10, pairA_43_15, pairA_43_20, pairA_43_26, pairA_43_28, pairA_43_35, pairA_43_36, pairA_43_43, pairB_10_5]
  norm_num [B557.pev]
  simp only [d, b, k, e, α, δ]
  ring

theorem table_10_15 (z : ℝ) : Q z 10 15 =
    B557.pev [174201750000000000, 0, 5569324713252000000, -215994840246000000, 70855878661900847670, -4047136353213110100, 516976369666748365952, -29811930159150592716, 2483997888310879417988, -75605898610516082540, 8332933168341173141248, 404698041642426141516, 19616549779255824087934, 4745379723972842211696, 29808630483464140744320, 23681211687276343168912, 15522314002197928943152, 77328578904250672048592, -57300214434672830679424, 181923714893499186685872, -197910174204829712869300, 318942056840535714701416, -351416398794053007288704, 421628194885988116827352, -419674830712455729421672, 421628194885988116827352, -351416398794053007288704, 318942056840535714701416, -197910174204829712869300, 181923714893499186685872, -57300214434672830679424, 77328578904250672048592, 15522314002197928943152, 23681211687276343168912, 29808630483464140744320, 4745379723972842211696, 19616549779255824087934, 404698041642426141516, 8332933168341173141248, -75605898610516082540, 2483997888310879417988, -29811930159150592716, 516976369666748365952, -4047136353213110100, 70855878661900847670, -215994840246000000, 5569324713252000000, 0, 174201750000000000] z / 9677875000000000 := by
  rw [Q_sum_local]
  norm_num [Fin.coe_ofNat_eq_mod, B557.pget, B557.P_g1, B557.dz, List.idxOf_cons]

set_option maxHeartbeats 800000 in
theorem dense_10_15 (z : ℝ) : Q z 10 15 = Pclear z 10 15 := by
  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) 10 15 = 2 * (b z)^4 + 8 * ((b z)^2 * (2*z)^2) := by
    change ZPN209.litN (2*z) (b z) 10 15 = _
    norm_num [N_row_10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hm : (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) 10 15 = (0 : ℝ) := by
    change (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (10 : Fin 24)) (Fin.castAdd 24 (15 : Fin 24)) = _
    norm_num [mode_square_rr, gg_10, G_row_10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hl : Λ 10 15 = (0 : ℝ) := by
    norm_num [lam_10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hx : rho (Complex.I • ((1 - Complex.I • Gc) *
      CPhysOutputHermitianSymmetries134.lift L)) 10 15 = (0 : ℝ) := by
    change ((Complex.I • ((1 - Complex.I • Gc) *
      CPhysOutputHermitianSymmetries134.lift L)) 10 15).re = _
    rw [complex_extra]
    have hgl : (G * L) 10 15 = (0 : ℝ) := by
      simpa [Fin.ext_iff, Fin.coe_ofNat_eq_mod] using GL_row_10 (15 : Fin 24)
    have hL : L 10 15 = (0 : ℝ) := by
      simpa [Fin.ext_iff, Fin.coe_ofNat_eq_mod] using L_row_10 (15 : Fin 24)
    norm_num [hgl, hL]
  have hll : rho (CPhysOutputHermitianSymmetries134.lift L *
      CPhysOutputHermitianSymmetries134.lift L) 10 15 = (0 : ℝ) := by
    rw [← CPhysOutputHermitianSymmetries134.lift_mul]
    change (L * L) 10 15 = _
    simpa [Fin.ext_iff, Fin.coe_ofNat_eq_mod] using LL_row_10 (15 : Fin 24)
  have hla : (Λ * A48 z) 10 15 + (A48 z * Λ) 10 15 = (3 / 2 : ℝ) * A48 z 10 15 + (-1 / 2 : ℝ) * A48 z 35 15 + (-1 / 2 : ℝ) * A48 z 43 15 + (-1 / 2 : ℝ) * A48 z 20 15 + A48 z 10 1 * Λ 1 15 + A48 z 10 5 * Λ 5 15 + A48 z 10 10 * Λ 10 15 + A48 z 10 15 * Λ 15 15 + A48 z 10 20 * Λ 20 15 + A48 z 10 26 * Λ 26 15 + A48 z 10 28 * Λ 28 15 + A48 z 10 35 * Λ 35 15 + A48 z 10 36 * Λ 36 15 + A48 z 10 43 * Λ 43 15 := lambda_owned_10 z 15
  have hjcol (t : Fin 48) : Λ t 15 = Λ 15 t := lambda_symm t 15
  rw [table_10_15]
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hn, hm, hl, hx, hll, square_owned_10, hla]
  simp only [hjcol, lam_15]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  simp only [pairA_1_1, pairA_1_5, pairA_1_10, pairA_1_15, pairA_1_20, pairA_1_26, pairA_1_28, pairA_1_35, pairA_1_36, pairA_1_43, pairA_5_1, pairA_5_5, pairA_5_10, pairA_5_15, pairA_5_20, pairA_5_26, pairA_5_28, pairA_5_35, pairA_5_36, pairA_5_43, pairA_10_1, pairA_10_5, pairA_10_10, pairA_10_15, pairA_10_20, pairA_10_26, pairA_10_28, pairA_10_35, pairA_10_36, pairA_10_43, pairA_15_1, pairA_15_5, pairA_15_10, pairA_15_15, pairA_15_20, pairA_15_26, pairA_15_28, pairA_15_35, pairA_15_36, pairA_15_43, pairA_20_1, pairA_20_5, pairA_20_10, pairA_20_15, pairA_20_20, pairA_20_26, pairA_20_28, pairA_20_35, pairA_20_36, pairA_20_43, pairA_26_1, pairA_26_5, pairA_26_10, pairA_26_15, pairA_26_20, pairA_26_26, pairA_26_28, pairA_26_35, pairA_26_36, pairA_26_43, pairA_28_1, pairA_28_5, pairA_28_10, pairA_28_15, pairA_28_20, pairA_28_26, pairA_28_28, pairA_28_35, pairA_28_36, pairA_28_43, pairA_35_1, pairA_35_5, pairA_35_10, pairA_35_15, pairA_35_20, pairA_35_26, pairA_35_28, pairA_35_35, pairA_35_36, pairA_35_43, pairA_36_1, pairA_36_5, pairA_36_10, pairA_36_15, pairA_36_20, pairA_36_26, pairA_36_28, pairA_36_35, pairA_36_36, pairA_36_43, pairA_43_1, pairA_43_5, pairA_43_10, pairA_43_15, pairA_43_20, pairA_43_26, pairA_43_28, pairA_43_35, pairA_43_36, pairA_43_43, pairB_10_15]
  norm_num [B557.pev]
  simp only [d, b, k, e, α, δ]
  ring

theorem table_10_20 (z : ℝ) : Q z 10 20 =
    B557.pev [-174201750000000000, 0, -2439371494746000000, -101632088178000000, -28064945513266939158, -1907220578126640624, -318546606621729398432, -14093935090992432912, -2692649827543428804996, -36156334311278267024, -15981912383045415069728, 188070874490463381392, -69045079870514348595934, 2230845896665139896000, -226137971131455414598784, 11168998726081914172608, -579018194342335570593328, 36539360600856218429376, -1183727893429071566883328, 86069315660895104457024, -1958474920908502447353356, 151014633384574969194208, -2642782279652357069908032, 199715818005095997809952, -2919385110884114279709848, 199715818005095997809952, -2642782279652357069908032, 151014633384574969194208, -1958474920908502447353356, 86069315660895104457024, -1183727893429071566883328, 36539360600856218429376, -579018194342335570593328, 11168998726081914172608, -226137971131455414598784, 2230845896665139896000, -69045079870514348595934, 188070874490463381392, -15981912383045415069728, -36156334311278267024, -2692649827543428804996, -14093935090992432912, -318546606621729398432, -1907220578126640624, -28064945513266939158, -101632088178000000, -2439371494746000000, 0, -174201750000000000] z / 9677875000000000 := by
  rw [Q_sum_local]
  norm_num [Fin.coe_ofNat_eq_mod, B557.pget, B557.P_g1, B557.dz, List.idxOf_cons]

set_option maxHeartbeats 800000 in
theorem dense_10_20 (z : ℝ) : Q z 10 20 = Pclear z 10 20 := by
  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) 10 20 = -2 * (b z)^4 + (-32/3 : ℝ) * (2*z)^4 := by
    change ZPN209.litN (2*z) (b z) 10 20 = _
    norm_num [N_row_10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hm : (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) 10 20 = (-2 : ℝ) := by
    change (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (10 : Fin 24)) (Fin.castAdd 24 (20 : Fin 24)) = _
    norm_num [mode_square_rr, gg_10, G_row_10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hl : Λ 10 20 = (-1 / 2 : ℝ) := by
    norm_num [lam_10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hx : rho (Complex.I • ((1 - Complex.I • Gc) *
      CPhysOutputHermitianSymmetries134.lift L)) 10 20 = (1 : ℝ) := by
    change ((Complex.I • ((1 - Complex.I • Gc) *
      CPhysOutputHermitianSymmetries134.lift L)) 10 20).re = _
    rw [complex_extra]
    have hgl : (G * L) 10 20 = (1 : ℝ) := by
      simpa [Fin.ext_iff, Fin.coe_ofNat_eq_mod] using GL_row_10 (20 : Fin 24)
    have hL : L 10 20 = (0 : ℝ) := by
      simpa [Fin.ext_iff, Fin.coe_ofNat_eq_mod] using L_row_10 (20 : Fin 24)
    norm_num [hgl, hL]
  have hll : rho (CPhysOutputHermitianSymmetries134.lift L *
      CPhysOutputHermitianSymmetries134.lift L) 10 20 = (0 : ℝ) := by
    rw [← CPhysOutputHermitianSymmetries134.lift_mul]
    change (L * L) 10 20 = _
    simpa [Fin.ext_iff, Fin.coe_ofNat_eq_mod] using LL_row_10 (20 : Fin 24)
  have hla : (Λ * A48 z) 10 20 + (A48 z * Λ) 10 20 = (3 / 2 : ℝ) * A48 z 10 20 + (-1 / 2 : ℝ) * A48 z 35 20 + (-1 / 2 : ℝ) * A48 z 43 20 + (-1 / 2 : ℝ) * A48 z 20 20 + A48 z 10 1 * Λ 1 20 + A48 z 10 5 * Λ 5 20 + A48 z 10 10 * Λ 10 20 + A48 z 10 15 * Λ 15 20 + A48 z 10 20 * Λ 20 20 + A48 z 10 26 * Λ 26 20 + A48 z 10 28 * Λ 28 20 + A48 z 10 35 * Λ 35 20 + A48 z 10 36 * Λ 36 20 + A48 z 10 43 * Λ 43 20 := lambda_owned_10 z 20
  have hjcol (t : Fin 48) : Λ t 20 = Λ 20 t := lambda_symm t 20
  rw [table_10_20]
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hn, hm, hl, hx, hll, square_owned_10, hla]
  simp only [hjcol, lam_20]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  simp only [pairA_1_1, pairA_1_5, pairA_1_10, pairA_1_15, pairA_1_20, pairA_1_26, pairA_1_28, pairA_1_35, pairA_1_36, pairA_1_43, pairA_5_1, pairA_5_5, pairA_5_10, pairA_5_15, pairA_5_20, pairA_5_26, pairA_5_28, pairA_5_35, pairA_5_36, pairA_5_43, pairA_10_1, pairA_10_5, pairA_10_10, pairA_10_15, pairA_10_20, pairA_10_26, pairA_10_28, pairA_10_35, pairA_10_36, pairA_10_43, pairA_15_1, pairA_15_5, pairA_15_10, pairA_15_15, pairA_15_20, pairA_15_26, pairA_15_28, pairA_15_35, pairA_15_36, pairA_15_43, pairA_20_1, pairA_20_5, pairA_20_10, pairA_20_15, pairA_20_20, pairA_20_26, pairA_20_28, pairA_20_35, pairA_20_36, pairA_20_43, pairA_26_1, pairA_26_5, pairA_26_10, pairA_26_15, pairA_26_20, pairA_26_26, pairA_26_28, pairA_26_35, pairA_26_36, pairA_26_43, pairA_28_1, pairA_28_5, pairA_28_10, pairA_28_15, pairA_28_20, pairA_28_26, pairA_28_28, pairA_28_35, pairA_28_36, pairA_28_43, pairA_35_1, pairA_35_5, pairA_35_10, pairA_35_15, pairA_35_20, pairA_35_26, pairA_35_28, pairA_35_35, pairA_35_36, pairA_35_43, pairA_36_1, pairA_36_5, pairA_36_10, pairA_36_15, pairA_36_20, pairA_36_26, pairA_36_28, pairA_36_35, pairA_36_36, pairA_36_43, pairA_43_1, pairA_43_5, pairA_43_10, pairA_43_15, pairA_43_20, pairA_43_26, pairA_43_28, pairA_43_35, pairA_43_36, pairA_43_43, pairB_10_20]
  norm_num [B557.pev]
  simp only [d, b, k, e, α, δ]
  ring

theorem table_10_26 (z : ℝ) : Q z 10 26 =
    B557.pev [0, 0, -1876501251000000, -35624954682000000, 62174292837984030, -710166395110111164, 1580053284979000304, -5978771727043068708, 14206728012845671444, -24714063088032285956, 66121907740133136624, -19880414137161175004, 144106178057412715846, 362236192613619038544, -147665248769412025216, 2421327526278954990000, -2255421797542239556880, 8804043401679243825264, -8684256231607024481600, 21905731730688063915536, -20548413609481668873828, 39622379657720900488888, -33701351561315809760608, 53138245683327390382600, -39640630343844965620232, 53138245683327390382600, -33701351561315809760608, 39622379657720900488888, -20548413609481668873828, 21905731730688063915536, -8684256231607024481600, 8804043401679243825264, -2255421797542239556880, 2421327526278954990000, -147665248769412025216, 362236192613619038544, 144106178057412715846, -19880414137161175004, 66121907740133136624, -24714063088032285956, 14206728012845671444, -5978771727043068708, 1580053284979000304, -710166395110111164, 62174292837984030, -35624954682000000, -1876501251000000, 0, 0] z / 9677875000000000 := by
  rw [Q_sum_local]
  norm_num [Fin.coe_ofNat_eq_mod, B557.pget, B557.P_g1, B557.dz, List.idxOf_cons]

set_option maxHeartbeats 800000 in
theorem dense_10_26 (z : ℝ) : Q z 10 26 = Pclear z 10 26 := by
  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) 10 26 = 0 := by
    change -((ZPN209.litN (2*z) (b z) 10 2 : ℝ) : ℂ).im = 0
    simp
  have hm : (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) 10 26 = (0 : ℝ) := by
    change (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (10 : Fin 24)) (Fin.natAdd 24 (2 : Fin 24)) = _
    rw [mode_square_ri]
    norm_num [gg_10, G_row_10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hl : Λ 10 26 = (0 : ℝ) := by
    norm_num [lam_10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hx : rho (Complex.I • ((1 - Complex.I • Gc) *
      CPhysOutputHermitianSymmetries134.lift L)) 10 26 = (0 : ℝ) := by
    change -((Complex.I • ((1 - Complex.I • Gc) *
      CPhysOutputHermitianSymmetries134.lift L)) 10 2).im = _
    rw [complex_extra]
    have hgl : (G * L) 10 2 = (0 : ℝ) := by
      simpa [Fin.ext_iff, Fin.coe_ofNat_eq_mod] using GL_row_10 (2 : Fin 24)
    have hL : L 10 2 = (0 : ℝ) := by
      simpa [Fin.ext_iff, Fin.coe_ofNat_eq_mod] using L_row_10 (2 : Fin 24)
    norm_num [hgl, hL]
  have hll : rho (CPhysOutputHermitianSymmetries134.lift L *
      CPhysOutputHermitianSymmetries134.lift L) 10 26 = (0 : ℝ) := by
    rw [← CPhysOutputHermitianSymmetries134.lift_mul]
    change -(((L * L) 10 2 : ℝ) : ℂ).im = 0
    simp
  have hla : (Λ * A48 z) 10 26 + (A48 z * Λ) 10 26 = (3 / 2 : ℝ) * A48 z 10 26 + (-1 / 2 : ℝ) * A48 z 35 26 + (-1 / 2 : ℝ) * A48 z 43 26 + (-1 / 2 : ℝ) * A48 z 20 26 + A48 z 10 1 * Λ 1 26 + A48 z 10 5 * Λ 5 26 + A48 z 10 10 * Λ 10 26 + A48 z 10 15 * Λ 15 26 + A48 z 10 20 * Λ 20 26 + A48 z 10 26 * Λ 26 26 + A48 z 10 28 * Λ 28 26 + A48 z 10 35 * Λ 35 26 + A48 z 10 36 * Λ 36 26 + A48 z 10 43 * Λ 43 26 := lambda_owned_10 z 26
  have hjcol (t : Fin 48) : Λ t 26 = Λ 26 t := lambda_symm t 26
  rw [table_10_26]
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hn, hm, hl, hx, hll, square_owned_10, hla]
  simp only [hjcol, lam_26]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  simp only [pairA_1_1, pairA_1_5, pairA_1_10, pairA_1_15, pairA_1_20, pairA_1_26, pairA_1_28, pairA_1_35, pairA_1_36, pairA_1_43, pairA_5_1, pairA_5_5, pairA_5_10, pairA_5_15, pairA_5_20, pairA_5_26, pairA_5_28, pairA_5_35, pairA_5_36, pairA_5_43, pairA_10_1, pairA_10_5, pairA_10_10, pairA_10_15, pairA_10_20, pairA_10_26, pairA_10_28, pairA_10_35, pairA_10_36, pairA_10_43, pairA_15_1, pairA_15_5, pairA_15_10, pairA_15_15, pairA_15_20, pairA_15_26, pairA_15_28, pairA_15_35, pairA_15_36, pairA_15_43, pairA_20_1, pairA_20_5, pairA_20_10, pairA_20_15, pairA_20_20, pairA_20_26, pairA_20_28, pairA_20_35, pairA_20_36, pairA_20_43, pairA_26_1, pairA_26_5, pairA_26_10, pairA_26_15, pairA_26_20, pairA_26_26, pairA_26_28, pairA_26_35, pairA_26_36, pairA_26_43, pairA_28_1, pairA_28_5, pairA_28_10, pairA_28_15, pairA_28_20, pairA_28_26, pairA_28_28, pairA_28_35, pairA_28_36, pairA_28_43, pairA_35_1, pairA_35_5, pairA_35_10, pairA_35_15, pairA_35_20, pairA_35_26, pairA_35_28, pairA_35_35, pairA_35_36, pairA_35_43, pairA_36_1, pairA_36_5, pairA_36_10, pairA_36_15, pairA_36_20, pairA_36_26, pairA_36_28, pairA_36_35, pairA_36_36, pairA_36_43, pairA_43_1, pairA_43_5, pairA_43_10, pairA_43_15, pairA_43_20, pairA_43_26, pairA_43_28, pairA_43_35, pairA_43_36, pairA_43_43, pairB_10_26]
  norm_num [B557.pev]
  simp only [d, b, k, e, α, δ]
  ring

theorem table_10_28 (z : ℝ) : Q z 10 28 =
    B557.pev [0, 0, 1876501251000000, 35624954682000000, -62174292837984030, 710166395110111164, -1580053284979000304, 5978771727043068708, -14206728012845671444, 24714063088032285956, -66121907740133136624, 19880414137161175004, -144106178057412715846, -362236192613619038544, 147665248769412025216, -2421327526278954990000, 2255421797542239556880, -8804043401679243825264, 8684256231607024481600, -21905731730688063915536, 20548413609481668873828, -39622379657720900488888, 33701351561315809760608, -53138245683327390382600, 39640630343844965620232, -53138245683327390382600, 33701351561315809760608, -39622379657720900488888, 20548413609481668873828, -21905731730688063915536, 8684256231607024481600, -8804043401679243825264, 2255421797542239556880, -2421327526278954990000, 147665248769412025216, -362236192613619038544, -144106178057412715846, 19880414137161175004, -66121907740133136624, 24714063088032285956, -14206728012845671444, 5978771727043068708, -1580053284979000304, 710166395110111164, -62174292837984030, 35624954682000000, 1876501251000000, 0, 0] z / 9677875000000000 := by
  rw [Q_sum_local]
  norm_num [Fin.coe_ofNat_eq_mod, B557.pget, B557.P_g1, B557.dz, List.idxOf_cons]

set_option maxHeartbeats 800000 in
theorem dense_10_28 (z : ℝ) : Q z 10 28 = Pclear z 10 28 := by
  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) 10 28 = 0 := by
    change -((ZPN209.litN (2*z) (b z) 10 4 : ℝ) : ℂ).im = 0
    simp
  have hm : (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) 10 28 = (0 : ℝ) := by
    change (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (10 : Fin 24)) (Fin.natAdd 24 (4 : Fin 24)) = _
    rw [mode_square_ri]
    norm_num [gg_10, G_row_10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hl : Λ 10 28 = (0 : ℝ) := by
    norm_num [lam_10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hx : rho (Complex.I • ((1 - Complex.I • Gc) *
      CPhysOutputHermitianSymmetries134.lift L)) 10 28 = (0 : ℝ) := by
    change -((Complex.I • ((1 - Complex.I • Gc) *
      CPhysOutputHermitianSymmetries134.lift L)) 10 4).im = _
    rw [complex_extra]
    have hgl : (G * L) 10 4 = (0 : ℝ) := by
      simpa [Fin.ext_iff, Fin.coe_ofNat_eq_mod] using GL_row_10 (4 : Fin 24)
    have hL : L 10 4 = (0 : ℝ) := by
      simpa [Fin.ext_iff, Fin.coe_ofNat_eq_mod] using L_row_10 (4 : Fin 24)
    norm_num [hgl, hL]
  have hll : rho (CPhysOutputHermitianSymmetries134.lift L *
      CPhysOutputHermitianSymmetries134.lift L) 10 28 = (0 : ℝ) := by
    rw [← CPhysOutputHermitianSymmetries134.lift_mul]
    change -(((L * L) 10 4 : ℝ) : ℂ).im = 0
    simp
  have hla : (Λ * A48 z) 10 28 + (A48 z * Λ) 10 28 = (3 / 2 : ℝ) * A48 z 10 28 + (-1 / 2 : ℝ) * A48 z 35 28 + (-1 / 2 : ℝ) * A48 z 43 28 + (-1 / 2 : ℝ) * A48 z 20 28 + A48 z 10 1 * Λ 1 28 + A48 z 10 5 * Λ 5 28 + A48 z 10 10 * Λ 10 28 + A48 z 10 15 * Λ 15 28 + A48 z 10 20 * Λ 20 28 + A48 z 10 26 * Λ 26 28 + A48 z 10 28 * Λ 28 28 + A48 z 10 35 * Λ 35 28 + A48 z 10 36 * Λ 36 28 + A48 z 10 43 * Λ 43 28 := lambda_owned_10 z 28
  have hjcol (t : Fin 48) : Λ t 28 = Λ 28 t := lambda_symm t 28
  rw [table_10_28]
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hn, hm, hl, hx, hll, square_owned_10, hla]
  simp only [hjcol, lam_28]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  simp only [pairA_1_1, pairA_1_5, pairA_1_10, pairA_1_15, pairA_1_20, pairA_1_26, pairA_1_28, pairA_1_35, pairA_1_36, pairA_1_43, pairA_5_1, pairA_5_5, pairA_5_10, pairA_5_15, pairA_5_20, pairA_5_26, pairA_5_28, pairA_5_35, pairA_5_36, pairA_5_43, pairA_10_1, pairA_10_5, pairA_10_10, pairA_10_15, pairA_10_20, pairA_10_26, pairA_10_28, pairA_10_35, pairA_10_36, pairA_10_43, pairA_15_1, pairA_15_5, pairA_15_10, pairA_15_15, pairA_15_20, pairA_15_26, pairA_15_28, pairA_15_35, pairA_15_36, pairA_15_43, pairA_20_1, pairA_20_5, pairA_20_10, pairA_20_15, pairA_20_20, pairA_20_26, pairA_20_28, pairA_20_35, pairA_20_36, pairA_20_43, pairA_26_1, pairA_26_5, pairA_26_10, pairA_26_15, pairA_26_20, pairA_26_26, pairA_26_28, pairA_26_35, pairA_26_36, pairA_26_43, pairA_28_1, pairA_28_5, pairA_28_10, pairA_28_15, pairA_28_20, pairA_28_26, pairA_28_28, pairA_28_35, pairA_28_36, pairA_28_43, pairA_35_1, pairA_35_5, pairA_35_10, pairA_35_15, pairA_35_20, pairA_35_26, pairA_35_28, pairA_35_35, pairA_35_36, pairA_35_43, pairA_36_1, pairA_36_5, pairA_36_10, pairA_36_15, pairA_36_20, pairA_36_26, pairA_36_28, pairA_36_35, pairA_36_36, pairA_36_43, pairA_43_1, pairA_43_5, pairA_43_10, pairA_43_15, pairA_43_20, pairA_43_26, pairA_43_28, pairA_43_35, pairA_43_36, pairA_43_43, pairB_10_28]
  norm_num [B557.pev]
  simp only [d, b, k, e, α, δ]
  ring

theorem table_10_35 (z : ℝ) : Q z 10 35 =
    B557.pev [0, 0, 352703494746000000, 101632088178000000, 6556502513266939158, 1907220578126640624, 55995066621729398432, 14093935090992432912, 294724896043428804996, 36156334311278267024, 1098279995045415069728, -188070874490463381392, 3238790671514348595934, -2230845896665139896000, 8410063039455414598784, -11168998726081914172608, 20419751868085570593328, -36539360600856218429376, 45061238269071566883328, -86069315660895104457024, 83960325462502447353356, -151014633384574969194208, 124494029468357069908032, -199715818005095997809952, 142400812211114279709848, -199715818005095997809952, 124494029468357069908032, -151014633384574969194208, 83960325462502447353356, -86069315660895104457024, 45061238269071566883328, -36539360600856218429376, 20419751868085570593328, -11168998726081914172608, 8410063039455414598784, -2230845896665139896000, 3238790671514348595934, -188070874490463381392, 1098279995045415069728, 36156334311278267024, 294724896043428804996, 14093935090992432912, 55995066621729398432, 1907220578126640624, 6556502513266939158, 101632088178000000, 352703494746000000, 0, 0] z / 9677875000000000 := by
  rw [Q_sum_local]
  norm_num [Fin.coe_ofNat_eq_mod, B557.pget, B557.P_g1, B557.dz, List.idxOf_cons]

set_option maxHeartbeats 800000 in
theorem dense_10_35 (z : ℝ) : Q z 10 35 = Pclear z 10 35 := by
  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) 10 35 = 0 := by
    change -((ZPN209.litN (2*z) (b z) 10 11 : ℝ) : ℂ).im = 0
    simp
  have hm : (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) 10 35 = (-2 : ℝ) := by
    change (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (10 : Fin 24)) (Fin.natAdd 24 (11 : Fin 24)) = _
    rw [mode_square_ri]
    norm_num [gg_10, G_row_10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hl : Λ 10 35 = (-1 / 2 : ℝ) := by
    norm_num [lam_10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hx : rho (Complex.I • ((1 - Complex.I • Gc) *
      CPhysOutputHermitianSymmetries134.lift L)) 10 35 = (1 : ℝ) := by
    change -((Complex.I • ((1 - Complex.I • Gc) *
      CPhysOutputHermitianSymmetries134.lift L)) 10 11).im = _
    rw [complex_extra]
    have hgl : (G * L) 10 11 = (0 : ℝ) := by
      simpa [Fin.ext_iff, Fin.coe_ofNat_eq_mod] using GL_row_10 (11 : Fin 24)
    have hL : L 10 11 = (-1 : ℝ) := by
      simpa [Fin.ext_iff, Fin.coe_ofNat_eq_mod] using L_row_10 (11 : Fin 24)
    norm_num [hgl, hL]
  have hll : rho (CPhysOutputHermitianSymmetries134.lift L *
      CPhysOutputHermitianSymmetries134.lift L) 10 35 = (0 : ℝ) := by
    rw [← CPhysOutputHermitianSymmetries134.lift_mul]
    change -(((L * L) 10 11 : ℝ) : ℂ).im = 0
    simp
  have hla : (Λ * A48 z) 10 35 + (A48 z * Λ) 10 35 = (3 / 2 : ℝ) * A48 z 10 35 + (-1 / 2 : ℝ) * A48 z 35 35 + (-1 / 2 : ℝ) * A48 z 43 35 + (-1 / 2 : ℝ) * A48 z 20 35 + A48 z 10 1 * Λ 1 35 + A48 z 10 5 * Λ 5 35 + A48 z 10 10 * Λ 10 35 + A48 z 10 15 * Λ 15 35 + A48 z 10 20 * Λ 20 35 + A48 z 10 26 * Λ 26 35 + A48 z 10 28 * Λ 28 35 + A48 z 10 35 * Λ 35 35 + A48 z 10 36 * Λ 36 35 + A48 z 10 43 * Λ 43 35 := lambda_owned_10 z 35
  have hjcol (t : Fin 48) : Λ t 35 = Λ 35 t := lambda_symm t 35
  rw [table_10_35]
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hn, hm, hl, hx, hll, square_owned_10, hla]
  simp only [hjcol, lam_35]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  simp only [pairA_1_1, pairA_1_5, pairA_1_10, pairA_1_15, pairA_1_20, pairA_1_26, pairA_1_28, pairA_1_35, pairA_1_36, pairA_1_43, pairA_5_1, pairA_5_5, pairA_5_10, pairA_5_15, pairA_5_20, pairA_5_26, pairA_5_28, pairA_5_35, pairA_5_36, pairA_5_43, pairA_10_1, pairA_10_5, pairA_10_10, pairA_10_15, pairA_10_20, pairA_10_26, pairA_10_28, pairA_10_35, pairA_10_36, pairA_10_43, pairA_15_1, pairA_15_5, pairA_15_10, pairA_15_15, pairA_15_20, pairA_15_26, pairA_15_28, pairA_15_35, pairA_15_36, pairA_15_43, pairA_20_1, pairA_20_5, pairA_20_10, pairA_20_15, pairA_20_20, pairA_20_26, pairA_20_28, pairA_20_35, pairA_20_36, pairA_20_43, pairA_26_1, pairA_26_5, pairA_26_10, pairA_26_15, pairA_26_20, pairA_26_26, pairA_26_28, pairA_26_35, pairA_26_36, pairA_26_43, pairA_28_1, pairA_28_5, pairA_28_10, pairA_28_15, pairA_28_20, pairA_28_26, pairA_28_28, pairA_28_35, pairA_28_36, pairA_28_43, pairA_35_1, pairA_35_5, pairA_35_10, pairA_35_15, pairA_35_20, pairA_35_26, pairA_35_28, pairA_35_35, pairA_35_36, pairA_35_43, pairA_36_1, pairA_36_5, pairA_36_10, pairA_36_15, pairA_36_20, pairA_36_26, pairA_36_28, pairA_36_35, pairA_36_36, pairA_36_43, pairA_43_1, pairA_43_5, pairA_43_10, pairA_43_15, pairA_43_20, pairA_43_26, pairA_43_28, pairA_43_35, pairA_43_36, pairA_43_43, pairB_10_35]
  norm_num [B557.pev]
  simp only [d, b, k, e, α, δ]
  ring

theorem table_10_36 (z : ℝ) : Q z 10 36 =
    B557.pev [0, 0, 5131286748000000, 215994840246000000, -478371661900847670, 4047136353213110100, -9700873666748365952, 29811930159150592716, -75484492810879417988, 75605898610516082540, -266695336341173141248, -404698041642426141516, 17381059744175912066, -4745379723972842211696, 4825464644535859255680, -23681211687276343168912, 26171655448052071056848, -77328578904250672048592, 82507904466672830679424, -181923714893499186685872, 179454544002829712869300, -318942056840535714701416, 282995525850053007288704, -421628194885988116827352, 328972160329455729421672, -421628194885988116827352, 282995525850053007288704, -318942056840535714701416, 179454544002829712869300, -181923714893499186685872, 82507904466672830679424, -77328578904250672048592, 26171655448052071056848, -23681211687276343168912, 4825464644535859255680, -4745379723972842211696, 17381059744175912066, -404698041642426141516, -266695336341173141248, 75605898610516082540, -75484492810879417988, 29811930159150592716, -9700873666748365952, 4047136353213110100, -478371661900847670, 215994840246000000, 5131286748000000, 0, 0] z / 9677875000000000 := by
  rw [Q_sum_local]
  norm_num [Fin.coe_ofNat_eq_mod, B557.pget, B557.P_g1, B557.dz, List.idxOf_cons]

set_option maxHeartbeats 800000 in
theorem dense_10_36 (z : ℝ) : Q z 10 36 = Pclear z 10 36 := by
  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) 10 36 = 0 := by
    change -((ZPN209.litN (2*z) (b z) 10 12 : ℝ) : ℂ).im = 0
    simp
  have hm : (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) 10 36 = (0 : ℝ) := by
    change (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (10 : Fin 24)) (Fin.natAdd 24 (12 : Fin 24)) = _
    rw [mode_square_ri]
    norm_num [gg_10, G_row_10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hl : Λ 10 36 = (0 : ℝ) := by
    norm_num [lam_10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hx : rho (Complex.I • ((1 - Complex.I • Gc) *
      CPhysOutputHermitianSymmetries134.lift L)) 10 36 = (0 : ℝ) := by
    change -((Complex.I • ((1 - Complex.I • Gc) *
      CPhysOutputHermitianSymmetries134.lift L)) 10 12).im = _
    rw [complex_extra]
    have hgl : (G * L) 10 12 = (0 : ℝ) := by
      simpa [Fin.ext_iff, Fin.coe_ofNat_eq_mod] using GL_row_10 (12 : Fin 24)
    have hL : L 10 12 = (0 : ℝ) := by
      simpa [Fin.ext_iff, Fin.coe_ofNat_eq_mod] using L_row_10 (12 : Fin 24)
    norm_num [hgl, hL]
  have hll : rho (CPhysOutputHermitianSymmetries134.lift L *
      CPhysOutputHermitianSymmetries134.lift L) 10 36 = (0 : ℝ) := by
    rw [← CPhysOutputHermitianSymmetries134.lift_mul]
    change -(((L * L) 10 12 : ℝ) : ℂ).im = 0
    simp
  have hla : (Λ * A48 z) 10 36 + (A48 z * Λ) 10 36 = (3 / 2 : ℝ) * A48 z 10 36 + (-1 / 2 : ℝ) * A48 z 35 36 + (-1 / 2 : ℝ) * A48 z 43 36 + (-1 / 2 : ℝ) * A48 z 20 36 + A48 z 10 1 * Λ 1 36 + A48 z 10 5 * Λ 5 36 + A48 z 10 10 * Λ 10 36 + A48 z 10 15 * Λ 15 36 + A48 z 10 20 * Λ 20 36 + A48 z 10 26 * Λ 26 36 + A48 z 10 28 * Λ 28 36 + A48 z 10 35 * Λ 35 36 + A48 z 10 36 * Λ 36 36 + A48 z 10 43 * Λ 43 36 := lambda_owned_10 z 36
  have hjcol (t : Fin 48) : Λ t 36 = Λ 36 t := lambda_symm t 36
  rw [table_10_36]
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hn, hm, hl, hx, hll, square_owned_10, hla]
  simp only [hjcol, lam_36]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  simp only [pairA_1_1, pairA_1_5, pairA_1_10, pairA_1_15, pairA_1_20, pairA_1_26, pairA_1_28, pairA_1_35, pairA_1_36, pairA_1_43, pairA_5_1, pairA_5_5, pairA_5_10, pairA_5_15, pairA_5_20, pairA_5_26, pairA_5_28, pairA_5_35, pairA_5_36, pairA_5_43, pairA_10_1, pairA_10_5, pairA_10_10, pairA_10_15, pairA_10_20, pairA_10_26, pairA_10_28, pairA_10_35, pairA_10_36, pairA_10_43, pairA_15_1, pairA_15_5, pairA_15_10, pairA_15_15, pairA_15_20, pairA_15_26, pairA_15_28, pairA_15_35, pairA_15_36, pairA_15_43, pairA_20_1, pairA_20_5, pairA_20_10, pairA_20_15, pairA_20_20, pairA_20_26, pairA_20_28, pairA_20_35, pairA_20_36, pairA_20_43, pairA_26_1, pairA_26_5, pairA_26_10, pairA_26_15, pairA_26_20, pairA_26_26, pairA_26_28, pairA_26_35, pairA_26_36, pairA_26_43, pairA_28_1, pairA_28_5, pairA_28_10, pairA_28_15, pairA_28_20, pairA_28_26, pairA_28_28, pairA_28_35, pairA_28_36, pairA_28_43, pairA_35_1, pairA_35_5, pairA_35_10, pairA_35_15, pairA_35_20, pairA_35_26, pairA_35_28, pairA_35_35, pairA_35_36, pairA_35_43, pairA_36_1, pairA_36_5, pairA_36_10, pairA_36_15, pairA_36_20, pairA_36_26, pairA_36_28, pairA_36_35, pairA_36_36, pairA_36_43, pairA_43_1, pairA_43_5, pairA_43_10, pairA_43_15, pairA_43_20, pairA_43_26, pairA_43_28, pairA_43_35, pairA_43_36, pairA_43_43, pairB_10_36]
  norm_num [B557.pev]
  simp only [d, b, k, e, α, δ]
  ring

theorem table_10_43 (z : ℝ) : Q z 10 43 =
    B557.pev [0, 0, -1040910505254000000, 101632088178000000, -25961157486733060842, 1907220578126640624, -303092807378270601568, 14093935090992432912, -2204489543956571195004, 36156334311278267024, -11214299694954584930272, -188070874490463381392, -42463386844485651404066, -2230845896665139896000, -124380446950544585401216, -11168998726081914172608, -289274725667914429406672, -36539360600856218429376, -544618653550928433116672, -86069315660895104457024, -843322557857497552646644, -151014633384574969194208, -1088776099095642930091968, -199715818005095997809952, -1184003829948885720290152, -199715818005095997809952, -1088776099095642930091968, -151014633384574969194208, -843322557857497552646644, -86069315660895104457024, -544618653550928433116672, -36539360600856218429376, -289274725667914429406672, -11168998726081914172608, -124380446950544585401216, -2230845896665139896000, -42463386844485651404066, -188070874490463381392, -11214299694954584930272, 36156334311278267024, -2204489543956571195004, 14093935090992432912, -303092807378270601568, 1907220578126640624, -25961157486733060842, 101632088178000000, -1040910505254000000, 0, 0] z / 9677875000000000 := by
  rw [Q_sum_local]
  norm_num [Fin.coe_ofNat_eq_mod, B557.pget, B557.P_g1, B557.dz, List.idxOf_cons]

set_option maxHeartbeats 800000 in
theorem dense_10_43 (z : ℝ) : Q z 10 43 = Pclear z 10 43 := by
  have hn : rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2*z) (b z))) 10 43 = 0 := by
    change -((ZPN209.litN (2*z) (b z) 10 19 : ℝ) : ℂ).im = 0
    simp
  have hm : (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) 10 43 = (-2 : ℝ) := by
    change (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM)
      (Fin.castAdd 24 (10 : Fin 24)) (Fin.natAdd 24 (19 : Fin 24)) = _
    rw [mode_square_ri]
    norm_num [gg_10, G_row_10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hl : Λ 10 43 = (-1 / 2 : ℝ) := by
    norm_num [lam_10, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  have hx : rho (Complex.I • ((1 - Complex.I • Gc) *
      CPhysOutputHermitianSymmetries134.lift L)) 10 43 = (0 : ℝ) := by
    change -((Complex.I • ((1 - Complex.I • Gc) *
      CPhysOutputHermitianSymmetries134.lift L)) 10 19).im = _
    rw [complex_extra]
    have hgl : (G * L) 10 19 = (0 : ℝ) := by
      simpa [Fin.ext_iff, Fin.coe_ofNat_eq_mod] using GL_row_10 (19 : Fin 24)
    have hL : L 10 19 = (0 : ℝ) := by
      simpa [Fin.ext_iff, Fin.coe_ofNat_eq_mod] using L_row_10 (19 : Fin 24)
    norm_num [hgl, hL]
  have hll : rho (CPhysOutputHermitianSymmetries134.lift L *
      CPhysOutputHermitianSymmetries134.lift L) 10 43 = (0 : ℝ) := by
    rw [← CPhysOutputHermitianSymmetries134.lift_mul]
    change -(((L * L) 10 19 : ℝ) : ℂ).im = 0
    simp
  have hla : (Λ * A48 z) 10 43 + (A48 z * Λ) 10 43 = (3 / 2 : ℝ) * A48 z 10 43 + (-1 / 2 : ℝ) * A48 z 35 43 + (-1 / 2 : ℝ) * A48 z 43 43 + (-1 / 2 : ℝ) * A48 z 20 43 + A48 z 10 1 * Λ 1 43 + A48 z 10 5 * Λ 5 43 + A48 z 10 10 * Λ 10 43 + A48 z 10 15 * Λ 15 43 + A48 z 10 20 * Λ 20 43 + A48 z 10 26 * Λ 26 43 + A48 z 10 28 * Λ 28 43 + A48 z 10 35 * Λ 35 43 + A48 z 10 36 * Λ 36 43 + A48 z 10 43 * Λ 43 43 := lambda_owned_10 z 43
  have hjcol (t : Fin 48) : Λ t 43 = Λ 43 t := lambda_symm t 43
  rw [table_10_43]
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hn, hm, hl, hx, hll, square_owned_10, hla]
  simp only [hjcol, lam_43]
  norm_num [Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  simp only [pairA_1_1, pairA_1_5, pairA_1_10, pairA_1_15, pairA_1_20, pairA_1_26, pairA_1_28, pairA_1_35, pairA_1_36, pairA_1_43, pairA_5_1, pairA_5_5, pairA_5_10, pairA_5_15, pairA_5_20, pairA_5_26, pairA_5_28, pairA_5_35, pairA_5_36, pairA_5_43, pairA_10_1, pairA_10_5, pairA_10_10, pairA_10_15, pairA_10_20, pairA_10_26, pairA_10_28, pairA_10_35, pairA_10_36, pairA_10_43, pairA_15_1, pairA_15_5, pairA_15_10, pairA_15_15, pairA_15_20, pairA_15_26, pairA_15_28, pairA_15_35, pairA_15_36, pairA_15_43, pairA_20_1, pairA_20_5, pairA_20_10, pairA_20_15, pairA_20_20, pairA_20_26, pairA_20_28, pairA_20_35, pairA_20_36, pairA_20_43, pairA_26_1, pairA_26_5, pairA_26_10, pairA_26_15, pairA_26_20, pairA_26_26, pairA_26_28, pairA_26_35, pairA_26_36, pairA_26_43, pairA_28_1, pairA_28_5, pairA_28_10, pairA_28_15, pairA_28_20, pairA_28_26, pairA_28_28, pairA_28_35, pairA_28_36, pairA_28_43, pairA_35_1, pairA_35_5, pairA_35_10, pairA_35_15, pairA_35_20, pairA_35_26, pairA_35_28, pairA_35_35, pairA_35_36, pairA_35_43, pairA_36_1, pairA_36_5, pairA_36_10, pairA_36_15, pairA_36_20, pairA_36_26, pairA_36_28, pairA_36_35, pairA_36_36, pairA_36_43, pairA_43_1, pairA_43_5, pairA_43_10, pairA_43_15, pairA_43_20, pairA_43_26, pairA_43_28, pairA_43_35, pairA_43_36, pairA_43_43, pairB_10_43]
  norm_num [B557.pev]
  simp only [d, b, k, e, α, δ]
  ring

end CPhysUnit557Dense10Polynomial656
