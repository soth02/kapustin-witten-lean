import CPhysLow074Mode3Rows04_05Physical240
import CPhysLow074Mode3Rows04_05Table240
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysLow074Mode3Rows04_05Clearing240

theorem clearing_row_4 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (j : Fin 48) :
    Q z 4 j = scale z * Er z 4 j := by
  fin_cases j

  · change Q z 4 0 = scale z * ((E (hchart z) 4 0).re)

    rw [Q_row_4, E_re_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 4 1 = scale z * ((E (hchart z) 4 1).re)

    rw [Q_row_4, E_re_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 4 2 = scale z * ((E (hchart z) 4 2).re)

    rw [Q_row_4, E_re_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

    have hs := scalar_c0 z hz0 hz1


    change scale z * c0Entry (hchart z) = c0Poly z at hs

    nlinarith [hs]

  · change Q z 4 3 = scale z * ((E (hchart z) 4 3).re)

    rw [Q_row_4, E_re_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 4 4 = scale z * ((E (hchart z) 4 4).re)

    rw [Q_row_4, E_re_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

    have hs := scalar_diag z hz0 hz1


    change scale z * diagEntry (hchart z) = diagPoly z at hs

    nlinarith [hs]

  · change Q z 4 5 = scale z * ((E (hchart z) 4 5).re)

    rw [Q_row_4, E_re_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 4 6 = scale z * ((E (hchart z) 4 6).re)

    rw [Q_row_4, E_re_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 4 7 = scale z * ((E (hchart z) 4 7).re)

    rw [Q_row_4, E_re_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 4 8 = scale z * ((E (hchart z) 4 8).re)

    rw [Q_row_4, E_re_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 4 9 = scale z * ((E (hchart z) 4 9).re)

    rw [Q_row_4, E_re_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 4 10 = scale z * ((E (hchart z) 4 10).re)

    rw [Q_row_4, E_re_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 4 11 = scale z * ((E (hchart z) 4 11).re)

    rw [Q_row_4, E_re_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

    have hs := scalar_c1 z hz0 hz1


    change scale z * c1Entry (hchart z) = c1Poly z at hs

    nlinarith [hs]

  · change Q z 4 12 = scale z * ((E (hchart z) 4 12).re)

    rw [Q_row_4, E_re_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

    have hs := scalar_c1 z hz0 hz1


    change scale z * c1Entry (hchart z) = c1Poly z at hs

    nlinarith [hs]

  · change Q z 4 13 = scale z * ((E (hchart z) 4 13).re)

    rw [Q_row_4, E_re_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 4 14 = scale z * ((E (hchart z) 4 14).re)

    rw [Q_row_4, E_re_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 4 15 = scale z * ((E (hchart z) 4 15).re)

    rw [Q_row_4, E_re_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 4 16 = scale z * ((E (hchart z) 4 16).re)

    rw [Q_row_4, E_re_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 4 17 = scale z * ((E (hchart z) 4 17).re)

    rw [Q_row_4, E_re_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 4 18 = scale z * ((E (hchart z) 4 18).re)

    rw [Q_row_4, E_re_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 4 19 = scale z * ((E (hchart z) 4 19).re)

    rw [Q_row_4, E_re_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 4 20 = scale z * ((E (hchart z) 4 20).re)

    rw [Q_row_4, E_re_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 4 21 = scale z * ((E (hchart z) 4 21).re)

    rw [Q_row_4, E_re_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 4 22 = scale z * ((E (hchart z) 4 22).re)

    rw [Q_row_4, E_re_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 4 23 = scale z * ((E (hchart z) 4 23).re)

    rw [Q_row_4, E_re_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 4 24 = scale z * (-(E (hchart z) 4 0).im)

    rw [Q_row_4, E_im_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 4 25 = scale z * (-(E (hchart z) 4 1).im)

    rw [Q_row_4, E_im_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 4 26 = scale z * (-(E (hchart z) 4 2).im)

    rw [Q_row_4, E_im_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 4 27 = scale z * (-(E (hchart z) 4 3).im)

    rw [Q_row_4, E_im_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 4 28 = scale z * (-(E (hchart z) 4 4).im)

    rw [Q_row_4, E_im_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 4 29 = scale z * (-(E (hchart z) 4 5).im)

    rw [Q_row_4, E_im_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

    have hs := scalar_imag z hz0 hz1


    change scale z * imagEntry (hchart z) = imagPoly z at hs

    nlinarith [hs]

  · change Q z 4 30 = scale z * (-(E (hchart z) 4 6).im)

    rw [Q_row_4, E_im_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 4 31 = scale z * (-(E (hchart z) 4 7).im)

    rw [Q_row_4, E_im_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 4 32 = scale z * (-(E (hchart z) 4 8).im)

    rw [Q_row_4, E_im_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 4 33 = scale z * (-(E (hchart z) 4 9).im)

    rw [Q_row_4, E_im_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 4 34 = scale z * (-(E (hchart z) 4 10).im)

    rw [Q_row_4, E_im_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 4 35 = scale z * (-(E (hchart z) 4 11).im)

    rw [Q_row_4, E_im_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 4 36 = scale z * (-(E (hchart z) 4 12).im)

    rw [Q_row_4, E_im_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 4 37 = scale z * (-(E (hchart z) 4 13).im)

    rw [Q_row_4, E_im_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 4 38 = scale z * (-(E (hchart z) 4 14).im)

    rw [Q_row_4, E_im_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 4 39 = scale z * (-(E (hchart z) 4 15).im)

    rw [Q_row_4, E_im_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 4 40 = scale z * (-(E (hchart z) 4 16).im)

    rw [Q_row_4, E_im_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 4 41 = scale z * (-(E (hchart z) 4 17).im)

    rw [Q_row_4, E_im_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 4 42 = scale z * (-(E (hchart z) 4 18).im)

    rw [Q_row_4, E_im_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 4 43 = scale z * (-(E (hchart z) 4 19).im)

    rw [Q_row_4, E_im_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 4 44 = scale z * (-(E (hchart z) 4 20).im)

    rw [Q_row_4, E_im_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 4 45 = scale z * (-(E (hchart z) 4 21).im)

    rw [Q_row_4, E_im_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 4 46 = scale z * (-(E (hchart z) 4 22).im)

    rw [Q_row_4, E_im_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 4 47 = scale z * (-(E (hchart z) 4 23).im)

    rw [Q_row_4, E_im_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem clearing_row_5 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (j : Fin 48) :
    Q z 5 j = scale z * Er z 5 j := by
  fin_cases j

  · change Q z 5 0 = scale z * ((E (hchart z) 5 0).re)

    rw [Q_row_5, E_re_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 5 1 = scale z * ((E (hchart z) 5 1).re)

    rw [Q_row_5, E_re_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

    have hs := scalar_c0 z hz0 hz1


    change scale z * c0Entry (hchart z) = c0Poly z at hs

    nlinarith [hs]

  · change Q z 5 2 = scale z * ((E (hchart z) 5 2).re)

    rw [Q_row_5, E_re_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 5 3 = scale z * ((E (hchart z) 5 3).re)

    rw [Q_row_5, E_re_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 5 4 = scale z * ((E (hchart z) 5 4).re)

    rw [Q_row_5, E_re_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 5 5 = scale z * ((E (hchart z) 5 5).re)

    rw [Q_row_5, E_re_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

    have hs := scalar_diag z hz0 hz1


    change scale z * diagEntry (hchart z) = diagPoly z at hs

    nlinarith [hs]

  · change Q z 5 6 = scale z * ((E (hchart z) 5 6).re)

    rw [Q_row_5, E_re_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 5 7 = scale z * ((E (hchart z) 5 7).re)

    rw [Q_row_5, E_re_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 5 8 = scale z * ((E (hchart z) 5 8).re)

    rw [Q_row_5, E_re_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 5 9 = scale z * ((E (hchart z) 5 9).re)

    rw [Q_row_5, E_re_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 5 10 = scale z * ((E (hchart z) 5 10).re)

    rw [Q_row_5, E_re_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

    have hs := scalar_c1 z hz0 hz1


    change scale z * c1Entry (hchart z) = c1Poly z at hs

    nlinarith [hs]

  · change Q z 5 11 = scale z * ((E (hchart z) 5 11).re)

    rw [Q_row_5, E_re_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 5 12 = scale z * ((E (hchart z) 5 12).re)

    rw [Q_row_5, E_re_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 5 13 = scale z * ((E (hchart z) 5 13).re)

    rw [Q_row_5, E_re_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 5 14 = scale z * ((E (hchart z) 5 14).re)

    rw [Q_row_5, E_re_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 5 15 = scale z * ((E (hchart z) 5 15).re)

    rw [Q_row_5, E_re_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

    have hs := scalar_c1 z hz0 hz1


    change scale z * c1Entry (hchart z) = c1Poly z at hs

    nlinarith [hs]

  · change Q z 5 16 = scale z * ((E (hchart z) 5 16).re)

    rw [Q_row_5, E_re_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 5 17 = scale z * ((E (hchart z) 5 17).re)

    rw [Q_row_5, E_re_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 5 18 = scale z * ((E (hchart z) 5 18).re)

    rw [Q_row_5, E_re_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 5 19 = scale z * ((E (hchart z) 5 19).re)

    rw [Q_row_5, E_re_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 5 20 = scale z * ((E (hchart z) 5 20).re)

    rw [Q_row_5, E_re_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 5 21 = scale z * ((E (hchart z) 5 21).re)

    rw [Q_row_5, E_re_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 5 22 = scale z * ((E (hchart z) 5 22).re)

    rw [Q_row_5, E_re_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 5 23 = scale z * ((E (hchart z) 5 23).re)

    rw [Q_row_5, E_re_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 5 24 = scale z * (-(E (hchart z) 5 0).im)

    rw [Q_row_5, E_im_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 5 25 = scale z * (-(E (hchart z) 5 1).im)

    rw [Q_row_5, E_im_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 5 26 = scale z * (-(E (hchart z) 5 2).im)

    rw [Q_row_5, E_im_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 5 27 = scale z * (-(E (hchart z) 5 3).im)

    rw [Q_row_5, E_im_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 5 28 = scale z * (-(E (hchart z) 5 4).im)

    rw [Q_row_5, E_im_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

    have hs := scalar_imag z hz0 hz1


    change scale z * imagEntry (hchart z) = imagPoly z at hs

    nlinarith [hs]

  · change Q z 5 29 = scale z * (-(E (hchart z) 5 5).im)

    rw [Q_row_5, E_im_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 5 30 = scale z * (-(E (hchart z) 5 6).im)

    rw [Q_row_5, E_im_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 5 31 = scale z * (-(E (hchart z) 5 7).im)

    rw [Q_row_5, E_im_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 5 32 = scale z * (-(E (hchart z) 5 8).im)

    rw [Q_row_5, E_im_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 5 33 = scale z * (-(E (hchart z) 5 9).im)

    rw [Q_row_5, E_im_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 5 34 = scale z * (-(E (hchart z) 5 10).im)

    rw [Q_row_5, E_im_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 5 35 = scale z * (-(E (hchart z) 5 11).im)

    rw [Q_row_5, E_im_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 5 36 = scale z * (-(E (hchart z) 5 12).im)

    rw [Q_row_5, E_im_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 5 37 = scale z * (-(E (hchart z) 5 13).im)

    rw [Q_row_5, E_im_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 5 38 = scale z * (-(E (hchart z) 5 14).im)

    rw [Q_row_5, E_im_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 5 39 = scale z * (-(E (hchart z) 5 15).im)

    rw [Q_row_5, E_im_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 5 40 = scale z * (-(E (hchart z) 5 16).im)

    rw [Q_row_5, E_im_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 5 41 = scale z * (-(E (hchart z) 5 17).im)

    rw [Q_row_5, E_im_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 5 42 = scale z * (-(E (hchart z) 5 18).im)

    rw [Q_row_5, E_im_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 5 43 = scale z * (-(E (hchart z) 5 19).im)

    rw [Q_row_5, E_im_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 5 44 = scale z * (-(E (hchart z) 5 20).im)

    rw [Q_row_5, E_im_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 5 45 = scale z * (-(E (hchart z) 5 21).im)

    rw [Q_row_5, E_im_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 5 46 = scale z * (-(E (hchart z) 5 22).im)

    rw [Q_row_5, E_im_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 5 47 = scale z * (-(E (hchart z) 5 23).im)

    rw [Q_row_5, E_im_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem clearing_row_28 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (j : Fin 48) :
    Q z 28 j = scale z * Er z 28 j := by
  fin_cases j

  · change Q z 28 0 = scale z * ((E (hchart z) 4 0).im)

    rw [Q_row_28, E_im_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 28 1 = scale z * ((E (hchart z) 4 1).im)

    rw [Q_row_28, E_im_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 28 2 = scale z * ((E (hchart z) 4 2).im)

    rw [Q_row_28, E_im_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 28 3 = scale z * ((E (hchart z) 4 3).im)

    rw [Q_row_28, E_im_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 28 4 = scale z * ((E (hchart z) 4 4).im)

    rw [Q_row_28, E_im_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 28 5 = scale z * ((E (hchart z) 4 5).im)

    rw [Q_row_28, E_im_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

    have hs := scalar_imag z hz0 hz1


    change scale z * imagEntry (hchart z) = imagPoly z at hs

    nlinarith [hs]

  · change Q z 28 6 = scale z * ((E (hchart z) 4 6).im)

    rw [Q_row_28, E_im_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 28 7 = scale z * ((E (hchart z) 4 7).im)

    rw [Q_row_28, E_im_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 28 8 = scale z * ((E (hchart z) 4 8).im)

    rw [Q_row_28, E_im_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 28 9 = scale z * ((E (hchart z) 4 9).im)

    rw [Q_row_28, E_im_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 28 10 = scale z * ((E (hchart z) 4 10).im)

    rw [Q_row_28, E_im_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 28 11 = scale z * ((E (hchart z) 4 11).im)

    rw [Q_row_28, E_im_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 28 12 = scale z * ((E (hchart z) 4 12).im)

    rw [Q_row_28, E_im_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 28 13 = scale z * ((E (hchart z) 4 13).im)

    rw [Q_row_28, E_im_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 28 14 = scale z * ((E (hchart z) 4 14).im)

    rw [Q_row_28, E_im_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 28 15 = scale z * ((E (hchart z) 4 15).im)

    rw [Q_row_28, E_im_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 28 16 = scale z * ((E (hchart z) 4 16).im)

    rw [Q_row_28, E_im_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 28 17 = scale z * ((E (hchart z) 4 17).im)

    rw [Q_row_28, E_im_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 28 18 = scale z * ((E (hchart z) 4 18).im)

    rw [Q_row_28, E_im_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 28 19 = scale z * ((E (hchart z) 4 19).im)

    rw [Q_row_28, E_im_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 28 20 = scale z * ((E (hchart z) 4 20).im)

    rw [Q_row_28, E_im_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 28 21 = scale z * ((E (hchart z) 4 21).im)

    rw [Q_row_28, E_im_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 28 22 = scale z * ((E (hchart z) 4 22).im)

    rw [Q_row_28, E_im_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 28 23 = scale z * ((E (hchart z) 4 23).im)

    rw [Q_row_28, E_im_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 28 24 = scale z * ((E (hchart z) 4 0).re)

    rw [Q_row_28, E_re_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 28 25 = scale z * ((E (hchart z) 4 1).re)

    rw [Q_row_28, E_re_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 28 26 = scale z * ((E (hchart z) 4 2).re)

    rw [Q_row_28, E_re_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

    have hs := scalar_c0 z hz0 hz1


    change scale z * c0Entry (hchart z) = c0Poly z at hs

    nlinarith [hs]

  · change Q z 28 27 = scale z * ((E (hchart z) 4 3).re)

    rw [Q_row_28, E_re_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 28 28 = scale z * ((E (hchart z) 4 4).re)

    rw [Q_row_28, E_re_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

    have hs := scalar_diag z hz0 hz1


    change scale z * diagEntry (hchart z) = diagPoly z at hs

    nlinarith [hs]

  · change Q z 28 29 = scale z * ((E (hchart z) 4 5).re)

    rw [Q_row_28, E_re_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 28 30 = scale z * ((E (hchart z) 4 6).re)

    rw [Q_row_28, E_re_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 28 31 = scale z * ((E (hchart z) 4 7).re)

    rw [Q_row_28, E_re_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 28 32 = scale z * ((E (hchart z) 4 8).re)

    rw [Q_row_28, E_re_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 28 33 = scale z * ((E (hchart z) 4 9).re)

    rw [Q_row_28, E_re_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 28 34 = scale z * ((E (hchart z) 4 10).re)

    rw [Q_row_28, E_re_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 28 35 = scale z * ((E (hchart z) 4 11).re)

    rw [Q_row_28, E_re_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

    have hs := scalar_c1 z hz0 hz1


    change scale z * c1Entry (hchart z) = c1Poly z at hs

    nlinarith [hs]

  · change Q z 28 36 = scale z * ((E (hchart z) 4 12).re)

    rw [Q_row_28, E_re_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

    have hs := scalar_c1 z hz0 hz1


    change scale z * c1Entry (hchart z) = c1Poly z at hs

    nlinarith [hs]

  · change Q z 28 37 = scale z * ((E (hchart z) 4 13).re)

    rw [Q_row_28, E_re_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 28 38 = scale z * ((E (hchart z) 4 14).re)

    rw [Q_row_28, E_re_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 28 39 = scale z * ((E (hchart z) 4 15).re)

    rw [Q_row_28, E_re_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 28 40 = scale z * ((E (hchart z) 4 16).re)

    rw [Q_row_28, E_re_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 28 41 = scale z * ((E (hchart z) 4 17).re)

    rw [Q_row_28, E_re_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 28 42 = scale z * ((E (hchart z) 4 18).re)

    rw [Q_row_28, E_re_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 28 43 = scale z * ((E (hchart z) 4 19).re)

    rw [Q_row_28, E_re_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 28 44 = scale z * ((E (hchart z) 4 20).re)

    rw [Q_row_28, E_re_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 28 45 = scale z * ((E (hchart z) 4 21).re)

    rw [Q_row_28, E_re_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 28 46 = scale z * ((E (hchart z) 4 22).re)

    rw [Q_row_28, E_re_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 28 47 = scale z * ((E (hchart z) 4 23).re)

    rw [Q_row_28, E_re_row_4]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem clearing_row_29 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (j : Fin 48) :
    Q z 29 j = scale z * Er z 29 j := by
  fin_cases j

  · change Q z 29 0 = scale z * ((E (hchart z) 5 0).im)

    rw [Q_row_29, E_im_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 29 1 = scale z * ((E (hchart z) 5 1).im)

    rw [Q_row_29, E_im_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 29 2 = scale z * ((E (hchart z) 5 2).im)

    rw [Q_row_29, E_im_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 29 3 = scale z * ((E (hchart z) 5 3).im)

    rw [Q_row_29, E_im_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 29 4 = scale z * ((E (hchart z) 5 4).im)

    rw [Q_row_29, E_im_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

    have hs := scalar_imag z hz0 hz1


    change scale z * imagEntry (hchart z) = imagPoly z at hs

    nlinarith [hs]

  · change Q z 29 5 = scale z * ((E (hchart z) 5 5).im)

    rw [Q_row_29, E_im_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 29 6 = scale z * ((E (hchart z) 5 6).im)

    rw [Q_row_29, E_im_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 29 7 = scale z * ((E (hchart z) 5 7).im)

    rw [Q_row_29, E_im_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 29 8 = scale z * ((E (hchart z) 5 8).im)

    rw [Q_row_29, E_im_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 29 9 = scale z * ((E (hchart z) 5 9).im)

    rw [Q_row_29, E_im_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 29 10 = scale z * ((E (hchart z) 5 10).im)

    rw [Q_row_29, E_im_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 29 11 = scale z * ((E (hchart z) 5 11).im)

    rw [Q_row_29, E_im_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 29 12 = scale z * ((E (hchart z) 5 12).im)

    rw [Q_row_29, E_im_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 29 13 = scale z * ((E (hchart z) 5 13).im)

    rw [Q_row_29, E_im_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 29 14 = scale z * ((E (hchart z) 5 14).im)

    rw [Q_row_29, E_im_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 29 15 = scale z * ((E (hchart z) 5 15).im)

    rw [Q_row_29, E_im_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 29 16 = scale z * ((E (hchart z) 5 16).im)

    rw [Q_row_29, E_im_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 29 17 = scale z * ((E (hchart z) 5 17).im)

    rw [Q_row_29, E_im_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 29 18 = scale z * ((E (hchart z) 5 18).im)

    rw [Q_row_29, E_im_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 29 19 = scale z * ((E (hchart z) 5 19).im)

    rw [Q_row_29, E_im_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 29 20 = scale z * ((E (hchart z) 5 20).im)

    rw [Q_row_29, E_im_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 29 21 = scale z * ((E (hchart z) 5 21).im)

    rw [Q_row_29, E_im_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 29 22 = scale z * ((E (hchart z) 5 22).im)

    rw [Q_row_29, E_im_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 29 23 = scale z * ((E (hchart z) 5 23).im)

    rw [Q_row_29, E_im_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 29 24 = scale z * ((E (hchart z) 5 0).re)

    rw [Q_row_29, E_re_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 29 25 = scale z * ((E (hchart z) 5 1).re)

    rw [Q_row_29, E_re_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

    have hs := scalar_c0 z hz0 hz1


    change scale z * c0Entry (hchart z) = c0Poly z at hs

    nlinarith [hs]

  · change Q z 29 26 = scale z * ((E (hchart z) 5 2).re)

    rw [Q_row_29, E_re_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 29 27 = scale z * ((E (hchart z) 5 3).re)

    rw [Q_row_29, E_re_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 29 28 = scale z * ((E (hchart z) 5 4).re)

    rw [Q_row_29, E_re_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 29 29 = scale z * ((E (hchart z) 5 5).re)

    rw [Q_row_29, E_re_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

    have hs := scalar_diag z hz0 hz1


    change scale z * diagEntry (hchart z) = diagPoly z at hs

    nlinarith [hs]

  · change Q z 29 30 = scale z * ((E (hchart z) 5 6).re)

    rw [Q_row_29, E_re_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 29 31 = scale z * ((E (hchart z) 5 7).re)

    rw [Q_row_29, E_re_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 29 32 = scale z * ((E (hchart z) 5 8).re)

    rw [Q_row_29, E_re_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 29 33 = scale z * ((E (hchart z) 5 9).re)

    rw [Q_row_29, E_re_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 29 34 = scale z * ((E (hchart z) 5 10).re)

    rw [Q_row_29, E_re_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

    have hs := scalar_c1 z hz0 hz1


    change scale z * c1Entry (hchart z) = c1Poly z at hs

    nlinarith [hs]

  · change Q z 29 35 = scale z * ((E (hchart z) 5 11).re)

    rw [Q_row_29, E_re_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 29 36 = scale z * ((E (hchart z) 5 12).re)

    rw [Q_row_29, E_re_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 29 37 = scale z * ((E (hchart z) 5 13).re)

    rw [Q_row_29, E_re_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 29 38 = scale z * ((E (hchart z) 5 14).re)

    rw [Q_row_29, E_re_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 29 39 = scale z * ((E (hchart z) 5 15).re)

    rw [Q_row_29, E_re_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

    have hs := scalar_c1 z hz0 hz1


    change scale z * c1Entry (hchart z) = c1Poly z at hs

    nlinarith [hs]

  · change Q z 29 40 = scale z * ((E (hchart z) 5 16).re)

    rw [Q_row_29, E_re_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 29 41 = scale z * ((E (hchart z) 5 17).re)

    rw [Q_row_29, E_re_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 29 42 = scale z * ((E (hchart z) 5 18).re)

    rw [Q_row_29, E_re_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 29 43 = scale z * ((E (hchart z) 5 19).re)

    rw [Q_row_29, E_re_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 29 44 = scale z * ((E (hchart z) 5 20).re)

    rw [Q_row_29, E_re_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 29 45 = scale z * ((E (hchart z) 5 21).re)

    rw [Q_row_29, E_re_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 29 46 = scale z * ((E (hchart z) 5 22).re)

    rw [Q_row_29, E_re_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

  · change Q z 29 47 = scale z * ((E (hchart z) 5 23).re)

    rw [Q_row_29, E_re_row_5]

    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem literal_low074_mode_3_row_04
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24 + 24)) (hi : i.val = 4 ∨ i.val = 28) :
    let idx : Fin 8 → List ℕ := ![[0, 9, 14, 16, 27, 37, 41, 42], [1, 5, 10, 15, 20, 26, 28, 35, 36, 43], [2, 4, 11, 12, 19, 25, 29, 34, 39, 44], [3, 13, 17, 18, 24, 33, 38, 40], [6, 45], [7, 23, 32, 46], [8, 22, 31, 47], [21, 30]];
    let tab : Fin 8 → B557.Raw3 := ![B074.Q_n3g0, B074.Q_n3g1, B074.Q_n3g2, B074.Q_n3g3, B074.Q_n3g4, B074.Q_n3g5, B074.Q_n3g6, B074.Q_n3g7];
    let Q : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun i j =>
      ∑ b : Fin 8, if i.val ∈ idx b ∧ j.val ∈ idx b then
        B557.pev (B557.pget (tab b) ((idx b).idxOf i.val) ((idx b).idxOf j.val)) z
      else 0;
    let h : ℝ := 2 * z / (1 + z ^ 2);
    let Fn : Matrix (Fin 24) (Fin 24) ℂ :=
      (Complex.I * (3 : ℂ)) • (1 : Matrix (Fin 24) (Fin 24) ℂ) +
        CPhysOutputHermitianSymmetries134.lift (G + a h • L);
    let Mn : Matrix (Fin 24) (Fin 24) ℂ :=
      (3 : ℂ) • (1 : Matrix (Fin 24) (Fin 24) ℂ) -
        Complex.I • CPhysOutputHermitianSymmetries134.lift G;
    let E : Matrix (Fin 24) (Fin 24) ℂ :=
      (((p h)⁻¹ : ℝ) : ℂ) • (Fn.conjTranspose * Fn) +
      (((h ^ 2 * (q h) ^ 2)⁻¹ : ℝ) : ℂ) •
        CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) +
      ((1 / (4 * h ^ 2) : ℝ) : ℂ) • 1 +
      (2 : ℂ) • Mn - ((h ^ 2 / p h : ℝ) : ℂ) • (Mn * Mn);
    let Er : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun r c =>
      Fin.addCases
        (fun a => Fin.addCases (fun b => (E a b).re) (fun b => -(E a b).im) c)
        (fun a => Fin.addCases (fun b => (E a b).im) (fun b => (E a b).re) c) r;
    Q i j = (16 * z ^ 2 * (1 - z ^ 2) ^ 2 * (3 + 10 * z ^ 2 + 3 * z ^ 4) ^ 2) * Er i j  := by
  intro idx tab Q h Fn Mn E Er
  change CPhysLow074Mode3Rows04_05Clearing240.Q z i j = scale z *
    CPhysLow074Mode3Rows04_05Clearing240.Er z i j
  rcases hi with hi | hi

  · have he : i = (4 : Fin 48) := Fin.ext hi
    subst i
    exact clearing_row_4 z hz0 hz1 j

  · have he : i = (28 : Fin 48) := Fin.ext hi
    subst i
    exact clearing_row_28 z hz0 hz1 j

theorem literal_low074_mode_3_row_05
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24 + 24)) (hi : i.val = 5 ∨ i.val = 29) :
    let idx : Fin 8 → List ℕ := ![[0, 9, 14, 16, 27, 37, 41, 42], [1, 5, 10, 15, 20, 26, 28, 35, 36, 43], [2, 4, 11, 12, 19, 25, 29, 34, 39, 44], [3, 13, 17, 18, 24, 33, 38, 40], [6, 45], [7, 23, 32, 46], [8, 22, 31, 47], [21, 30]];
    let tab : Fin 8 → B557.Raw3 := ![B074.Q_n3g0, B074.Q_n3g1, B074.Q_n3g2, B074.Q_n3g3, B074.Q_n3g4, B074.Q_n3g5, B074.Q_n3g6, B074.Q_n3g7];
    let Q : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun i j =>
      ∑ b : Fin 8, if i.val ∈ idx b ∧ j.val ∈ idx b then
        B557.pev (B557.pget (tab b) ((idx b).idxOf i.val) ((idx b).idxOf j.val)) z
      else 0;
    let h : ℝ := 2 * z / (1 + z ^ 2);
    let Fn : Matrix (Fin 24) (Fin 24) ℂ :=
      (Complex.I * (3 : ℂ)) • (1 : Matrix (Fin 24) (Fin 24) ℂ) +
        CPhysOutputHermitianSymmetries134.lift (G + a h • L);
    let Mn : Matrix (Fin 24) (Fin 24) ℂ :=
      (3 : ℂ) • (1 : Matrix (Fin 24) (Fin 24) ℂ) -
        Complex.I • CPhysOutputHermitianSymmetries134.lift G;
    let E : Matrix (Fin 24) (Fin 24) ℂ :=
      (((p h)⁻¹ : ℝ) : ℂ) • (Fn.conjTranspose * Fn) +
      (((h ^ 2 * (q h) ^ 2)⁻¹ : ℝ) : ℂ) •
        CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) +
      ((1 / (4 * h ^ 2) : ℝ) : ℂ) • 1 +
      (2 : ℂ) • Mn - ((h ^ 2 / p h : ℝ) : ℂ) • (Mn * Mn);
    let Er : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun r c =>
      Fin.addCases
        (fun a => Fin.addCases (fun b => (E a b).re) (fun b => -(E a b).im) c)
        (fun a => Fin.addCases (fun b => (E a b).im) (fun b => (E a b).re) c) r;
    Q i j = (16 * z ^ 2 * (1 - z ^ 2) ^ 2 * (3 + 10 * z ^ 2 + 3 * z ^ 4) ^ 2) * Er i j  := by
  intro idx tab Q h Fn Mn E Er
  change CPhysLow074Mode3Rows04_05Clearing240.Q z i j = scale z *
    CPhysLow074Mode3Rows04_05Clearing240.Er z i j
  rcases hi with hi | hi

  · have he : i = (5 : Fin 48) := Fin.ext hi
    subst i
    exact clearing_row_5 z hz0 hz1 j

  · have he : i = (29 : Fin 48) := Fin.ext hi
    subst i
    exact clearing_row_29 z hz0 hz1 j

end CPhysLow074Mode3Rows04_05Clearing240
