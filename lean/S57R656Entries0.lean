import S57R656Fixed0
import S57R656Lambda
import S57R656Row24
set_option autoImplicit false
open KWCPhys363 CPhysOutputHermitianSymmetries134
open scoped Matrix BigOperators
namespace S57R656
theorem ent0_0 (z : ℝ) : Q z 0 0 = Pclear z 0 0 := entry00 z
theorem sq0_1 (z : ℝ) : (A48 z * A48 z) 0 9 = a0_0 z * av0_0_1 z + a0_1 z * av0_1_1 z + a0_2 z * av0_2_1 z + a0_3 z * av0_3_1 z + a0_4 z * av0_4_1 z + a0_5 z * av0_5_1 z + a0_6 z * av0_6_1 z + a0_7 z * av0_7_1 z := by
  rw [Matrix.mul_apply]
  simp only [arow0]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [af0_0_1, af0_1_1, af0_2_1, af0_3_1, af0_4_1, af0_5_1, af0_6_1, af0_7_1]
theorem right0_1 (z : ℝ) : (A48 z * Λ) 0 9 = a0_0 z * (0/1 : ℝ) + a0_1 z * (1/1 : ℝ) + a0_2 z * (0/1 : ℝ) + a0_3 z * (0/1 : ℝ) + a0_4 z * (0/1 : ℝ) + a0_5 z * (0/1 : ℝ) + a0_6 z * (0/1 : ℝ) + a0_7 z * (-1/1 : ℝ) := by
  rw [Matrix.mul_apply]
  simp only [arow0]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [lf0_0_1, lf0_1_1, lf0_2_1, lf0_3_1, lf0_4_1, lf0_5_1, lf0_6_1, lf0_7_1]
theorem left0_1 (z : ℝ) : (Λ * A48 z) 0 9 = a0_1 z := by
  simp only [Matrix.mul_apply, lamrow0]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact arow0_at_9 z
theorem n0_1 (z : ℝ) : rho (lift (ZPN209.litN (2*z) (b z))) 0 9 = 0 := by
  change ((ZPN209.litN (2*z) (b z) 0 9 : ℝ) : ℂ).re = _
  simp only [Complex.ofReal_re]
  change ZPN209.litN (2*z) (1-z^2) 0 9 = _
  rw [supplier_N]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, b] <;> ring
theorem il0_1 : rho (Complex.I • ((1-Complex.I • Gc)*lift L)) 0 9 = 0 := by
  change ((Complex.I • ((1-Complex.I • Gc)*lift L)) 0 9).re = 0
  rw [il0]
  simp
theorem ll0_1 : rho (lift L * lift L) 0 9 = 0 := by
  change ((lift L * lift L) 0 9).re = 0
  rw [ll0]
  simp
noncomputable def pc0_1 (z : ℝ) : ℝ := 9*(d z)^20*(0) + 16*α*z^2*(k z)^2*(d z)^18*0 +
  (α/4-δ)*(k z)^2*(d z)^20*0 +
  (4*z^2*(k z)^2*(d z)^9*(2*(d z)^2-16*z^2))*a0_1 z +
  (8*z^3*(b z)^2*(k z)^2*(d z)^8)*v0_1 z -
  (16*z^4*(k z)^2*(d z)^9)*(a0_1 z+(a0_0 z * (0/1 : ℝ) + a0_1 z * (1/1 : ℝ) + a0_2 z * (0/1 : ℝ) + a0_3 z * (0/1 : ℝ) + a0_4 z * (0/1 : ℝ) + a0_5 z * (0/1 : ℝ) + a0_6 z * (0/1 : ℝ) + a0_7 z * (-1/1 : ℝ))) -
  (16*z^4*(b z)^2*(k z)^2/α)*(a0_0 z * av0_0_1 z + a0_1 z * av0_1_1 z + a0_2 z * av0_2_1 z + a0_3 z * av0_3_1 z + a0_4 z * av0_4_1 z + a0_5 z * av0_5_1 z + a0_6 z * av0_6_1 z + a0_7 z * av0_7_1 z)
theorem phys0_1 (z : ℝ) : Pclear z 0 9 = pc0_1 z := by
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    n0_1, msrow0, lamrow0, il0_1, ll0_1, left0_1, right0_1, sq0_1,
    arow0_at_9, vrow0_at_9, Matrix.one_apply]
  norm_num [pc0_1, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem tab0_1 (z : ℝ) : Q z 0 9 = B557.pev (B557.pget B557.P_g0 0 1) z / 9677875000000000 := by
  have hm : ∀ b : Fin 8, (0 ∈ idx b ∧ 9 ∈ idx b) ↔ b=0 := by decide
  unfold Q
  rw [Finset.sum_eq_single (0 : Fin 8)]
  · change B557.pev (B557.pget B557.P_g0 0 1) z / 9677875000000000 = _
    rfl
  · intro b _ hb
    exact if_neg (fun h => hb ((hm b).mp h))
  · intro h
    exact (h (Finset.mem_univ _)).elim
theorem poly0_1 (z : ℝ) : B557.pev (B557.pget B557.P_g0 0 1) z / 9677875000000000 = pc0_1 z := by
  unfold pc0_1
  simp only [a0_0_expand, a0_1_expand, a0_2_expand, a0_3_expand, a0_4_expand, a0_5_expand, a0_6_expand, a0_7_expand, v0_1_expand, av0_0_1_expand, av0_1_1_expand, av0_2_1_expand, av0_3_1_expand, av0_4_1_expand, av0_5_1_expand, av0_6_1_expand, av0_7_1_expand]
  norm_num [B557.pget, B557.P_g0, B557.dz, B557.pev, d, b, k, α, δ]
  ring
theorem ent0_1 (z : ℝ) : Q z 0 9 = Pclear z 0 9 := by
  rw [tab0_1, phys0_1, poly0_1]
theorem sq0_2 (z : ℝ) : (A48 z * A48 z) 0 14 = a0_0 z * av0_0_2 z + a0_1 z * av0_1_2 z + a0_2 z * av0_2_2 z + a0_3 z * av0_3_2 z + a0_4 z * av0_4_2 z + a0_5 z * av0_5_2 z + a0_6 z * av0_6_2 z + a0_7 z * av0_7_2 z := by
  rw [Matrix.mul_apply]
  simp only [arow0]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [af0_0_2, af0_1_2, af0_2_2, af0_3_2, af0_4_2, af0_5_2, af0_6_2, af0_7_2]
theorem right0_2 (z : ℝ) : (A48 z * Λ) 0 14 = a0_0 z * (0/1 : ℝ) + a0_1 z * (0/1 : ℝ) + a0_2 z * (1/1 : ℝ) + a0_3 z * (0/1 : ℝ) + a0_4 z * (0/1 : ℝ) + a0_5 z * (1/1 : ℝ) + a0_6 z * (0/1 : ℝ) + a0_7 z * (0/1 : ℝ) := by
  rw [Matrix.mul_apply]
  simp only [arow0]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [lf0_0_2, lf0_1_2, lf0_2_2, lf0_3_2, lf0_4_2, lf0_5_2, lf0_6_2, lf0_7_2]
theorem left0_2 (z : ℝ) : (Λ * A48 z) 0 14 = a0_2 z := by
  simp only [Matrix.mul_apply, lamrow0]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact arow0_at_14 z
theorem n0_2 (z : ℝ) : rho (lift (ZPN209.litN (2*z) (b z))) 0 14 = -(128/3:ℝ)*(b z)*z^3 := by
  change ((ZPN209.litN (2*z) (b z) 0 14 : ℝ) : ℂ).re = _
  simp only [Complex.ofReal_re]
  change ZPN209.litN (2*z) (1-z^2) 0 14 = _
  rw [supplier_N]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, b] <;> ring
theorem il0_2 : rho (Complex.I • ((1-Complex.I • Gc)*lift L)) 0 14 = 0 := by
  change ((Complex.I • ((1-Complex.I • Gc)*lift L)) 0 14).re = 0
  rw [il0]
  simp
theorem ll0_2 : rho (lift L * lift L) 0 14 = 0 := by
  change ((lift L * lift L) 0 14).re = 0
  rw [ll0]
  simp
noncomputable def pc0_2 (z : ℝ) : ℝ := 9*(d z)^20*(-(128/3:ℝ)*(b z)*z^3) + 16*α*z^2*(k z)^2*(d z)^18*0 +
  (α/4-δ)*(k z)^2*(d z)^20*0 +
  (4*z^2*(k z)^2*(d z)^9*(2*(d z)^2-16*z^2))*a0_2 z +
  (8*z^3*(b z)^2*(k z)^2*(d z)^8)*v0_2 z -
  (16*z^4*(k z)^2*(d z)^9)*(a0_2 z+(a0_0 z * (0/1 : ℝ) + a0_1 z * (0/1 : ℝ) + a0_2 z * (1/1 : ℝ) + a0_3 z * (0/1 : ℝ) + a0_4 z * (0/1 : ℝ) + a0_5 z * (1/1 : ℝ) + a0_6 z * (0/1 : ℝ) + a0_7 z * (0/1 : ℝ))) -
  (16*z^4*(b z)^2*(k z)^2/α)*(a0_0 z * av0_0_2 z + a0_1 z * av0_1_2 z + a0_2 z * av0_2_2 z + a0_3 z * av0_3_2 z + a0_4 z * av0_4_2 z + a0_5 z * av0_5_2 z + a0_6 z * av0_6_2 z + a0_7 z * av0_7_2 z)
theorem phys0_2 (z : ℝ) : Pclear z 0 14 = pc0_2 z := by
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    n0_2, msrow0, lamrow0, il0_2, ll0_2, left0_2, right0_2, sq0_2,
    arow0_at_14, vrow0_at_14, Matrix.one_apply]
  norm_num [pc0_2, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem tab0_2 (z : ℝ) : Q z 0 14 = B557.pev (B557.pget B557.P_g0 0 2) z / 9677875000000000 := by
  have hm : ∀ b : Fin 8, (0 ∈ idx b ∧ 14 ∈ idx b) ↔ b=0 := by decide
  unfold Q
  rw [Finset.sum_eq_single (0 : Fin 8)]
  · change B557.pev (B557.pget B557.P_g0 0 2) z / 9677875000000000 = _
    rfl
  · intro b _ hb
    exact if_neg (fun h => hb ((hm b).mp h))
  · intro h
    exact (h (Finset.mem_univ _)).elim
theorem poly0_2 (z : ℝ) : B557.pev (B557.pget B557.P_g0 0 2) z / 9677875000000000 = pc0_2 z := by
  unfold pc0_2
  simp only [a0_0_expand, a0_1_expand, a0_2_expand, a0_3_expand, a0_4_expand, a0_5_expand, a0_6_expand, a0_7_expand, v0_2_expand, av0_0_2_expand, av0_1_2_expand, av0_2_2_expand, av0_3_2_expand, av0_4_2_expand, av0_5_2_expand, av0_6_2_expand, av0_7_2_expand]
  norm_num [B557.pget, B557.P_g0, B557.dz, B557.pev, d, b, k, α, δ]
  ring
theorem ent0_2 (z : ℝ) : Q z 0 14 = Pclear z 0 14 := by
  rw [tab0_2, phys0_2, poly0_2]
theorem sq0_3 (z : ℝ) : (A48 z * A48 z) 0 16 = a0_0 z * av0_0_3 z + a0_1 z * av0_1_3 z + a0_2 z * av0_2_3 z + a0_3 z * av0_3_3 z + a0_4 z * av0_4_3 z + a0_5 z * av0_5_3 z + a0_6 z * av0_6_3 z + a0_7 z * av0_7_3 z := by
  rw [Matrix.mul_apply]
  simp only [arow0]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [af0_0_3, af0_1_3, af0_2_3, af0_3_3, af0_4_3, af0_5_3, af0_6_3, af0_7_3]
theorem right0_3 (z : ℝ) : (A48 z * Λ) 0 16 = a0_0 z * (0/1 : ℝ) + a0_1 z * (0/1 : ℝ) + a0_2 z * (0/1 : ℝ) + a0_3 z * (1/1 : ℝ) + a0_4 z * (0/1 : ℝ) + a0_5 z * (0/1 : ℝ) + a0_6 z * (-1/1 : ℝ) + a0_7 z * (0/1 : ℝ) := by
  rw [Matrix.mul_apply]
  simp only [arow0]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [lf0_0_3, lf0_1_3, lf0_2_3, lf0_3_3, lf0_4_3, lf0_5_3, lf0_6_3, lf0_7_3]
theorem left0_3 (z : ℝ) : (Λ * A48 z) 0 16 = a0_3 z := by
  simp only [Matrix.mul_apply, lamrow0]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact arow0_at_16 z
theorem n0_3 (z : ℝ) : rho (lift (ZPN209.litN (2*z) (b z))) 0 16 = (128/3:ℝ)*(b z)*z^3 := by
  change ((ZPN209.litN (2*z) (b z) 0 16 : ℝ) : ℂ).re = _
  simp only [Complex.ofReal_re]
  change ZPN209.litN (2*z) (1-z^2) 0 16 = _
  rw [supplier_N]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, b] <;> ring
theorem il0_3 : rho (Complex.I • ((1-Complex.I • Gc)*lift L)) 0 16 = 0 := by
  change ((Complex.I • ((1-Complex.I • Gc)*lift L)) 0 16).re = 0
  rw [il0]
  simp
theorem ll0_3 : rho (lift L * lift L) 0 16 = 0 := by
  change ((lift L * lift L) 0 16).re = 0
  rw [ll0]
  simp
noncomputable def pc0_3 (z : ℝ) : ℝ := 9*(d z)^20*((128/3:ℝ)*(b z)*z^3) + 16*α*z^2*(k z)^2*(d z)^18*0 +
  (α/4-δ)*(k z)^2*(d z)^20*0 +
  (4*z^2*(k z)^2*(d z)^9*(2*(d z)^2-16*z^2))*a0_3 z +
  (8*z^3*(b z)^2*(k z)^2*(d z)^8)*v0_3 z -
  (16*z^4*(k z)^2*(d z)^9)*(a0_3 z+(a0_0 z * (0/1 : ℝ) + a0_1 z * (0/1 : ℝ) + a0_2 z * (0/1 : ℝ) + a0_3 z * (1/1 : ℝ) + a0_4 z * (0/1 : ℝ) + a0_5 z * (0/1 : ℝ) + a0_6 z * (-1/1 : ℝ) + a0_7 z * (0/1 : ℝ))) -
  (16*z^4*(b z)^2*(k z)^2/α)*(a0_0 z * av0_0_3 z + a0_1 z * av0_1_3 z + a0_2 z * av0_2_3 z + a0_3 z * av0_3_3 z + a0_4 z * av0_4_3 z + a0_5 z * av0_5_3 z + a0_6 z * av0_6_3 z + a0_7 z * av0_7_3 z)
theorem phys0_3 (z : ℝ) : Pclear z 0 16 = pc0_3 z := by
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    n0_3, msrow0, lamrow0, il0_3, ll0_3, left0_3, right0_3, sq0_3,
    arow0_at_16, vrow0_at_16, Matrix.one_apply]
  norm_num [pc0_3, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem tab0_3 (z : ℝ) : Q z 0 16 = B557.pev (B557.pget B557.P_g0 0 3) z / 9677875000000000 := by
  have hm : ∀ b : Fin 8, (0 ∈ idx b ∧ 16 ∈ idx b) ↔ b=0 := by decide
  unfold Q
  rw [Finset.sum_eq_single (0 : Fin 8)]
  · change B557.pev (B557.pget B557.P_g0 0 3) z / 9677875000000000 = _
    rfl
  · intro b _ hb
    exact if_neg (fun h => hb ((hm b).mp h))
  · intro h
    exact (h (Finset.mem_univ _)).elim
theorem poly0_3 (z : ℝ) : B557.pev (B557.pget B557.P_g0 0 3) z / 9677875000000000 = pc0_3 z := by
  unfold pc0_3
  simp only [a0_0_expand, a0_1_expand, a0_2_expand, a0_3_expand, a0_4_expand, a0_5_expand, a0_6_expand, a0_7_expand, v0_3_expand, av0_0_3_expand, av0_1_3_expand, av0_2_3_expand, av0_3_3_expand, av0_4_3_expand, av0_5_3_expand, av0_6_3_expand, av0_7_3_expand]
  norm_num [B557.pget, B557.P_g0, B557.dz, B557.pev, d, b, k, α, δ]
  ring
theorem ent0_3 (z : ℝ) : Q z 0 16 = Pclear z 0 16 := by
  rw [tab0_3, phys0_3, poly0_3]
theorem sq0_4 (z : ℝ) : (A48 z * A48 z) 0 27 = a0_0 z * av0_0_4 z + a0_1 z * av0_1_4 z + a0_2 z * av0_2_4 z + a0_3 z * av0_3_4 z + a0_4 z * av0_4_4 z + a0_5 z * av0_5_4 z + a0_6 z * av0_6_4 z + a0_7 z * av0_7_4 z := by
  rw [Matrix.mul_apply]
  simp only [arow0]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [af0_0_4, af0_1_4, af0_2_4, af0_3_4, af0_4_4, af0_5_4, af0_6_4, af0_7_4]
theorem right0_4 (z : ℝ) : (A48 z * Λ) 0 27 = a0_0 z * (0/1 : ℝ) + a0_1 z * (0/1 : ℝ) + a0_2 z * (0/1 : ℝ) + a0_3 z * (0/1 : ℝ) + a0_4 z * (1/1 : ℝ) + a0_5 z * (0/1 : ℝ) + a0_6 z * (0/1 : ℝ) + a0_7 z * (0/1 : ℝ) := by
  rw [Matrix.mul_apply]
  simp only [arow0]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [lf0_0_4, lf0_1_4, lf0_2_4, lf0_3_4, lf0_4_4, lf0_5_4, lf0_6_4, lf0_7_4]
theorem left0_4 (z : ℝ) : (Λ * A48 z) 0 27 = a0_4 z := by
  simp only [Matrix.mul_apply, lamrow0]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact arow0_at_27 z
theorem n0_4 (z : ℝ) : rho (lift (ZPN209.litN (2*z) (b z))) 0 27 = 0 := by
  change -((ZPN209.litN (2*z) (b z) 0 3 : ℝ) : ℂ).im = 0
  simp only [Complex.ofReal_im, neg_zero]
theorem il0_4 : rho (Complex.I • ((1-Complex.I • Gc)*lift L)) 0 27 = 0 := by
  change -((Complex.I • ((1-Complex.I • Gc)*lift L)) 0 3).im = 0
  rw [il0]
  simp
theorem ll0_4 : rho (lift L * lift L) 0 27 = 0 := by
  change -((lift L * lift L) 0 3).im = 0
  rw [ll0]
  simp
noncomputable def pc0_4 (z : ℝ) : ℝ := 9*(d z)^20*(0) + 16*α*z^2*(k z)^2*(d z)^18*0 +
  (α/4-δ)*(k z)^2*(d z)^20*0 +
  (4*z^2*(k z)^2*(d z)^9*(2*(d z)^2-16*z^2))*a0_4 z +
  (8*z^3*(b z)^2*(k z)^2*(d z)^8)*v0_4 z -
  (16*z^4*(k z)^2*(d z)^9)*(a0_4 z+(a0_0 z * (0/1 : ℝ) + a0_1 z * (0/1 : ℝ) + a0_2 z * (0/1 : ℝ) + a0_3 z * (0/1 : ℝ) + a0_4 z * (1/1 : ℝ) + a0_5 z * (0/1 : ℝ) + a0_6 z * (0/1 : ℝ) + a0_7 z * (0/1 : ℝ))) -
  (16*z^4*(b z)^2*(k z)^2/α)*(a0_0 z * av0_0_4 z + a0_1 z * av0_1_4 z + a0_2 z * av0_2_4 z + a0_3 z * av0_3_4 z + a0_4 z * av0_4_4 z + a0_5 z * av0_5_4 z + a0_6 z * av0_6_4 z + a0_7 z * av0_7_4 z)
theorem phys0_4 (z : ℝ) : Pclear z 0 27 = pc0_4 z := by
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    n0_4, msrow0, lamrow0, il0_4, ll0_4, left0_4, right0_4, sq0_4,
    arow0_at_27, vrow0_at_27, Matrix.one_apply]
  norm_num [pc0_4, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem tab0_4 (z : ℝ) : Q z 0 27 = B557.pev (B557.pget B557.P_g0 0 4) z / 9677875000000000 := by
  have hm : ∀ b : Fin 8, (0 ∈ idx b ∧ 27 ∈ idx b) ↔ b=0 := by decide
  unfold Q
  rw [Finset.sum_eq_single (0 : Fin 8)]
  · change B557.pev (B557.pget B557.P_g0 0 4) z / 9677875000000000 = _
    rfl
  · intro b _ hb
    exact if_neg (fun h => hb ((hm b).mp h))
  · intro h
    exact (h (Finset.mem_univ _)).elim
theorem poly0_4 (z : ℝ) : B557.pev (B557.pget B557.P_g0 0 4) z / 9677875000000000 = pc0_4 z := by
  unfold pc0_4
  simp only [a0_0_expand, a0_1_expand, a0_2_expand, a0_3_expand, a0_4_expand, a0_5_expand, a0_6_expand, a0_7_expand, v0_4_expand, av0_0_4_expand, av0_1_4_expand, av0_2_4_expand, av0_3_4_expand, av0_4_4_expand, av0_5_4_expand, av0_6_4_expand, av0_7_4_expand]
  norm_num [B557.pget, B557.P_g0, B557.dz, B557.pev, d, b, k, α, δ]
  ring
theorem ent0_4 (z : ℝ) : Q z 0 27 = Pclear z 0 27 := by
  rw [tab0_4, phys0_4, poly0_4]
theorem sq0_5 (z : ℝ) : (A48 z * A48 z) 0 37 = a0_0 z * av0_0_5 z + a0_1 z * av0_1_5 z + a0_2 z * av0_2_5 z + a0_3 z * av0_3_5 z + a0_4 z * av0_4_5 z + a0_5 z * av0_5_5 z + a0_6 z * av0_6_5 z + a0_7 z * av0_7_5 z := by
  rw [Matrix.mul_apply]
  simp only [arow0]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [af0_0_5, af0_1_5, af0_2_5, af0_3_5, af0_4_5, af0_5_5, af0_6_5, af0_7_5]
theorem right0_5 (z : ℝ) : (A48 z * Λ) 0 37 = a0_0 z * (0/1 : ℝ) + a0_1 z * (0/1 : ℝ) + a0_2 z * (1/1 : ℝ) + a0_3 z * (0/1 : ℝ) + a0_4 z * (0/1 : ℝ) + a0_5 z * (1/1 : ℝ) + a0_6 z * (0/1 : ℝ) + a0_7 z * (0/1 : ℝ) := by
  rw [Matrix.mul_apply]
  simp only [arow0]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [lf0_0_5, lf0_1_5, lf0_2_5, lf0_3_5, lf0_4_5, lf0_5_5, lf0_6_5, lf0_7_5]
theorem left0_5 (z : ℝ) : (Λ * A48 z) 0 37 = a0_5 z := by
  simp only [Matrix.mul_apply, lamrow0]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact arow0_at_37 z
theorem n0_5 (z : ℝ) : rho (lift (ZPN209.litN (2*z) (b z))) 0 37 = 0 := by
  change -((ZPN209.litN (2*z) (b z) 0 13 : ℝ) : ℂ).im = 0
  simp only [Complex.ofReal_im, neg_zero]
theorem il0_5 : rho (Complex.I • ((1-Complex.I • Gc)*lift L)) 0 37 = 0 := by
  change -((Complex.I • ((1-Complex.I • Gc)*lift L)) 0 13).im = 0
  rw [il0]
  simp
theorem ll0_5 : rho (lift L * lift L) 0 37 = 0 := by
  change -((lift L * lift L) 0 13).im = 0
  rw [ll0]
  simp
noncomputable def pc0_5 (z : ℝ) : ℝ := 9*(d z)^20*(0) + 16*α*z^2*(k z)^2*(d z)^18*0 +
  (α/4-δ)*(k z)^2*(d z)^20*0 +
  (4*z^2*(k z)^2*(d z)^9*(2*(d z)^2-16*z^2))*a0_5 z +
  (8*z^3*(b z)^2*(k z)^2*(d z)^8)*v0_5 z -
  (16*z^4*(k z)^2*(d z)^9)*(a0_5 z+(a0_0 z * (0/1 : ℝ) + a0_1 z * (0/1 : ℝ) + a0_2 z * (1/1 : ℝ) + a0_3 z * (0/1 : ℝ) + a0_4 z * (0/1 : ℝ) + a0_5 z * (1/1 : ℝ) + a0_6 z * (0/1 : ℝ) + a0_7 z * (0/1 : ℝ))) -
  (16*z^4*(b z)^2*(k z)^2/α)*(a0_0 z * av0_0_5 z + a0_1 z * av0_1_5 z + a0_2 z * av0_2_5 z + a0_3 z * av0_3_5 z + a0_4 z * av0_4_5 z + a0_5 z * av0_5_5 z + a0_6 z * av0_6_5 z + a0_7 z * av0_7_5 z)
theorem phys0_5 (z : ℝ) : Pclear z 0 37 = pc0_5 z := by
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    n0_5, msrow0, lamrow0, il0_5, ll0_5, left0_5, right0_5, sq0_5,
    arow0_at_37, vrow0_at_37, Matrix.one_apply]
  norm_num [pc0_5, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem tab0_5 (z : ℝ) : Q z 0 37 = B557.pev (B557.pget B557.P_g0 0 5) z / 9677875000000000 := by
  have hm : ∀ b : Fin 8, (0 ∈ idx b ∧ 37 ∈ idx b) ↔ b=0 := by decide
  unfold Q
  rw [Finset.sum_eq_single (0 : Fin 8)]
  · change B557.pev (B557.pget B557.P_g0 0 5) z / 9677875000000000 = _
    rfl
  · intro b _ hb
    exact if_neg (fun h => hb ((hm b).mp h))
  · intro h
    exact (h (Finset.mem_univ _)).elim
theorem poly0_5 (z : ℝ) : B557.pev (B557.pget B557.P_g0 0 5) z / 9677875000000000 = pc0_5 z := by
  unfold pc0_5
  simp only [a0_0_expand, a0_1_expand, a0_2_expand, a0_3_expand, a0_4_expand, a0_5_expand, a0_6_expand, a0_7_expand, v0_5_expand, av0_0_5_expand, av0_1_5_expand, av0_2_5_expand, av0_3_5_expand, av0_4_5_expand, av0_5_5_expand, av0_6_5_expand, av0_7_5_expand]
  norm_num [B557.pget, B557.P_g0, B557.dz, B557.pev, d, b, k, α, δ]
  ring
theorem ent0_5 (z : ℝ) : Q z 0 37 = Pclear z 0 37 := by
  rw [tab0_5, phys0_5, poly0_5]
theorem sq0_6 (z : ℝ) : (A48 z * A48 z) 0 41 = a0_0 z * av0_0_6 z + a0_1 z * av0_1_6 z + a0_2 z * av0_2_6 z + a0_3 z * av0_3_6 z + a0_4 z * av0_4_6 z + a0_5 z * av0_5_6 z + a0_6 z * av0_6_6 z + a0_7 z * av0_7_6 z := by
  rw [Matrix.mul_apply]
  simp only [arow0]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [af0_0_6, af0_1_6, af0_2_6, af0_3_6, af0_4_6, af0_5_6, af0_6_6, af0_7_6]
theorem right0_6 (z : ℝ) : (A48 z * Λ) 0 41 = a0_0 z * (0/1 : ℝ) + a0_1 z * (0/1 : ℝ) + a0_2 z * (0/1 : ℝ) + a0_3 z * (-1/1 : ℝ) + a0_4 z * (0/1 : ℝ) + a0_5 z * (0/1 : ℝ) + a0_6 z * (1/1 : ℝ) + a0_7 z * (0/1 : ℝ) := by
  rw [Matrix.mul_apply]
  simp only [arow0]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [lf0_0_6, lf0_1_6, lf0_2_6, lf0_3_6, lf0_4_6, lf0_5_6, lf0_6_6, lf0_7_6]
theorem left0_6 (z : ℝ) : (Λ * A48 z) 0 41 = a0_6 z := by
  simp only [Matrix.mul_apply, lamrow0]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact arow0_at_41 z
theorem n0_6 (z : ℝ) : rho (lift (ZPN209.litN (2*z) (b z))) 0 41 = 0 := by
  change -((ZPN209.litN (2*z) (b z) 0 17 : ℝ) : ℂ).im = 0
  simp only [Complex.ofReal_im, neg_zero]
theorem il0_6 : rho (Complex.I • ((1-Complex.I • Gc)*lift L)) 0 41 = 0 := by
  change -((Complex.I • ((1-Complex.I • Gc)*lift L)) 0 17).im = 0
  rw [il0]
  simp
theorem ll0_6 : rho (lift L * lift L) 0 41 = 0 := by
  change -((lift L * lift L) 0 17).im = 0
  rw [ll0]
  simp
noncomputable def pc0_6 (z : ℝ) : ℝ := 9*(d z)^20*(0) + 16*α*z^2*(k z)^2*(d z)^18*0 +
  (α/4-δ)*(k z)^2*(d z)^20*0 +
  (4*z^2*(k z)^2*(d z)^9*(2*(d z)^2-16*z^2))*a0_6 z +
  (8*z^3*(b z)^2*(k z)^2*(d z)^8)*v0_6 z -
  (16*z^4*(k z)^2*(d z)^9)*(a0_6 z+(a0_0 z * (0/1 : ℝ) + a0_1 z * (0/1 : ℝ) + a0_2 z * (0/1 : ℝ) + a0_3 z * (-1/1 : ℝ) + a0_4 z * (0/1 : ℝ) + a0_5 z * (0/1 : ℝ) + a0_6 z * (1/1 : ℝ) + a0_7 z * (0/1 : ℝ))) -
  (16*z^4*(b z)^2*(k z)^2/α)*(a0_0 z * av0_0_6 z + a0_1 z * av0_1_6 z + a0_2 z * av0_2_6 z + a0_3 z * av0_3_6 z + a0_4 z * av0_4_6 z + a0_5 z * av0_5_6 z + a0_6 z * av0_6_6 z + a0_7 z * av0_7_6 z)
theorem phys0_6 (z : ℝ) : Pclear z 0 41 = pc0_6 z := by
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    n0_6, msrow0, lamrow0, il0_6, ll0_6, left0_6, right0_6, sq0_6,
    arow0_at_41, vrow0_at_41, Matrix.one_apply]
  norm_num [pc0_6, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem tab0_6 (z : ℝ) : Q z 0 41 = B557.pev (B557.pget B557.P_g0 0 6) z / 9677875000000000 := by
  have hm : ∀ b : Fin 8, (0 ∈ idx b ∧ 41 ∈ idx b) ↔ b=0 := by decide
  unfold Q
  rw [Finset.sum_eq_single (0 : Fin 8)]
  · change B557.pev (B557.pget B557.P_g0 0 6) z / 9677875000000000 = _
    rfl
  · intro b _ hb
    exact if_neg (fun h => hb ((hm b).mp h))
  · intro h
    exact (h (Finset.mem_univ _)).elim
theorem poly0_6 (z : ℝ) : B557.pev (B557.pget B557.P_g0 0 6) z / 9677875000000000 = pc0_6 z := by
  unfold pc0_6
  simp only [a0_0_expand, a0_1_expand, a0_2_expand, a0_3_expand, a0_4_expand, a0_5_expand, a0_6_expand, a0_7_expand, v0_6_expand, av0_0_6_expand, av0_1_6_expand, av0_2_6_expand, av0_3_6_expand, av0_4_6_expand, av0_5_6_expand, av0_6_6_expand, av0_7_6_expand]
  norm_num [B557.pget, B557.P_g0, B557.dz, B557.pev, d, b, k, α, δ]
  ring
theorem ent0_6 (z : ℝ) : Q z 0 41 = Pclear z 0 41 := by
  rw [tab0_6, phys0_6, poly0_6]
theorem sq0_7 (z : ℝ) : (A48 z * A48 z) 0 42 = a0_0 z * av0_0_7 z + a0_1 z * av0_1_7 z + a0_2 z * av0_2_7 z + a0_3 z * av0_3_7 z + a0_4 z * av0_4_7 z + a0_5 z * av0_5_7 z + a0_6 z * av0_6_7 z + a0_7 z * av0_7_7 z := by
  rw [Matrix.mul_apply]
  simp only [arow0]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [af0_0_7, af0_1_7, af0_2_7, af0_3_7, af0_4_7, af0_5_7, af0_6_7, af0_7_7]
theorem right0_7 (z : ℝ) : (A48 z * Λ) 0 42 = a0_0 z * (0/1 : ℝ) + a0_1 z * (-1/1 : ℝ) + a0_2 z * (0/1 : ℝ) + a0_3 z * (0/1 : ℝ) + a0_4 z * (0/1 : ℝ) + a0_5 z * (0/1 : ℝ) + a0_6 z * (0/1 : ℝ) + a0_7 z * (1/1 : ℝ) := by
  rw [Matrix.mul_apply]
  simp only [arow0]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [lf0_0_7, lf0_1_7, lf0_2_7, lf0_3_7, lf0_4_7, lf0_5_7, lf0_6_7, lf0_7_7]
theorem left0_7 (z : ℝ) : (Λ * A48 z) 0 42 = a0_7 z := by
  simp only [Matrix.mul_apply, lamrow0]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact arow0_at_42 z
theorem n0_7 (z : ℝ) : rho (lift (ZPN209.litN (2*z) (b z))) 0 42 = 0 := by
  change -((ZPN209.litN (2*z) (b z) 0 18 : ℝ) : ℂ).im = 0
  simp only [Complex.ofReal_im, neg_zero]
theorem il0_7 : rho (Complex.I • ((1-Complex.I • Gc)*lift L)) 0 42 = 0 := by
  change -((Complex.I • ((1-Complex.I • Gc)*lift L)) 0 18).im = 0
  rw [il0]
  simp
theorem ll0_7 : rho (lift L * lift L) 0 42 = 0 := by
  change -((lift L * lift L) 0 18).im = 0
  rw [ll0]
  simp
noncomputable def pc0_7 (z : ℝ) : ℝ := 9*(d z)^20*(0) + 16*α*z^2*(k z)^2*(d z)^18*0 +
  (α/4-δ)*(k z)^2*(d z)^20*0 +
  (4*z^2*(k z)^2*(d z)^9*(2*(d z)^2-16*z^2))*a0_7 z +
  (8*z^3*(b z)^2*(k z)^2*(d z)^8)*v0_7 z -
  (16*z^4*(k z)^2*(d z)^9)*(a0_7 z+(a0_0 z * (0/1 : ℝ) + a0_1 z * (-1/1 : ℝ) + a0_2 z * (0/1 : ℝ) + a0_3 z * (0/1 : ℝ) + a0_4 z * (0/1 : ℝ) + a0_5 z * (0/1 : ℝ) + a0_6 z * (0/1 : ℝ) + a0_7 z * (1/1 : ℝ))) -
  (16*z^4*(b z)^2*(k z)^2/α)*(a0_0 z * av0_0_7 z + a0_1 z * av0_1_7 z + a0_2 z * av0_2_7 z + a0_3 z * av0_3_7 z + a0_4 z * av0_4_7 z + a0_5 z * av0_5_7 z + a0_6 z * av0_6_7 z + a0_7 z * av0_7_7 z)
theorem phys0_7 (z : ℝ) : Pclear z 0 42 = pc0_7 z := by
  simp only [Pclear, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    n0_7, msrow0, lamrow0, il0_7, ll0_7, left0_7, right0_7, sq0_7,
    arow0_at_42, vrow0_at_42, Matrix.one_apply]
  norm_num [pc0_7, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
theorem tab0_7 (z : ℝ) : Q z 0 42 = B557.pev (B557.pget B557.P_g0 0 7) z / 9677875000000000 := by
  have hm : ∀ b : Fin 8, (0 ∈ idx b ∧ 42 ∈ idx b) ↔ b=0 := by decide
  unfold Q
  rw [Finset.sum_eq_single (0 : Fin 8)]
  · change B557.pev (B557.pget B557.P_g0 0 7) z / 9677875000000000 = _
    rfl
  · intro b _ hb
    exact if_neg (fun h => hb ((hm b).mp h))
  · intro h
    exact (h (Finset.mem_univ _)).elim
theorem poly0_7 (z : ℝ) : B557.pev (B557.pget B557.P_g0 0 7) z / 9677875000000000 = pc0_7 z := by
  unfold pc0_7
  simp only [a0_0_expand, a0_1_expand, a0_2_expand, a0_3_expand, a0_4_expand, a0_5_expand, a0_6_expand, a0_7_expand, v0_7_expand, av0_0_7_expand, av0_1_7_expand, av0_2_7_expand, av0_3_7_expand, av0_4_7_expand, av0_5_7_expand, av0_6_7_expand, av0_7_7_expand]
  norm_num [B557.pget, B557.P_g0, B557.dz, B557.pev, d, b, k, α, δ]
  ring
theorem ent0_7 (z : ℝ) : Q z 0 42 = Pclear z 0 42 := by
  rw [tab0_7, phys0_7, poly0_7]
end S57R656
