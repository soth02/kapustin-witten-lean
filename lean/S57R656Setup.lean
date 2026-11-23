import S57R656Base
set_option autoImplicit false
open KWCPhys363 CPhysOutputHermitianSymmetries134
open scoped Matrix BigOperators
namespace S57R656
theorem rn00 (z : ℝ) : rho (lift (ZPN209.litN (2*z) (b z))) 0 0 = 2*(b z)^4 := by
  change ((ZPN209.litN (2*z) (b z) 0 0 : ℝ) : ℂ).re = _
  simp only [Complex.ofReal_re]
  simpa [b] using supplier_N z 0

theorem il0 (t : Fin 24) :
    (Complex.I • ((1 - Complex.I • Gc) * lift L)) 0 t = 0 := by
  have hg : (Gc * lift L) 0 t = 0 := by
    simp [Matrix.mul_apply, Gc, gr0]
  have hl : (lift L) 0 t = 0 := by
    change (L 0 t : ℂ) = 0
    rw [lr0]
    rfl
  have hp : ((1 - Complex.I • Gc) * lift L) 0 t = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
    change (lift L) 0 t - Complex.I * (Gc * lift L) 0 t = 0
    rw [hl, hg]
    simp
  change Complex.I * _ = 0
  rw [hp]
  simp

theorem ll0 (t : Fin 24) : (lift L * lift L) 0 t = 0 := by
  simp [Matrix.mul_apply, lift, lr0]

theorem ril00 : rho (Complex.I • ((1-Complex.I • Gc)*lift L)) 0 0 = 0 := by
  change ((Complex.I • ((1-Complex.I • Gc)*lift L)) 0 0).re = 0
  rw [il0]; rfl
theorem rll00 : rho (lift L * lift L) 0 0 = 0 := by
  change ((lift L * lift L) 0 0).re = 0
  rw [ll0]; rfl

theorem q00 (z : ℝ) : Q z 0 0 =
    B557.pev (B557.pget B557.P_g0 0 0) z / 9677875000000000 := by
  have hm : ∀ g : Fin 8, (0 ∈ idx g ∧ 0 ∈ idx g) ↔ g = 0 := by decide
  unfold Q
  rw [Finset.sum_eq_single (0 : Fin 8)]
  · change B557.pev (B557.pget B557.P_g0 0 0) z / 9677875000000000 = _
    rfl
  · intro g _ hg
    have hn : ¬ (0 ∈ idx g ∧ 0 ∈ idx g) := fun h => hg ((hm g).mp h)
    exact if_neg hn
  · intro h
    exact (h (Finset.mem_univ _)).elim
end S57R656
