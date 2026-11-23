import Input3RemoteBlockJets
import SegmentHelpers224
open GmOffDiagSym159 GmAffineEntrySumNorm1301 GmActualFiveRows211
open scoped BigOperators
set_option autoImplicit false
noncomputable section
namespace Input3RemoteFloor

def RowJet (r B : ℝ) (K : ℝ→M24) : Prop :=
  (∀ p q, ContDiffAt ℝ 6 (fun t => K t p q) 0) ∧ ∀ m : ℕ, m≤6 → N (J m K)≤B*r⁻¹^m

theorem RowJet.add {r B D : ℝ} {K L : ℝ→M24} (h : RowJet r B K) (g : RowJet r D L) :
    RowJet r (B+D) (fun t => K t+L t) := by
  refine ⟨fun p q => (h.1 p q).add (g.1 p q),fun m hm => ?_⟩
  have eq : J m (fun t => K t+L t)=J m K+J m L := by
    ext p q
    exact iteratedDeriv_add ((h.1 p q).of_le (by exact_mod_cast hm)) ((g.1 p q).of_le (by exact_mod_cast hm))
  rw [eq,add_mul]
  exact (N_add _ _).trans (add_le_add (h.2 m hm) (g.2 m hm))

theorem RowJet.mono {r B D : ℝ} {K : ℝ→M24} (hr : 0≤r) (h : RowJet r B K) (hBD : B≤D) :
    RowJet r D K := ⟨h.1,fun m hm => (h.2 m hm).trans (mul_le_mul_of_nonneg_right hBD (pow_nonneg (inv_nonneg.mpr hr) m))⟩

theorem RowJet.affine {r B L : ℝ} {K : ℝ→M24} (hr : 1≤r) (hB : 0≤B) (hL : 0≤L)
    (h : RowJet r B K) (U V : M24) (hU : N U≤L*r) (hV : N V≤L) :
    RowJet r (7*L*B*r) (fun t => (U+(t:ℂ) • V)*K t) := by
  refine ⟨affine_row_smooth U V K h.1,fun m hm => ?_⟩
  have H := affine_row_bound r B 1 L hr hB zero_le_one hL U V K h.1 (fun k hk => (h.2 k hk).trans_eq (mul_one _).symm) hU hV m hm
  simpa only [mul_one,mul_assoc] using H

theorem shifted_affine {r y z C D : ℝ} (hr : 1≤r) (hy : 0<y) (hz : 0<z) (hzy : z≤y)
    (hC : 0<C) (hD : 0<D) (K : ℝ→M24) (Z U A B : M24)
    (HK : RowJet r C K) (HZ : RowJet r (C*(z*r)) (fun t => K t-Z))
    (hU : N U≤D) (hA : N A≤D*y*r) (hB : N B≤D*y) :
    RowJet r (14*D*C*(y*r)) (fun t => (U+A+(t:ℂ) • B)*K t-U*Z) := by
  have hr0 : 0<r := lt_of_lt_of_le zero_lt_one hr
  have l := HZ.affine hr (by positivity) (div_nonneg hD.le hr0.le) U 0
    (by simpa only [div_mul_cancel₀ D hr0.ne'] using hU) (by simp [N]; positivity)
  simp only [smul_zero,add_zero] at l
  have h := HK.affine hr hC.le (mul_nonneg hD.le hy.le) A B hA hB
  have e : (fun t : ℝ => (U+A+(t:ℂ) • B)*K t-U*Z) =
      fun t => U*(K t-Z)+(A+(t:ℂ) • B)*K t := by
    funext t;simp only [Matrix.mul_sub,add_mul];abel
  rw [e]
  apply (l.add h).mono hr0.le
  have H : 7*(D/r)*(C*(z*r))*r=7*D*C*z*r := by field_simp;ring
  rw [H]
  nlinarith only [mul_le_mul_of_nonneg_right hzy (show 0≤7*D*C*r by positivity)]

end Input3RemoteFloor
