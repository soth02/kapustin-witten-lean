import Input3HorizontalSynthesis

open scoped BigOperators
open Input3SeparatedKernel GmOffDiagOverlap159 Input3HorizontalKernel Input3WrappedFourier
set_option autoImplicit false
noncomputable section
namespace Input3GradientSynthesis

/-- Exact linear-multiplier commutator for the actual forward lattice difference. -/
theorem difference_linear (j : Fin 3) (v f : Lattice → ℂ) (c : ℂ)
    (hv : ∀ n, v (n+ej j) = v n+c) (m : ℕ) (n : Lattice) :
    (diff j)^[m+1] (fun k => v k*f k) n =
      (v n+(m+1:ℕ)*c)*(diff j)^[m+1] f n + ((m+1:ℕ):ℂ)*c*(diff j)^[m] f n := by
  induction m generalizing n with
  | zero =>
    simp only [Nat.zero_add,Nat.cast_one,one_mul,Function.iterate_one,Function.iterate_zero_apply,diff]
    rw [hv]; ring
  | succ m ih =>
    have expand (g : Lattice → ℂ) (a : ℕ) :
        (diff j)^[a+1] g n = (diff j)^[a] g (n+ej j)-(diff j)^[a] g n := by
      rw [Function.iterate_succ_apply']; rfl
    rw [expand (fun k => v k*f k) (m+1),ih (n+ej j),ih n,hv,expand f (m+1)]
    have e := expand f m
    push_cast
    linear_combination -((m:ℂ)+1)*c*e

theorem phase_summable (r : Fin 3 → ℝ) {f : Lattice → ℂ} (hf : Summable (fun n => ‖f n‖)) :
    Summable fun n => ephase r n • f n :=
  Summable.of_norm_bounded _ hf (fun n => by rw [norm_smul,Input3SeparatedKernel.phase_norm,one_mul])

theorem linear_synth (j : Fin 3) (r : Fin 3 → ℝ) (v f : Lattice → ℂ) (c : ℂ)
    (hv : ∀ n, v (n+ej j) = v n+c)
    (hf : Summable (fun n => ‖f n‖)) (hvf : Summable (fun n => ‖v n*f n‖))
    (h6 : Summable (fun n => ‖(diff j)^[6] f n‖))
    (hW : Summable (fun n => ‖(v n+6*c)*(diff j)^[6] f n‖))
    {h : ℝ} (h0 : 0<h) (hph : h ≤ ‖dj j r‖) :
    ‖F216 (fun n => v n*f n) r‖ ≤ h⁻¹^6*(∑' n, ‖(v n+6*c)*(diff j)^[6] f n‖)+
        6*‖c‖*h⁻¹^7*(∑' n, ‖(diff j)^[6] f n‖) := by
  let b := fun n => v n*f n
  let W := fun n => (v n+6*c)*(diff j)^[6] f n
  let S := ∑' n, ‖(diff j)^[6] f n‖
  let T := ∑' n, ‖W n‖
  let d := dj j r
  have hd : d≠0 := norm_ne_zero_iff.mp (lt_of_lt_of_le h0 hph).ne'
  have h5 := iter_step159 j r 5 f (phase_summable r hf)
  have h6f := (iter_step159 j r 6 f (phase_summable r hf)).2
  have hb := (iter_step159 j r 6 b (phase_summable r hvf)).2
  have hsumW : Summable (fun n => ephase r n*W n) := phase_summable r hW
  have hh : (diff j)^[6] b = fun n => W n+(6*c)*((diff j)^[5] f n) := by
    funext n; exact difference_linear j v f c hv 5 n
  have heq : F216 ((diff j)^[6] b) r = F216 W r+(6*c)*F216 ((diff j)^[5] f) r := by
    rw [hh]
    unfold F216
    simp only [smul_eq_mul,mul_add]
    have E n : ephase r n*((6*c)*(diff j)^[5] f n) = (6*c)*(ephase r n*(diff j)^[5] f n) := by ring
    simp_rw [E]
    change Summable (fun n => ephase r n*(diff j)^[5] f n) ∧ _ at h5
    rw [hsumW.tsum_add (h5.1.mul_left (6*c)),tsum_mul_left]
    ring
  change F216 ((diff j)^[6] b) r = d^6*F216 b r at hb
  change F216 ((diff j)^[6] f) r = d^6*F216 f r at h6f
  have h5f : F216 ((diff j)^[5] f) r = d^5*F216 f r := h5.2
  have hval : F216 b r = (d⁻¹)^6*F216 W r+(6*c)*(d⁻¹)^7*F216 ((diff j)^[6] f) r := by
    rw [hb,h5f] at heq
    rw [h6f]; field_simp [hd] at heq ⊢
    linear_combination d^7*heq
  change ‖F216 b r‖ ≤ h⁻¹^6*T+6*‖c‖*h⁻¹^7*S
  rw [hval]
  apply (norm_add_le _ _).trans
  have hi : ‖d⁻¹‖ ≤ h⁻¹ := by rw [norm_inv]; exact (inv_le_inv₀ (norm_pos_iff.mpr hd) h0).mpr hph
  have hT := synth_bound r W hW
  have hS := synth_bound r ((diff j)^[6] f) h6
  simp only [norm_mul,norm_pow]
  rw [show ‖(6:ℂ)‖ = (6:ℝ) by norm_num]
  gcongr

end Input3GradientSynthesis
