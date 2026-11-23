import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Basic
set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped Topology
open Filter
namespace GmAffineScalar192

lemma cast_hd (x : ℝ) : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := by
  simpa using Complex.ofRealCLM.hasFDerivAt.hasDerivAt

lemma cast_cd (n : WithTop ℕ∞) (x : ℝ) :
    ContDiffAt ℝ n (fun t : ℝ => (t : ℂ)) x :=
  Complex.ofRealCLM.contDiff.contDiffAt

lemma deriv_cd (n : ℕ) (f : ℝ → ℂ) (x : ℝ)
    (hf : ContDiffAt ℝ (n + 1) f x) : ContDiffAt ℝ n (deriv f) x := by
  exact (hf.fderiv_right (by simp)).clm_apply contDiffAt_const

lemma const_mul_jet (n : ℕ) (c : ℂ) (f : ℝ → ℂ) :
    iteratedDeriv n (fun t => c * f t) = fun t => c * iteratedDeriv n f t := by
  induction n with
  | zero => simp
  | succ n ih => rw [iteratedDeriv_succ, ih, deriv_const_mul_field', iteratedDeriv_succ]

lemma first (f : ℝ → ℂ) (a b : ℂ) (x : ℝ) (hf : DifferentiableAt ℝ f x) :
    deriv (fun t : ℝ => (a + (t : ℂ) * b) * f t) x =
      b * f x + (a + (x : ℂ) * b) * deriv f x := by
  simpa using (((cast_hd x).mul_const b).const_add a |>.mul hf.hasDerivAt).deriv

lemma affine_all (n : ℕ) (f : ℝ → ℂ) (a b : ℂ) (x : ℝ)
    (hf : ContDiffAt ℝ (n + 1) f x) :
    iteratedDeriv (n + 1) (fun t : ℝ => (a + (t : ℂ) * b) * f t) x =
      (a + (x : ℂ) * b) * iteratedDeriv (n + 1) f x +
        ((n + 1 : ℕ) : ℂ) * b * iteratedDeriv n f x := by
  induction n generalizing f x with
  | zero =>
    simpa [iteratedDeriv_one, iteratedDeriv_zero, add_comm] using
      first f a b x (hf.differentiableAt (by simp))
  | succ n ih =>
    have he : deriv (fun t : ℝ => (a + (t : ℂ) * b) * f t) =ᶠ[𝓝 x]
        (fun t => b * f t + (a + (t : ℂ) * b) * deriv f t) := by
      filter_upwards [hf.eventually (by simp)] with t ht
      exact first f a b t (ht.differentiableAt (by simp))
    have hd := deriv_cd (n + 1) f x hf
    have hlow : ContDiffAt ℝ (n + 1) f x := hf.of_le (by exact_mod_cast Nat.le_succ (n + 1))
    rw [iteratedDeriv_succ', he.iteratedDeriv_eq (n + 1)]
    have hc : ContDiffAt ℝ (n + 1) (fun t => b * f t) x := contDiffAt_const.mul hlow
    have ha : ContDiffAt ℝ (n + 1) (fun t : ℝ => (a + (t : ℂ) * b) * deriv f t) x :=
      (contDiffAt_const.add ((cast_cd _ x).mul contDiffAt_const)).mul hd
    rw [show (fun t => b * f t + (a + (t : ℂ) * b) * deriv f t) =
        (fun t => b * f t) + (fun t : ℝ => (a + (t : ℂ) * b) * deriv f t) from rfl,
      iteratedDeriv_add (n := n + 1) hc ha, const_mul_jet, ih (deriv f) x hd]
    simp only [← iteratedDeriv_succ', Nat.cast_add, Nat.cast_one]
    ring

theorem affine_sixjet
    (f : ℝ → ℂ) (a b : ℂ) (x : ℝ)
    (hf : ContDiffAt ℝ 6 f x) (m : ℕ)
    (hm : 1 ≤ m) (hm6 : m ≤ 6) :
    iteratedDeriv m (fun t : ℝ => (a + (t : ℂ) * b) * f t) x =
      (a + (x : ℂ) * b) * iteratedDeriv m f x +
        (m : ℂ) * b * iteratedDeriv (m - 1) f x := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  simpa using affine_all n f a b x (hf.of_le (by exact_mod_cast hm6))
end GmAffineScalar192
