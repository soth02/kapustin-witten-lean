import GmFiniteCoordinateTerms190
import GmFiniteCoordinateMoving190
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace GmFiniteCoordinateCertificate190
noncomputable def value (m : ℕ) (x b u v w z : ℝ)
    (f : ℝ → ℝ) (e : Term) (t : ℝ) : ℝ :=
  (e.c : ℝ) * v^e.h1 * z^e.h2 *
    mono (m-e.k) e.p e.q e.s x b u v w z (iteratedDeriv e.k f) t
noncomputable def eval (m : ℕ) (x b u v w z : ℝ)
    (f : ℝ → ℝ) (L : List Term) (t : ℝ) : ℝ :=
  (L.map (fun e => value m x b u v w z f e t)).sum

set_option maxHeartbeats 800000 in
theorem value_hasDeriv (q0 s0 m : ℕ) (e : Term) (he : Valid q0 s0 m e)
    (x b u v w z t : ℝ) (hb : 0 ≤ b) (hr : 0 < (x+t)^2+b)
    (f : ℝ → ℝ)
    (hf : HasDerivAt (iteratedDeriv e.k f) (iteratedDeriv (e.k+1) f (R x b t))
      (R x b t)) :
    HasDerivAt (value m x b u v w z f e)
      (eval (m+1) x b u v w z f (children m e) t) t := by
  have hh := (moving_monomial (m-e.k) e.p e.q e.s x b u v w z t hb hr
    (iteratedDeriv e.k f) (iteratedDeriv (e.k+1) f (R x b t)) hf).const_mul
      ((e.c : ℝ)*v^e.h1*z^e.h2)
  apply hh.congr_deriv
  have hk := he.1
  have hsub : m+1-(e.k+1) = m-e.k := by omega
  have hsub' : m+1-e.k = m-e.k+1 := by omega
  simp only [eval, children, List.map_append, List.sum_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  split_ifs
  all_goals try simp_all only [not_lt, Nat.le_zero]
  all_goals simp [value, mono, hsub, hsub', pow_succ, Nat.cast_add,
      Int.cast_mul, Int.cast_neg]
  all_goals ring
end GmFiniteCoordinateCertificate190
