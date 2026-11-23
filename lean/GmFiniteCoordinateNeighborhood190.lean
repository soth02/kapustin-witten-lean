import GmFiniteCoordinateExpansion190
set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped Topology
namespace GmFiniteCoordinateCertificate190
theorem eval_hasDeriv (q0 s0 m : ℕ) (L : List Term)
    (hL : ∀ e ∈ L, Valid q0 s0 m e)
    (x b u v w z t : ℝ) (hb : 0 ≤ b) (hr : 0 < (x+t)^2+b)
    (f : ℝ → ℝ)
    (hf : ∀ e ∈ L, HasDerivAt (iteratedDeriv e.k f)
      (iteratedDeriv (e.k+1) f (R x b t)) (R x b t)) :
    HasDerivAt (eval m x b u v w z f L)
      (eval (m+1) x b u v w z f (L.flatMap (children m)) t) t := by
  induction L with
  | nil => simpa [eval] using hasDerivAt_const t (0:ℝ)
  | cons e L ih =>
    have h1 := value_hasDeriv q0 s0 m e (hL e (by simp)) x b u v w z t hb hr f
      (hf e (by simp))
    have h2 := ih (fun d hd => hL d (by simp [hd])) (fun d hd => hf d (by simp [hd]))
    simpa [eval, List.map_append, List.sum_append] using h1.add h2

theorem neighborhood_identity (q0 s0 : ℕ) (x b u v w z : ℝ)
    (hb : 0 ≤ b) (hr : 0 < x^2+b) (f : ℝ → ℝ)
    (hf : ContDiffAt ℝ 6 f (R x b 0)) :
    ∃ I : Set ℝ, IsOpen I ∧ (0:ℝ) ∈ I ∧
      ∀ m : ℕ, m ≤ 6 → ∀ t ∈ I,
        iteratedDeriv m (mono 0 0 q0 s0 x b u v w z f) t =
          eval m x b u v w z f (terms q0 s0 m) t := by
  obtain ⟨U,hU,hfU⟩ := hf.contDiffOn (m := 6) le_rfl (by norm_num)
  obtain ⟨W,hWU,hW,hrW⟩ := mem_nhds_iff.mp hU
  have hfW := hfU.mono hWU
  have hcont : Continuous (fun t : ℝ => (x+t)^2+b) := by fun_prop
  have hR : Continuous (R x b) := hcont.sqrt
  let I : Set ℝ := {t | 0 < (x+t)^2+b} ∩ (R x b) ⁻¹' W
  have hI : IsOpen I := (isOpen_lt continuous_const hcont).inter (hW.preimage hR)
  have h0 : (0:ℝ) ∈ I := by exact ⟨by simpa using hr,hrW⟩
  refine ⟨I,hI,h0,?_⟩
  intro m
  induction m with
  | zero => intro hm t ht; simp [eval,value,terms,mono]
  | succ m ih =>
    intro hm t ht
    have hEq : iteratedDeriv m (mono 0 0 q0 s0 x b u v w z f) =ᶠ[nhds t]
        eval m x b u v w z f (terms q0 s0 m) := by
      filter_upwards [hI.mem_nhds ht] with y hy
      exact ih (by omega) y hy
    have hd := eval_hasDeriv q0 s0 m (terms q0 s0 m)
      (fun e he => terms_valid q0 s0 m e he) x b u v w z t hb ht.1 f
      (fun e he => jet_on_open W f hW hfW e.k
        (by have hk := (terms_valid q0 s0 m e he).1; omega) (R x b t) ht.2)
    rw [iteratedDeriv_succ, hEq.deriv_eq, hd.deriv]
    rfl
end GmFiniteCoordinateCertificate190
