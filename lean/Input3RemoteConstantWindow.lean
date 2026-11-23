import Input3RemoteWindowJets
import Input3WrappedFourierSplit
open Set Filter GmOffDiagOverlap159 Input3SeparatedKernel Input3HorizontalScale Input3ContinuousWindow Input3HorizontalJets
open scoped BigOperators Topology
set_option autoImplicit false
noncomputable section
namespace Input3RemoteFloor

theorem weighted_finite (T : ℕ) (hT : 0<T) (f : Lattice→ℂ) :
    Summable (fun n => ‖window T n • f n‖) := by
  apply summable_of_ne_finset_zero (s:=Input3ContinuousWindow.box T)
  intro n hn;simp [window_zero hT hn]

theorem synth_finite (T : ℕ) (hT : 0<T) (f : Lattice→ℂ) (r : Fin 3→ℝ) :
    F216 (fun n => window T n • f n) r =
    ∑ n∈Input3ContinuousWindow.box T, (window T n:ℂ)*((1/216:ℂ)*(ephase r n*f n)) := by
  rw [F216,tsum_eq_sum (s:=Input3ContinuousWindow.box T) (fun n hn => by simp [window_zero hT hn]),Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  simp only [smul_eq_mul,Complex.real_smul];ring

theorem phase_six (j : Fin 3) (r : Fin 3→ℝ) (f : Lattice→ℂ)
    (hh : Summable (fun n => ‖f n‖)) (hd : Summable (fun n => ‖(diff j)^[6] f n‖))
    {c : ℝ} (hc : 0<c) (hp : c≤‖dj j r‖) :
    ‖F216 f r‖≤c⁻¹^6*(∑' n, ‖(diff j)^[6] f n‖) := by
  simpa using Input3WrappedFourier.split_bound j r (0:Lattice→ℂ) f (by simpa only [Pi.zero_apply,norm_zero] using (summable_zero : Summable (fun _ : Lattice => (0:ℝ)))) hh hd hc hp

theorem constant_mass : ∃ C : ℝ, 0<C ∧ ∀ {T : ℕ}, 32≤T → ∀ j : Fin 3,
    let f := fun n : Lattice => window T n • (1:ℂ)
    Summable (fun n => ‖(diff j)^[6] f n‖) ∧ (∑' n, ‖(diff j)^[6] f n‖)≤C*(T:ℝ)⁻¹^3 := by
  obtain ⟨K,hK,H⟩ := mask_jets_scale
  refine ⟨8*(64*K),by positivity,?_⟩
  intro T hT j f
  have ht : 0<(T:ℝ) := by exact_mod_cast (show 0<T by omega)
  apply Input3ScaledLattice.high_mass ht (by positivity : 0≤64*K) 2 _ (fun _ => norm_nonneg _)
  intro n
  let D := scale T n
  have hD : 0<D := by dsimp [D,scale];positivity
  change ‖(diff j)^[6] f n‖ ≤ 64*K*D⁻¹^6
  by_cases inside : ∀ k, |(n k:ℝ)|≤4*(T:ℝ)
  · have H' := H hT n inside j
    have e (t : ℝ) (_ : t∈Icc (0:ℝ) 6) (m : ℕ) (_ : m≤6) :
        ‖iteratedDeriv m (fun _ : ℝ => (1:ℂ)) t‖≤(1:ℝ)*D⁻¹^m := by
      have zero (k : ℕ) : iteratedDeriv (k+1) (fun _ : ℝ => (1:ℂ))=fun _ => 0 := by
        induction k with
        | zero => ext v;rw [iteratedDeriv_succ,iteratedDeriv_zero,deriv_const]
        | succ k ih => rw [iteratedDeriv_succ,ih];funext v;exact deriv_const _ _
      cases m with
      | zero => simp
      | succ k => rw [zero,norm_zero];positivity
    have P := Input3FourierProduct.six_product (maskCurve T n j) (fun _ => (1:ℂ))
      (fun t _ => (H' t).1) (fun _ _ => contDiffAt_const) hK.le (inv_nonneg.mpr hD.le) (fun t _ => (H' t).2) e
    apply transport f n j (fun u => maskCurve T n j u • (1:ℂ)) (by positivity)
    · intro k _;rw [←mask_sample]
    · exact fun t _ => ((H' t).1).smul contDiffAt_const
    · exact fun t ht => (P t ht).trans_eq (by ring)
  · push_neg at inside
    have hn := stencil_bound f n j 6 (A:=0) (by intro k hk;dsimp only [f];rw [mask_out hT n j inside k hk,zero_smul,norm_zero])
    exact hn.trans (by simp;positivity)

theorem constant_window {c : ℝ} (hc : 0<c) : ∃ C : ℝ, 0<C ∧ ∀ {T : ℕ}, 32≤T →
    ∀ (j : Fin 3) (r : Fin 3→ℝ), c≤‖dj j r‖ →
    ‖∑ n∈Input3ContinuousWindow.box T, (window T n:ℂ)*((1/216:ℂ)*ephase r n)‖ ≤ C*(T:ℝ)⁻¹^3 := by
  obtain ⟨A,hA,H⟩ := constant_mass
  refine ⟨c⁻¹^6*A,by positivity,?_⟩
  intro T hT j r hp
  let f := fun n : Lattice => window T n • (1:ℂ)
  obtain ⟨hs,hd⟩ := H hT j
  have hx := phase_six j r f (weighted_finite T (by omega) _) hs hc hp
  have eq := synth_finite T (by omega) (fun _ => (1:ℂ)) r
  simp only [mul_one] at eq
  rw [←eq]
  exact hx.trans ((mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq (by ring))

end Input3RemoteFloor
