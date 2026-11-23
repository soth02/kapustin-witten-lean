import Input3SymmetricFrequencyWindow
import Input3CutHighDifference
open Set GmOffDiagOverlap159 Input3SeparatedKernel Input3HorizontalScale Input3FrequencyCutoff Input3ContinuousWindow
open scoped BigOperators
set_option autoImplicit false
noncomputable section
namespace Input3RemoteFloor

noncomputable def maskCurve (T : ℕ) (n : Lattice) (j : Fin 3) (t : ℝ) : ℝ :=
   (∏ k ∈ Finset.univ.erase j, scaled T (n k:ℝ))*scaled T ((n j:ℝ)+t)

theorem mask_sample (T : ℕ) (n : Lattice) (j : Fin 3) (k : ℕ) :
    window T (n+k • ej j)=maskCurve T n j k := by
  classical
  rw [window,←Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  unfold maskCurve
  congr 1
  · apply Finset.prod_congr rfl
    intro l hl
    rw [Input3CutoffStencil.shifted_coord,coord,if_neg (Finset.mem_erase.mp hl).1,add_zero]
  · rw [Input3CutoffStencil.shifted_coord,coord,if_pos rfl]

theorem mask_out {T : ℕ} (ht : 32≤T) (n : Lattice) (j : Fin 3)
    (h : ∃ k, 4*(T:ℝ) < |(n k:ℝ)|) (a : ℕ) (ha : a≤6) : window T (n+a • ej j)=0 := by
  apply window_zero (by omega)
  intro hb
  obtain ⟨k,hk⟩ := h
  have h' : |((n+a • ej j) k:ℝ)|≤2*(T:ℝ) := by exact_mod_cast box_iff.mp hb k
  rw [Input3CutoffStencil.shifted_coord] at h'
  have h1 := (axis_motion n j (t:=a) ⟨Nat.cast_nonneg _,by exact_mod_cast ha⟩ k).1
  have ht' : (32:ℝ)≤T := by exact_mod_cast ht
  linarith

theorem mask_jets : ∃ K : ℝ, 0<K ∧ ∀ {T : ℕ}, 0<T → ∀ (n : Lattice) (j : Fin 3) (t : ℝ),
    ContDiffAt ℝ 6 (maskCurve T n j) t ∧ ∀ m : ℕ, m≤6 →
      |iteratedDeriv m (maskCurve T n j) t|≤K*(T:ℝ)⁻¹^m := by
  choose B hB hjet using jet_bounded
  let K := 1+∑ m∈Finset.range 7,B m
  have hK : 0<K := by dsimp [K];linarith [Finset.sum_nonneg (s:=Finset.range 7) (fun m _ => hB m)]
  refine ⟨K,hK,?_⟩
  intro T hT n j t
  let P := ∏ k∈Finset.univ.erase j, scaled T (n k:ℝ)
  have hP : 0≤P := Finset.prod_nonneg fun _ _ => bump.nonneg
  have hp : P≤1 := Finset.prod_le_one (fun _ _ => bump.nonneg) (fun _ _ => bump.le_one)
  let v := fun u : ℝ => scaled T ((n j:ℝ)+u)
  have hd : ContDiff ℝ 6 v := bump.contDiff.comp (contDiff_const.mul (contDiff_const.add contDiff_id))
  refine ⟨contDiffAt_const.mul hd.contDiffAt,?_⟩
  intro m hm
  change |iteratedDeriv m (fun u => P*v u) t|≤_
  rw [iteratedDeriv_const_mul ((hd.contDiffAt (x:=t)).of_le (by exact_mod_cast hm)),abs_mul,abs_of_nonneg hP]
  apply (mul_le_of_le_one_left (abs_nonneg _) hp).trans
  dsimp only [v];rw [iteratedDeriv_comp_const_add];change |iteratedDeriv m (scaled T) ((n j:ℝ)+t)|≤_
  unfold scaled
  have ht : 0<(T:ℝ) := by exact_mod_cast hT
  rw [iteratedDeriv_comp_const_mul (bump.contDiff (n:=m)),abs_mul,abs_of_nonneg (pow_nonneg (inv_nonneg.mpr ht.le) m),mul_comm K]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (inv_nonneg.mpr ht.le) _)
  have lo := Finset.single_le_sum (f:=B) (fun a _ => hB a) (Finset.mem_range.mpr (show m<7 by omega))
  exact (hjet m _).trans (by dsimp [K];linarith)

theorem mask_jets_scale : ∃ K : ℝ, 0<K ∧ ∀ {T : ℕ}, 32≤T → ∀ n : Lattice,
    (∀ k, |(n k:ℝ)|≤4*(T:ℝ)) → ∀ j t, ContDiffAt ℝ 6 (maskCurve T n j) t ∧
      ∀ m : ℕ, m≤6 → |iteratedDeriv m (maskCurve T n j) t|≤K*(scale T n)⁻¹^m := by
  obtain ⟨B,hB,H⟩ := mask_jets
  refine ⟨B*14^6,by positivity,?_⟩
  intro T ht n hn j t
  have ht' : (32:ℝ)≤T := by exact_mod_cast ht
  have ht0 : (0:ℝ)<T := by linarith
  let D := scale T n
  have hD : 0<D := by dsimp [D,scale];positivity
  have h := H (by omega : 0<T) n j t
  refine ⟨h.1,fun m hm => (h.2 m hm).trans ?_⟩
  have hi : (T:ℝ)⁻¹≤14*D⁻¹ := by
    rw [←one_div,←div_eq_mul_inv];exact (div_le_div_iff₀ ht0 hD).mpr (by have hh := transition ht' hn;linarith)
  have hp := pow_le_pow_left₀ (inv_nonneg.mpr ht0.le) hi m
  rw [mul_pow] at hp
  have hu := hp.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤14) hm) (by positivity))
  exact (mul_le_mul_of_nonneg_left hu hB.le).trans_eq (by ring)

theorem stencil_bound (f : Lattice→ℂ) (n : Lattice) (j : Fin 3) (b : ℕ) {A : ℝ}
    (h : ∀ k : ℕ, k≤b → ‖f (n+k • ej j)‖≤A) : ‖(diff j)^[b] f n‖≤2^b*A := by
  induction b generalizing f n A with
  | zero => simpa using h 0 le_rfl
  | succ b ih =>
    rw [Function.iterate_succ_apply]
    have hh (k : ℕ) (hk : k≤b) : ‖diff j f (n+k • ej j)‖≤2*A := by
      change ‖f (n+k • ej j+ej j)-f (n+k • ej j)‖≤_
      have eq : n+k • ej j+ej j=n+(k+1) • ej j := by rw [succ_nsmul,add_assoc]
      rw [eq]
      exact (norm_sub_le ..).trans ((add_le_add (h (k+1) (by omega)) (h k (by omega))).trans_eq (by ring))
    exact (ih _ _ hh).trans_eq (by ring)

end Input3RemoteFloor
