import Geometry371

noncomputable section
set_option autoImplicit false
namespace KWXNorm371
open Set Filter
open scoped Topology
open KWTargetPerturbation
open KWFprime255

noncomputable def V (f : Point → St) : ℝ := sSup (VSet f)
noncomputable def H (f : Point → St) : ℝ := sSup (HSet f)
noncomputable def N (f : Point → St) : ℝ := V f + H f

theorem N_eq_NN (f : Point → St) : N f = NN f := rfl
theorem literal_carrier : Xprime = {q : KWHmu396.HmuQ 0 0 // KWXprimeU1.XPred q} := rfl

theorem projector_correspondence (v : Fin 24 → ℝ) :
    KWXprimeU0.flat (KWXprimeU0.PiPlus (KWXprimeU0.flat.symm v)) =
      (1/2 : ℝ) • (v + (1/6 : ℝ) • ((7 : ℝ) • KWXprimeU0.AcoordL v -
        KWXprimeU0.AcoordL (KWXprimeU0.AcoordL (KWXprimeU0.AcoordL v)))) :=
  KWXprimeU0.PiPlus_flat v

theorem V_nonneg {f : Point → St} (hb : BddAbove (VSet f)) : 0 ≤ V f :=
  sSup_VSet_nonneg hb
theorem H_nonneg {f : Point → St} (hb : BddAbove (HSet f)) : 0 ≤ H f :=
  sSup_HSet_nonneg hb
theorem V_le {f : Point → St} {a : ℝ} (ha : 0 ≤ a)
    (hf : ∀ p ∈ Q, ‖f p‖ ≤ a) : V f ≤ a := by
  apply csSup_le (show (VSet f).Nonempty from ⟨0, Set.mem_insert _ _⟩)
  rintro r (rfl | ⟨p, hp, rfl⟩)
  · exact ha
  · exact hf p hp
theorem H_le {f : Point → St} {a : ℝ} (ha : 0 ≤ a)
    (hf : ∀ p ∈ Q, ∀ q ∈ Q, 0 < dist p q → dist p q ≤ p 3 / 2 →
      ‖f p - f q‖ / (dist p q / p 3) ^ (1/3 : ℝ) ≤ a) : H f ≤ a := by
  apply csSup_le (show (HSet f).Nonempty from ⟨0, Set.mem_insert _ _⟩)
  rintro r (rfl | ⟨p, hp, q, hq, hd0, hd, rfl⟩)
  · exact ha
  · exact hf p hp q hq hd0 hd
theorem value_le_V {f : Point → St} (hb : BddAbove (VSet f)) {p : Point}
    (hp : p ∈ Q) : ‖f p‖ ≤ V f :=
  le_csSup hb (Set.mem_insert_of_mem _ ⟨p, hp, rfl⟩)
theorem pair_le_H {f : Point → St} (hb : BddAbove (HSet f))
    {p q : Point} (hp : p ∈ Q) (hq : q ∈ Q)
    (hd0 : 0 < dist p q) (hd : dist p q ≤ p 3 / 2) :
    ‖f p - f q‖ / (dist p q / p 3) ^ (1/3 : ℝ) ≤ H f :=
  le_csSup hb (Set.mem_insert_of_mem _ ⟨p, hp, q, hq, hd0, hd, rfl⟩)

theorem N_nonneg {C : ℝ} {f : Point → St} (hC : 0 ≤ C) (hf : RhoBound C f) :
    0 ≤ N f := add_nonneg (V_nonneg (VSet_bdd hC hf)) (H_nonneg (HSet_bdd hC hf))

theorem N_add_le {C D : ℝ} {f g : Point → St}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hf : RhoBound C f) (hg : RhoBound D g) :
    N (f + g) ≤ N f + N g := by
  have vf := VSet_bdd hC hf
  have vg := VSet_bdd hD hg
  have hf' := HSet_bdd hC hf
  have hg' := HSet_bdd hD hg
  have hV : V (f + g) ≤ V f + V g := by
    apply V_le (add_nonneg (V_nonneg vf) (V_nonneg vg))
    intro p hp
    exact (norm_add_le _ _).trans (add_le_add (value_le_V vf hp) (value_le_V vg hp))
  have hH : H (f + g) ≤ H f + H g := by
    apply H_le (add_nonneg (H_nonneg hf') (H_nonneg hg'))
    intro p hp q hq hd0 hd
    have hden : 0 ≤ (dist p q / p 3) ^ (1/3 : ℝ) :=
      (Real.rpow_pos_of_pos (div_pos hd0 (pos3 hp)) _).le
    calc
      ‖(f + g) p - (f + g) q‖ / (dist p q / p 3) ^ (1/3 : ℝ) =
          ‖(f p - f q) + (g p - g q)‖ / (dist p q / p 3) ^ (1/3 : ℝ) := by
        congr 2; change f p + g p - (f q + g q) = _; abel
      _ ≤ (‖f p - f q‖ + ‖g p - g q‖) / (dist p q / p 3) ^ (1/3 : ℝ) :=
        div_le_div_of_nonneg_right (norm_add_le _ _) hden
      _ = ‖f p - f q‖ / (dist p q / p 3) ^ (1/3 : ℝ) +
          ‖g p - g q‖ / (dist p q / p 3) ^ (1/3 : ℝ) := add_div _ _ _
      _ ≤ H f + H g := add_le_add (pair_le_H hf' hp hq hd0 hd) (pair_le_H hg' hp hq hd0 hd)
  unfold N
  linarith

theorem N_smul_le (c : ℝ) {C : ℝ} {f : Point → St}
    (hC : 0 ≤ C) (hf : RhoBound C f) : N (c • f) ≤ |c| * N f := by
  have vf := VSet_bdd hC hf
  have hf' := HSet_bdd hC hf
  have hV : V (c • f) ≤ |c| * V f := by
    apply V_le (mul_nonneg (abs_nonneg _) (V_nonneg vf))
    intro p hp
    change ‖c • f p‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (value_le_V vf hp) (abs_nonneg _)
  have hH : H (c • f) ≤ |c| * H f := by
    apply H_le (mul_nonneg (abs_nonneg _) (H_nonneg hf'))
    intro p hp q hq hd0 hd
    change ‖c • f p - c • f q‖ / _ ≤ _
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (pair_le_H hf' hp hq hd0 hd) (abs_nonneg _)
  unfold N
  nlinarith

theorem N_zero : N (0 : Point → St) = 0 := by
  have hv : V (0 : Point → St) ≤ 0 := V_le le_rfl (by intros; simp)
  have hh : H (0 : Point → St) ≤ 0 := H_le le_rfl (by intros; simp)
  have hn := N_nonneg le_rfl KWXprimeU1.RhoBound_zero
  unfold N at *
  linarith

theorem N_smul (c : ℝ) {C : ℝ} {f : Point → St}
    (hC : 0 ≤ C) (hf : RhoBound C f) : N (c • f) = |c| * N f := by
  apply le_antisymm (N_smul_le c hC hf)
  by_cases hc : c = 0
  · subst c; simp [N_zero]
  · have hg := KWXprimeU1.RhoBound_smul c hf
    have hle := N_smul_le c⁻¹ (mul_nonneg (abs_nonneg c) hC) hg
    have he : c⁻¹ • (c • f) = f := inv_smul_smul₀ hc f
    rw [he, abs_inv] at hle
    have hh := mul_le_mul_of_nonneg_left hle (abs_nonneg c)
    have ha : |c| ≠ 0 := abs_ne_zero.mpr hc
    simpa only [← mul_assoc, mul_inv_cancel₀ ha, one_mul] using hh

theorem N_congr {f g : Point → St} (h : EqOn f g Q) : N f = N g := NN_congr h

theorem RhoBound_const (v : St) : RhoBound ‖v‖ (fun _ : Point => v) := by
  constructor
  · intros; exact le_rfl
  · intro p hp q hq hd; simp only [sub_self, norm_zero]
    exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (div_nonneg dist_nonneg (pos3 hp).le) _)

theorem N_const (v : St) : N (fun _ : Point => v) = ‖v‖ := by
  have hb := VSet_bdd (norm_nonneg v) (RhoBound_const v)
  have hv : V (fun _ : Point => v) = ‖v‖ :=
    le_antisymm (V_le (norm_nonneg v) (by intros; exact le_rfl)) (value_le_V hb pCenter_mem)
  have hh : H (fun _ : Point => v) = 0 := by
    apply le_antisymm (H_le le_rfl (by intros; simp))
    exact H_nonneg (HSet_bdd (norm_nonneg v) (RhoBound_const v))
  simp only [N, hv, hh, add_zero]

end KWXNorm371
