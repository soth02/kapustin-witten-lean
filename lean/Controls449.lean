import R5Transfer449
import Cover449
import Main384
import Controls435
import Review401
noncomputable section
set_option autoImplicit false
open Set Filter Topology
namespace KWSeam449C
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWHmu396 KWSeam449

noncomputable def family (k : ℕ) (mu : ℝ) (n : ℕ) : MState k :=
  (1 / ((n : ℝ) + 1)) • KWG2384.wW k mu

theorem family_mem (k : ℕ) (mu : ℝ) (n : ℕ) : family k mu n ∈ HmuS k mu :=
  (HmuSub k mu).smul_mem _ (KWG2384.wW_in_HmuS k mu)

theorem family_nonconstant (k : ℕ) (mu : ℝ) : family k mu 0 ≠ family k mu 1 := by
  intro he
  have hw : KWG2384.wW k mu ≠ 0 := by
    intro hw
    have h := KWG2384.wW_varies k mu
    rw [hw] at h
    simp [lift] at h
  have h1 : (1 : ℝ) • KWG2384.wW k mu = (1 / 2 : ℝ) • KWG2384.wW k mu := by
    norm_num [family] at he ⊢
    exact he
  have heq := (smul_left_injective ℝ hw) h1
  norm_num at heq

theorem family_class_cauchy (k : ℕ) (mu : ℝ) :
    CauchySeq (classSeq k mu (family k mu) (family_mem k mu)) := by
  have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have he : classSeq k mu (family k mu) (family_mem k mu) =
      fun n : ℕ => (1 / ((n : ℝ) + 1)) • mkH k mu ⟨KWG2384.wW k mu, KWG2384.wW_in_HmuS k mu⟩ := by
    funext n
    change mkH k mu ((1 / ((n : ℝ) + 1)) •
      (⟨KWG2384.wW k mu, KWG2384.wW_in_HmuS k mu⟩ : HmuSub k mu)) = _
    exact map_smul _ _ _
  rw [he]
  exact (ht.smul_const _).cauchySeq

theorem rm_cover_drop_offseam : ¬ (∀ p ∈ Slab,
    ∃ (z : Fin 3 → ℤ) (q : Point), q ∈ Q0box 0 ∧ p = shift 0 z q) := by
  intro H
  let p : Point := fun i => if i = 3 then 1 else a 0
  have hp : p ∈ Slab := by change 0 < p 3 ∧ p 3 < 4; norm_num [p]
  obtain ⟨z, q, hq, he⟩ := H p hp
  have hx := congrFun he (0 : Fin 4)
  have hx0 : a 0 = q 0 + 2 * a 0 * (z 0 : ℝ) := by simpa [p, shift] using hx
  have hq0 : -a 0 < q 0 ∧ q 0 < a 0 := hq.1 (0 : Fin 3)
  have ha := a_pos 0
  have hz0 : (0 : ℝ) < (z 0 : ℝ) := by nlinarith
  have hz1 : (z 0 : ℝ) < 1 := by nlinarith
  have hi0 : 0 < z 0 := by exact_mod_cast hz0
  have hi1 : z 0 < 1 := by exact_mod_cast hz1
  omega

-- Forwarded accepted compiled negation, not a new test of a new binder.
theorem C2_seam_drop : ¬ KWSeam435C.MutFace := KWSeam435C.C2_drop_seam_diff
theorem rm_class_cauchy_drop (k : ℕ) (mu : ℝ) :
    ¬ (∀ (u : ℕ → MState k) (hu : ∀ n, u n ∈ HmuS k mu),
      CauchySeq (classSeq k mu u hu)) := by
  intro H
  apply KWHmu401R.R1_chart_needs_cauchy k mu
  intro v
  choose w hw using fun n => mkH_surj (v n)
  let u : ℕ → MState k := fun n => (w n : MState k)
  have hu : ∀ n, u n ∈ HmuS k mu := fun n => (w n).2
  have he : classSeq k mu u hu = v := by
    funext n
    exact hw n
  have hc : CauchySeq v := he ▸ H u hu
  obtain ⟨F, hF, _, _⟩ := KWHmu401.chart_limit_full v hc
  exact ⟨F, hF⟩
end KWSeam449C
