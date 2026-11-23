import Lit536
set_option autoImplicit false
noncomputable section
namespace KWLitOrd538
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWHmu396 KWLit

noncomputable def ScaledC1InteriorOrd (n : ℕ) (r : ℝ → ℝ) (k : ℕ) (mu : ℝ)
    (u : MState k) : Prop := ScaledC1InteriorAt n r (normalizedLift r k mu u)

noncomputable def HmuSLitOrd (n k : ℕ) (mu : ℝ) : Set (MState k) :=
  HmuS k mu ∩ {u | ScaledC1InteriorOrd n rS k mu u}
noncomputable def HmuS1LitOrd (n k : ℕ) (mu : ℝ) : Set (MState k) :=
  KWOneSided419.HmuS1 k mu ∩ {u | ScaledC1InteriorOrd n KWOneSided419.rS1 k mu u}
noncomputable def XlamS1LitOrd (n k : ℕ) (lam : ℝ) : Set (MState k) :=
  KWOneSided419.XlamS1 k lam ∩ {u | ScaledC1InteriorOrd n KWOneSided419.rS1 k lam u}
noncomputable def KsetS1LitOrd (n k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k)
    (lam : ℝ) : Set (MState k) :=
  KWOneSided419.KsetS1 k Lm lam ∩ {u | ScaledC1InteriorOrd n KWOneSided419.rS1 k lam u}

noncomputable def HmuSubLitOrd (n k : ℕ) (mu : ℝ) : Submodule ℝ (MState k) where
  carrier := HmuSLitOrd n k mu
  zero_mem' := by
    refine ⟨(HmuSub k mu).zero_mem, ?_⟩
    simp only [Set.mem_setOf_eq, ScaledC1InteriorOrd]
    rw [normalizedLift_zero]
    exact scaledC1_zero n rS
  add_mem' := by
    intro u v hu hv
    refine ⟨(HmuSub k mu).add_mem hu.1 hv.1, ?_⟩
    simp only [Set.mem_setOf_eq, ScaledC1InteriorOrd]
    rw [normalizedLift_add]
    exact scaledC1_add hu.2 hv.2
  smul_mem' := by
    intro c u hu
    refine ⟨(HmuSub k mu).smul_mem c hu.1, ?_⟩
    simp only [Set.mem_setOf_eq, ScaledC1InteriorOrd]
    rw [normalizedLift_smul]
    exact scaledC1_smul hu.2 c

theorem hmuSLitOrd_subset (n k : ℕ) (mu : ℝ) : HmuSLitOrd n k mu ⊆ HmuS k mu := fun _ h => h.1
theorem hmuS1LitOrd_subset (n k : ℕ) (mu : ℝ) :
    HmuS1LitOrd n k mu ⊆ KWOneSided419.HmuS1 k mu := fun _ h => h.1
theorem xlamS1LitOrd_subset (n k : ℕ) (lam : ℝ) :
    XlamS1LitOrd n k lam ⊆ KWOneSided419.XlamS1 k lam := fun _ h => h.1
theorem ksetS1LitOrd_subset (n k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (lam : ℝ) :
    KsetS1LitOrd n k Lm lam ⊆ KWOneSided419.KsetS1 k Lm lam := fun _ h => h.1
theorem hmuSubLitOrd_le (n k : ℕ) (mu : ℝ) : HmuSubLitOrd n k mu ≤ HmuSub k mu := fun _ h => h.1
theorem hmuSubLitOrd_carrier (n k : ℕ) (mu : ℝ) :
    (HmuSubLitOrd n k mu : Set (MState k)) = HmuSLitOrd n k mu := rfl

theorem scaledC1_mono {n m : ℕ} {r : ℝ → ℝ} {f : StateField}
    (hmn : m ≤ n) (hf : ScaledC1InteriorAt n r f) : ScaledC1InteriorAt m r f := by
  induction n generalizing m f with
  | zero =>
    have hm : m = 0 := Nat.eq_zero_of_le_zero hmn
    subst m
    exact hf
  | succ n ih =>
    cases m with
    | zero => exact scaledC1_base hf
    | succ m => exact ⟨hf.1, fun i => ih (Nat.le_of_succ_le_succ hmn) (hf.2 i)⟩

theorem scaledC1InteriorOrd_mono (n m : ℕ) (r : ℝ → ℝ) (k : ℕ) (mu : ℝ)
    (hmn : m ≤ n) (u : MState k) (hu : ScaledC1InteriorOrd n r k mu u) :
    ScaledC1InteriorOrd m r k mu u := scaledC1_mono hmn hu

theorem hmuSLitOrd_mono (n m k : ℕ) (mu : ℝ) (hmn : m ≤ n) :
    HmuSLitOrd n k mu ⊆ HmuSLitOrd m k mu :=
  fun u h => ⟨h.1, scaledC1InteriorOrd_mono n m rS k mu hmn u h.2⟩
theorem hmuS1LitOrd_mono (n m k : ℕ) (mu : ℝ) (hmn : m ≤ n) :
    HmuS1LitOrd n k mu ⊆ HmuS1LitOrd m k mu :=
  fun u h => ⟨h.1, scaledC1InteriorOrd_mono n m KWOneSided419.rS1 k mu hmn u h.2⟩
theorem xlamS1LitOrd_mono (n m k : ℕ) (lam : ℝ) (hmn : m ≤ n) :
    XlamS1LitOrd n k lam ⊆ XlamS1LitOrd m k lam :=
  fun u h => ⟨h.1, scaledC1InteriorOrd_mono n m KWOneSided419.rS1 k lam hmn u h.2⟩
theorem ksetS1LitOrd_mono (n m k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (lam : ℝ)
    (hmn : m ≤ n) : KsetS1LitOrd n k Lm lam ⊆ KsetS1LitOrd m k Lm lam :=
  fun u h => ⟨h.1, scaledC1InteriorOrd_mono n m KWOneSided419.rS1 k lam hmn u h.2⟩
theorem hmuSubLitOrd_mono (n m k : ℕ) (mu : ℝ) (hmn : m ≤ n) :
    HmuSubLitOrd n k mu ≤ HmuSubLitOrd m k mu := hmuSLitOrd_mono n m k mu hmn

theorem ksetS1LitOrd_mem_iff (n k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k)
    (lam : ℝ) (u : MState k) :
    u ∈ KsetS1LitOrd n k Lm lam ↔ u ∈ XlamS1LitOrd n k lam ∧ Lm u = 0 := by
  change ((u ∈ KWOneSided419.XlamS1 k lam ∧ Lm u = 0) ∧
    ScaledC1InteriorOrd n KWOneSided419.rS1 k lam u) ↔
    ((u ∈ KWOneSided419.XlamS1 k lam ∧ ScaledC1InteriorOrd n KWOneSided419.rS1 k lam u) ∧ Lm u = 0)
  exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
end KWLitOrd538