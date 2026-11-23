import A3GrowthCalculus

noncomputable section
namespace KWA3HolderSpace
open KWTargetPerturbation KWTargetApproximation Set

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Geometric conditions are separate from function-space membership. -/
def HeightPatch (Ω : Set Point) : Prop := ∀ p ∈ Ω, 0 < p 3 ∧ p 3 ≤ 1

/-- Literal normalization of the actual field, with no choice of representative. -/
def normalizedField (a : ℝ) (f : Point → E) (p : Point) : E :=
  (p 3)^(-a) • f p

/-- A finite height-scale Hölder bound, expressed through actual pairwise
differences. The collar's coordinate norm is the norm on `Point`.
This definition does not assert derivative bounds or an operator domain. -/
def ScaledHolderBound (Ω : Set Point) (gamma C : ℝ) (f : Point → E) : Prop :=
  (∀ p ∈ Ω, ‖f p‖ ≤ C) ∧
  (∀ p ∈ Ω, ∀ q ∈ Ω, dist p q ≤ p 3 / 2 →
    ‖f p - f q‖ ≤ C * (dist p q / p 3)^gamma)

def WeightedHolderOn (Ω : Set Point) (a gamma : ℝ) (f : Point → E) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ScaledHolderBound Ω gamma C (normalizedField a f)

theorem weightedHolder_normalized_bound {Ω : Set Point} {a gamma : ℝ}
    {f : Point → E} (hf : WeightedHolderOn Ω a gamma f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ Ω, ‖normalizedField a f p‖ ≤ C := by
  obtain ⟨C,hC,hf⟩ := hf
  exact ⟨C,hC,hf.1⟩

theorem normalizedField_recover (a : ℝ) (f : Point → E) (p : Point)
    (hp : 0 < p 3) : (p 3)^a • normalizedField a f p = f p := by
  rw [normalizedField, smul_smul, ← Real.rpow_add hp]
  simp

theorem weightedHolder_pointwise {Ω : Set Point} {a gamma : ℝ}
    {f : Point → E} (hΩ : HeightPatch Ω) (hf : WeightedHolderOn Ω a gamma f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ Ω, ‖f p‖ ≤ C * (p 3)^a := by
  obtain ⟨C,hC,hf⟩ := hf
  refine ⟨C,hC,?_⟩
  intro p hp
  calc
    ‖f p‖ = ‖(p 3)^a • normalizedField a f p‖ :=
      congrArg norm (normalizedField_recover a f p (hΩ p hp).1).symm
    _ = (p 3)^a * ‖normalizedField a f p‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (hΩ p hp).1 _)]
    _ ≤ (p 3)^a * C := mul_le_mul_of_nonneg_left (hf.1 p hp)
      (Real.rpow_nonneg (hΩ p hp).1.le _)
    _ = _ := mul_comm _ _

theorem weightedHolder_mono {Ω Ω' : Set Point} {a gamma : ℝ}
    {f : Point → E} (hf : WeightedHolderOn Ω a gamma f) (hsub : Ω' ⊆ Ω) :
    WeightedHolderOn Ω' a gamma f := by
  obtain ⟨C,hC,hval,hdiff⟩ := hf
  exact ⟨C,hC,(fun p hp => hval p (hsub hp)),
    fun p hp q hq hpq => hdiff p (hsub hp) q (hsub hq) hpq⟩

theorem weightedHolder_zero (Ω : Set Point) (a gamma : ℝ) :
    WeightedHolderOn Ω a gamma (fun _ => (0 : E)) := by
  refine ⟨0,le_rfl,?_,?_⟩ <;> intros <;> simp [normalizedField]

omit [NormedSpace ℝ E] in
theorem scaledHolder_add {Ω : Set Point} {gamma C D : ℝ} {f g : Point → E}
    (hf : ScaledHolderBound Ω gamma C f) (hg : ScaledHolderBound Ω gamma D g) :
    ScaledHolderBound Ω gamma (C+D) (fun p => f p+g p) := by
  constructor
  · intro p hp
    exact (norm_add_le _ _).trans (add_le_add (hf.1 p hp) (hg.1 p hp))
  · intro p hp q hq hpq
    calc
      ‖(f p+g p)-(f q+g q)‖ = ‖(f p-f q)+(g p-g q)‖ := by congr 1; abel
      _ ≤ ‖f p-f q‖+‖g p-g q‖ := norm_add_le _ _
      _ ≤ C*(dist p q/p 3)^gamma+D*(dist p q/p 3)^gamma :=
        add_le_add (hf.2 p hp q hq hpq) (hg.2 p hp q hq hpq)
      _ = _ := by ring

theorem weightedHolder_add {Ω : Set Point} {a gamma : ℝ} {f g : Point → E}
    (hf : WeightedHolderOn Ω a gamma f) (hg : WeightedHolderOn Ω a gamma g) :
    WeightedHolderOn Ω a gamma (fun p => f p+g p) := by
  obtain ⟨C,hC,hf⟩ := hf
  obtain ⟨D,hD,hg⟩ := hg
  refine ⟨C+D,add_nonneg hC hD,?_⟩
  change ScaledHolderBound Ω gamma (C+D) (fun p => (p 3)^(-a) • (f p+g p))
  simpa only [normalizedField, smul_add] using scaledHolder_add hf hg

theorem weightedHolder_neg {Ω : Set Point} {a gamma : ℝ} {f : Point → E}
    (hf : WeightedHolderOn Ω a gamma f) :
    WeightedHolderOn Ω a gamma (fun p => -f p) := by
  obtain ⟨C,hC,hval,hdiff⟩ := hf
  refine ⟨C,hC,?_,?_⟩
  · intro p hp
    simpa only [normalizedField,smul_neg,norm_neg] using hval p hp
  · intro p hp q hq hpq
    simpa only [normalizedField,smul_neg,neg_sub_neg,norm_sub_rev] using hdiff p hp q hq hpq

theorem weightedHolder_linear {Ω : Set Point} {a gamma : ℝ} {f : Point → E}
    (L : E →L[ℝ] F) (hf : WeightedHolderOn Ω a gamma f) :
    WeightedHolderOn Ω a gamma (fun p => L (f p)) := by
  obtain ⟨C,hC,hval,hdiff⟩ := hf
  refine ⟨‖L‖*C,mul_nonneg (norm_nonneg _) hC,?_,?_⟩
  · intro p hp
    change ‖(p 3)^(-a) • L (f p)‖ ≤ _
    rw [← map_smul]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hval p hp) (norm_nonneg _))
  · intro p hp q hq hpq
    change ‖(p 3)^(-a) • L (f p)-(q 3)^(-a) • L (f q)‖ ≤ _
    rw [← map_smul, ← map_smul, ← map_sub]
    exact (L.le_opNorm _).trans (by
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_left (hdiff p hp q hq hpq) (norm_nonneg L))

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem bilinear_norm (B : E →L[ℝ] F →L[ℝ] G) (u : E) (v : F) :
    ‖B u v‖ ≤ ‖B‖ * ‖u‖ * ‖v‖ := by
  exact ((B u).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (B.le_opNorm u) (norm_nonneg v))

theorem scaledHolder_bilinear {Ω : Set Point} {gamma C D : ℝ}
    {f : Point → E} {g : Point → F} (B : E →L[ℝ] F →L[ℝ] G)
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hf : ScaledHolderBound Ω gamma C f) (hg : ScaledHolderBound Ω gamma D g) :
    ScaledHolderBound Ω gamma (2*‖B‖*C*D) (fun p => B (f p) (g p)) := by
  constructor
  · intro p hp
    have h := (bilinear_norm B (f p) (g p)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (hf.1 p hp) (norm_nonneg B))
        (hg.1 p hp) (norm_nonneg _) (mul_nonneg (norm_nonneg B) hC))
    nlinarith [mul_nonneg (mul_nonneg (norm_nonneg B) hC) hD]
  · intro p hp q hq hpq
    have hx : 0 ≤ (dist p q/p 3)^gamma := Real.rpow_nonneg
      (div_nonneg dist_nonneg (by
        have : 0 ≤ p 3 / 2 := dist_nonneg.trans hpq
        linarith)) _
    have h1 := (bilinear_norm B (f p-f q) (g p)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (hf.2 p hp q hq hpq) (norm_nonneg B))
        (hg.1 p hp) (norm_nonneg _) (mul_nonneg (norm_nonneg B) (mul_nonneg hC hx)))
    have h2 := (bilinear_norm B (f q) (g p-g q)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (hf.1 q hq) (norm_nonneg B))
        (hg.2 p hp q hq hpq) (norm_nonneg _) (mul_nonneg (norm_nonneg B) hC))
    have heq : B (f p) (g p)-B (f q) (g q) =
        B (f p-f q) (g p)+B (f q) (g p-g q) := by simp [map_sub]
    rw [heq]
    calc
      ‖B (f p-f q) (g p)+B (f q) (g p-g q)‖ ≤
          ‖B (f p-f q) (g p)‖+‖B (f q) (g p-g q)‖ := norm_add_le _ _
      _ ≤ ‖B‖*(C*(dist p q/p 3)^gamma)*D+‖B‖*C*(D*(dist p q/p 3)^gamma) :=
        add_le_add h1 h2
      _ = _ := by ring

theorem normalizedField_bilinear (a b : ℝ) (B : E →L[ℝ] F →L[ℝ] G)
    (f : Point → E) (g : Point → F) (p : Point) (hp : 0 < p 3) :
    normalizedField (a+b) (fun p => B (f p) (g p)) p =
      B (normalizedField a f p) (normalizedField b g p) := by
  simp only [normalizedField, map_smul, ContinuousLinearMap.smul_apply, smul_smul]
  rw [← Real.rpow_add hp]
  congr 2
  ring

theorem weightedHolder_bilinear {Ω : Set Point} {a b gamma : ℝ}
    {f : Point → E} {g : Point → F} (hΩ : HeightPatch Ω)
    (B : E →L[ℝ] F →L[ℝ] G)
    (hf : WeightedHolderOn Ω a gamma f) (hg : WeightedHolderOn Ω b gamma g) :
    WeightedHolderOn Ω (a+b) gamma (fun p => B (f p) (g p)) := by
  obtain ⟨C,hC,hf⟩ := hf
  obtain ⟨D,hD,hg⟩ := hg
  have hb := scaledHolder_bilinear B hC hD hf hg
  refine ⟨2*‖B‖*C*D,by positivity,?_,?_⟩
  · intro p hp
    rw [normalizedField_bilinear a b B f g p (hΩ p hp).1]
    exact hb.1 p hp
  · intro p hp q hq hpq
    rw [normalizedField_bilinear a b B f g p (hΩ p hp).1,
      normalizedField_bilinear a b B f g q (hΩ q hq).1]
    exact hb.2 p hp q hq hpq

end KWA3HolderSpace
