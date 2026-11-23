import Carriers257
/-! Job 257: consequences on the concrete carriers. `hmu_embed`: under 248's patch geometry
(`HeightPatch`, 0 < y ≤ 1) the concrete `H_μ` realizes into `WeightedHolderOn (Ω(n+1)) μ (1/3)` (BProp
clause 2 is then a theorem, not a hypothesis); `bprop257_of`; `realize_box`: the realization inverts the
extension on the fundamental box (the faithful, local form of 248's `RealizeProp`). -/
noncomputable section
open Set

namespace KWMW257
open KWTargetPerturbation KWA3OrdinaryParametrix

theorem rP_eq_of_le (p : Point) (h : p 3 ≤ 1) : rP p = p 3 := by
  unfold rP; apply min_eq_left; linarith

/-- The embedding `H_μ → WeightedHolderOn (Ω(n+1)) μ (1/3)` on height-≤1 patches. -/
theorem hmu_embed (lam : ℝ) (Ω : ℕ → Set Point) (N : ℕ)
    (hP : ∀ n < N, KWA3HolderSpace.HeightPatch (Ω (n + 1))) : HmuEmbed lam Ω N := by
  intro n hn mu _ _ x hx
  simp only [Hmu, HmuG, Set.mem_setOf_eq] at hx
  obtain ⟨_, C, hC, ⟨h0, h1⟩, _⟩ := hx
  have hsub : ∀ p ∈ Ω (n + 1), p ∈ slab ∧ rP p = p 3 := fun p hp => by
    obtain ⟨a, b⟩ := hP n hn p hp
    exact ⟨⟨a, by linarith⟩, rP_eq_of_le p b⟩
  refine ⟨C, hC, ?_, ?_⟩
  · intro p hp
    obtain ⟨hs, hr⟩ := hsub p hp
    have := h0 p hs
    simpa [KWA3HolderSpace.normalizedField, hr] using this
  · intro p hp q hq hd
    obtain ⟨hs, hr⟩ := hsub p hp
    obtain ⟨hs', hr'⟩ := hsub q hq
    have := h1 p hs q hs' (by rw [hr]; exact hd)
    simpa [KWA3HolderSpace.normalizedField, hr, hr'] using this

/-- BProp on the concrete carriers from its extension clause (181 (b), written) and the patch geometry. -/
theorem bprop257_of (Lm : MState →ₗ[ℝ] MSource) (Gm : MSource →ₗ[ℝ] MState) (lam : ℝ)
    (Ω : ℕ → Set Point) (N : ℕ)
    (hX : ∀ n < N, ∀ w : KWTargetPerturbation.Correction, OrdinaryDomainData (Ω n) lam w →
      ext257 (KWReal196.cutR halfSpace (fun _ => (1 : ℝ)) (correctionValue w)) ∈ Xlam lam)
    (hP : ∀ n < N, KWA3HolderSpace.HeightPatch (Ω (n + 1))) : BProp257 Lm Gm lam Ω N :=
  ⟨hX, hmu_embed lam Ω N hP⟩

theorem chart_proj (p : Point) (hb : p ∈ box) (h : p 3 ∈ Icc (0:ℝ) 4) : chart (proj p h) = p := by
  funext i
  unfold chart proj
  split_ifs with hi
  · have e : (Fin.castSucc (⟨i, hi⟩ : Fin 3) : Fin 4) = i := Fin.ext rfl
    have hb' := hb.1 ⟨i, hi⟩
    rw [e] at hb'
    simp only [AddCircle.coe_equivIco_mk_apply, div_one, mul_one, e]
    exact Int.fract_eq_self.mpr hb'
  · have e : i = 3 := by
      apply Fin.ext; have := i.isLt; simp only [not_lt] at hi; show (i : ℕ) = 3; omega
    subst e; rfl

/-- Local realization: `T (ext u) = u` on the fundamental box. -/
theorem realize_box (u : StateField) (p : Point) (hb : p ∈ box) : T257 (ext257 u) p = u p := by
  have h : p 3 ∈ Icc (0:ℝ) 4 := ⟨hb.2.1.le, hb.2.2.le⟩
  have hh : p ∈ halfSpace := hb.2.1
  simp only [T257, TV, LinearMap.coe_mk, AddHom.coe_mk, dif_pos h, ext257, extV, LinearMap.comp_apply,
    LinearMap.funLeft_apply, chart_proj p hb h, KWReal196.cutR, one_smul]
  split_ifs with hc
  · rfl
  · exact absurd (by convert hh using 1; exact chart_proj p hb h) hc

end KWMW257
