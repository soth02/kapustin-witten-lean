import KerRealStep5RowA7RemovableFillIn789

set_option autoImplicit false
noncomputable section
namespace KerRealA7RemovableOfLocal827
open KWSequential713 KWA3StaticSlices
open scoped ContDiff Topology

open KWA3SliceCore KWTargetApproximation

/-- The explicit half-minimum ball lies above the floor, excludes the other
strand, and carries the ambient bound supplied by the original vanishing data.
This is only a domain/bound adapter; it supplies no extension. -/
theorem strand_neighborhood (d : Data) (ha : 0 < d.a)
    (b : SpatialPoint → PairValue) (hb : PairSmooth b)
    (hvan : ∀ y : ℝ, 0 < y → b ![d.a,0,y] = 0 ∧ b ![-d.a,0,y] = 0)
    (p : SpatialPoint) (hp : p ∈ spatialH)
    (hd : (polyP d p)^2 + (polyQ p)^2 = 0) :
    ∃ U : Set SpatialPoint, IsOpen U ∧ p ∈ U ∧ U ⊆ spatialH ∧
      (∀ z ∈ U, (polyP d z)^2 + (polyQ z)^2 = 0 ↔
        z 0 = p 0 ∧ z 1 = 0) ∧
      ∃ B : ℝ, ∀ z ∈ U, ‖muQuotient d b z‖ ≤ B := by
  obtain ⟨hp1, hpr⟩ := (KerRealStep5RowA7Removable780.divisor_iff d ha p).mp hd
  have hp2 : 0 < p 2 := hp
  have hpvec : p = ![p 0, 0, p 2] := by
    ext i
    fin_cases i <;> simp [hp1]
  obtain ⟨B, _, hB⟩ := KerRealRemovableBounded780.quotient_locally_bounded
    d ha b hb hvan (p 0) hpr (p 2) hp2
  rw [← hpvec] at hB
  obtain ⟨ε, hε, hεB⟩ := Metric.mem_nhds_iff.mp hB
  let ρ : ℝ := min ε (min (p 2) d.a) / 2
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρε : ρ ≤ ε := by
    have := min_le_left ε (min (p 2) d.a)
    dsimp [ρ]; linarith
  have hρy : ρ ≤ p 2 := by
    have h₁ := min_le_right ε (min (p 2) d.a)
    have h₂ := min_le_left (p 2) d.a
    dsimp [ρ]; linarith
  have hρa : ρ ≤ d.a := by
    have h₁ := min_le_right ε (min (p 2) d.a)
    have h₂ := min_le_right (p 2) d.a
    dsimp [ρ]; linarith
  have hcoord (z : SpatialPoint) (hz : z ∈ Metric.ball p ρ) (i : Fin 3) :
      |z i - p i| < ρ := by
    exact (show dist (z i) (p i) < ρ from (dist_pi_lt_iff hρ).mp hz i)
  refine ⟨Metric.ball p ρ, Metric.isOpen_ball, Metric.mem_ball_self hρ, ?_, ?_, B, ?_⟩
  · intro z hz
    have := (abs_lt.mp (hcoord z hz 2)).1
    change 0 < z 2
    linarith
  · intro z hz
    constructor
    · intro hdz
      obtain ⟨hz1, hzr⟩ := (KerRealStep5RowA7Removable780.divisor_iff d ha z).mp hdz
      refine ⟨?_, hz1⟩
      have hx := abs_lt.mp (lt_of_lt_of_le (hcoord z hz 0) hρa)
      rcases hpr with hpr | hpr <;> rcases hzr with hzr | hzr <;> linarith
    · rintro ⟨hz0, hz1⟩
      apply (KerRealStep5RowA7Removable780.divisor_iff d ha z).mpr
      exact ⟨hz1, hz0 ▸ hpr⟩
  · intro z hz
    exact hεB (lt_of_lt_of_le hz hρε)

/-- 823 PROOF.md section 8, header verbatim: the one analytic premise is the unchanged universal local820 theorem
    (780 PENDING.md:12-31, accepted in writing by review kerreal-r7crwr-820-422345), shown in full as the binder `h820`.
    The proof is the specialization, selection, gluing and transport of 823 PROOF sections 3-6. -/
theorem removable_of_local820
    (h820 : ∀ (U : Set KWA3StaticSlices.SpatialPoint), IsOpen U →
      ∀ (r : ℝ) (p : KWA3StaticSlices.SpatialPoint),
        p ∈ U → p 0 = r → p 1 = 0 →
      ∀ (weight : KWA3StaticSlices.SpatialPoint → ℝ)
        (f c K : KWA3StaticSlices.SpatialPoint → KWSequential713.PairValue),
        ContDiffOn ℝ (∞ : WithTop ℕ∞) weight U →
        (∀ z ∈ U, 0 < weight z) →
        ContDiffOn ℝ (∞ : WithTop ℕ∞) c U →
        ContDiffOn ℝ (∞ : WithTop ℕ∞) K U →
        ContDiffOn ℝ (∞ : WithTop ℕ∞) f
          {z | z ∈ U ∧ ¬ (z 0 = r ∧ z 1 = 0)} →
        (∃ C : ℝ, ∀ z ∈ U, ¬ (z 0 = r ∧ z 1 = 0) → ‖f z‖ ≤ C) →
        (∀ z ∈ U, ¬ (z 0 = r ∧ z 1 = 0) →
          KWSequential713.MuRelations weight c K f z) →
        ∃ (V : Set KWA3StaticSlices.SpatialPoint)
          (m : KWA3StaticSlices.SpatialPoint → KWSequential713.PairValue),
          IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧
          ContDiffOn ℝ (∞ : WithTop ℕ∞) m V ∧
          (∀ z ∈ V, ¬ (z 0 = r ∧ z 1 = 0) → m z = f z) ∧
          ∀ z ∈ V, KWSequential713.MuRelations weight c K m z) :
    KWSequential713.Removable := by
  classical
  intro d ha weight b c K hw hwp hb hc hK hvan hmu
  let S : Set SpatialPoint :=
    {z | z ∈ spatialH ∧ (polyP d z)^2 + (polyQ z)^2 ≠ 0}
  have hH : IsOpen (spatialH : Set SpatialPoint) :=
    isOpen_lt continuous_const (continuous_apply (2 : Fin 3))
  have hD : Continuous (fun z : SpatialPoint => (polyP d z)^2 + (polyQ z)^2) :=
    (((((continuous_apply (0 : Fin 3)).pow 2).sub
      ((continuous_apply (1 : Fin 3)).pow 2)).sub continuous_const).pow 2).add
      (((continuous_const.mul (continuous_apply (0 : Fin 3))).mul
        (continuous_apply (1 : Fin 3))).pow 2)
  have hS : IsOpen S := hH.inter (isOpen_ne_fun hD continuous_const)
  have hf := KerRealRemovableLocal780.quotient_smooth_off d b hb
  have hlocal (p : spatialH) :
      ∃ (V : Set SpatialPoint) (g : SpatialPoint → PairValue),
        IsOpen V ∧ (p : SpatialPoint) ∈ V ∧ V ⊆ spatialH ∧
        ContDiffOn ℝ (∞ : WithTop ℕ∞) g V ∧
        (∀ z ∈ V, (polyP d z)^2 + (polyQ z)^2 ≠ 0 → g z = muQuotient d b z) ∧
        ∀ z ∈ V, MuRelations weight c K g z := by
    by_cases hd : (polyP d p)^2 + (polyQ p)^2 = 0
    · obtain ⟨U, hU, hpU, hUH, hUD, B, hB⟩ :=
        strand_neighborhood d ha b hb hvan p p.property hd
      have hp1 := ((KerRealStep5RowA7Removable780.divisor_iff d ha p).mp hd).1
      have hsub : {z | z ∈ U ∧ ¬ (z 0 = p.val 0 ∧ z 1 = 0)} ⊆ S := by
        intro z hz
        exact ⟨hUH hz.1, fun hdz => hz.2 ((hUD z hz.1).mp hdz)⟩
      obtain ⟨V, g, hV, hpV, hVU, hg, hgf, hgm⟩ :=
        h820 U hU (p.val 0) p hpU rfl hp1 weight (muQuotient d b) c K
          (hw.mono hUH) (fun z hz => hwp z (hUH hz))
          (hc.mono hUH) (hK.mono hUH) (hf.mono hsub)
          ⟨B, fun z hz _ => hB z hz⟩
          (fun z hz hn => hmu z (hUH hz) (hsub ⟨hz, hn⟩).2)
      refine ⟨V, g, hV, hpV, hVU.trans hUH, hg, ?_, hgm⟩
      intro z hz hdz
      exact hgf z hz (fun hline => hdz ((hUD z (hVU hz)).mpr hline))
    · exact ⟨S, muQuotient d b, hS, ⟨p.property, hd⟩,
        (fun _ hz => hz.1), hf, (fun _ _ _ => rfl),
        (fun z hz => hmu z hz.1 hz.2)⟩
  choose V g hVo hpV hVH hg hgf hgm using hlocal
  let m : SpatialPoint → PairValue := fun z =>
    if hz : z ∈ spatialH then g ⟨z, hz⟩ z else 0
  have heq (p : spatialH) : Set.EqOn m (g p) (V p) := by
    intro z hz
    have hzH : z ∈ spatialH := hVH p hz
    let q : spatialH := ⟨z, hzH⟩
    have huniq := KerRealStep5RowA7RemovableFillIn789.fillIn_unique
      d ha (V q ∩ V p) ((hVo q).inter (hVo p)) b (g q) (g p)
      ((hg q).continuousOn.mono (fun _ ht => ht.1))
      ((hg p).continuousOn.mono (fun _ ht => ht.2))
      (fun x hx hd => hgf q x hx.1 hd)
      (fun x hx hd => hgf p x hx.2 hd)
    have hv := huniq ⟨hpV q, hz⟩
    simpa only [m, dif_pos hzH] using hv
  refine ⟨m, ?_, ?_, ?_⟩
  · apply contDiffOn_of_locally_contDiffOn
    intro z hz
    let p : spatialH := ⟨z, hz⟩
    refine ⟨V p, hVo p, hpV p, ?_⟩
    exact ((hg p).congr (fun x hx => heq p hx)).mono (fun _ hx => hx.2)
  · intro z hz hd
    let p : spatialH := ⟨z, hz⟩
    exact (heq p (hpV p)).trans (hgf p z (hpV p) hd)
  · intro z hz
    let p : spatialH := ⟨z, hz⟩
    have hevent : m =ᶠ[𝓝 z] g p :=
      Filter.eventually_of_mem ((hVo p).mem_nhds (hpV p)) (fun x hx => heq p hx)
    exact (KerRealStep5RowA7RemovableFillIn789.muRelations_congr_nhds
      weight c K m (g p) z hevent).mpr (hgm p z (hpV p))

/-- Statement match: the conclusion is literally the closed row KWSequential713.Removable (AnalyticShapes713:79-88). -/
example (h820 : ∀ (U : Set KWA3StaticSlices.SpatialPoint), IsOpen U →
      ∀ (r : ℝ) (p : KWA3StaticSlices.SpatialPoint),
        p ∈ U → p 0 = r → p 1 = 0 →
      ∀ (weight : KWA3StaticSlices.SpatialPoint → ℝ)
        (f c K : KWA3StaticSlices.SpatialPoint → KWSequential713.PairValue),
        ContDiffOn ℝ (∞ : WithTop ℕ∞) weight U →
        (∀ z ∈ U, 0 < weight z) →
        ContDiffOn ℝ (∞ : WithTop ℕ∞) c U →
        ContDiffOn ℝ (∞ : WithTop ℕ∞) K U →
        ContDiffOn ℝ (∞ : WithTop ℕ∞) f
          {z | z ∈ U ∧ ¬ (z 0 = r ∧ z 1 = 0)} →
        (∃ C : ℝ, ∀ z ∈ U, ¬ (z 0 = r ∧ z 1 = 0) → ‖f z‖ ≤ C) →
        (∀ z ∈ U, ¬ (z 0 = r ∧ z 1 = 0) →
          KWSequential713.MuRelations weight c K f z) →
        ∃ (V : Set KWA3StaticSlices.SpatialPoint)
          (m : KWA3StaticSlices.SpatialPoint → KWSequential713.PairValue),
          IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧
          ContDiffOn ℝ (∞ : WithTop ℕ∞) m V ∧
          (∀ z ∈ V, ¬ (z 0 = r ∧ z 1 = 0) → m z = f z) ∧
          ∀ z ∈ V, KWSequential713.MuRelations weight c K m z) : KWSequential713.Removable := removable_of_local820 h820

end KerRealA7RemovableOfLocal827
