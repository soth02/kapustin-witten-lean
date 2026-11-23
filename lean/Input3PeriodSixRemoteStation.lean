import Input3OriginalStationSingleGerm
import Input3RemoteGeometricSeparation
import Input3LocalLinearGrowth
open Set MeasureTheory KWTargetPerturbation KWA3HolderSpace KWMW268 KWMW272 KWGraph545 KWFmu370 KWOneSided419
open Input3AllPeriodSeparation (profile Label)
open Input3AllPeriod (branch)
open Input3ForcedFlux (forcingModes)
open MWLitLprimePhysicalLinearMap772 (lphysSlab)
open scoped Interval
set_option autoImplicit false
noncomputable section
namespace Input3LocalGreen

def GreenReadout (V G : Point→St) : Prop := ∀ y : ℝ, 0<y → y≤3 → ∀ n : Label, ∀ i : Fin 24, profile 0 V y n i =
    (∫ s in (0:ℝ)..y, (branch true 0 n y s).mulVec (forcingModes 0 n G s) i) +
    (∫ s in y..3, (branch false 0 n y s).mulVec (forcingModes 0 n G s) i)

/-- A period-six, weight-independent estimate for an explicit physical integral.
All spaces, the normal source factor, the Green kernel and the open tube are concrete. -/
def PeriodSixBounds : Prop := ∀ (V G : Point→St) (Γ : Set Point) (d : ℝ), 0<d →
  HeightPatch Γ → DifferentiableOn ℝ V Slab → PeriodicInterior 0 V → ContinuousOn G Slab →
  IntegrableOn G (Q0box 0) → EqOn (lphysSlab V) G (Q0box 0) →
  (∀ p∈Γ, ∀ q∈Slab, dist q p<d → G q=0 ∧ q∈Q0box 0) → GreenReadout V G →
  ∃ B L r : ℝ, 0≤B ∧ 0≤L ∧ 0<r ∧
    (∀ p∈Γ, ‖V p‖≤B*p 3) ∧
    ∀ p∈Γ, ∀ q∈Γ, dist p q<r → dist p q≤p 3/2 → ‖V p-V q‖≤L*dist p q

theorem shrink_dist (k : ℕ) (p q : Point) :
    dist (shrink k p) (shrink k q)=(mag k)⁻¹*dist p q :=
  Input3WeightedDilation.scale_dist (inv_pos.mpr (mag_pos k)).le p q

theorem shrink_patch (k : ℕ) {Ω : Set Point} (hΩ : HeightPatch Ω) : HeightPatch (shrink k '' Ω) := by
  rintro _ ⟨p,hp,rfl⟩
  have h := hΩ p hp
  change 0<(mag k)⁻¹*p 3 ∧ (mag k)⁻¹*p 3≤1
  exact ⟨mul_pos (inv_pos.mpr (mag_pos k)) h.1,(mul_le_of_le_one_left h.1.le
    (inv_le_one_of_one_le₀ (mag_ge_one k))).trans h.2⟩

/-- The full all-period station follows from the two weight-free value bounds of
one period-six physical integral. No interior regularity, global kernel claim,
selection map, or additional near-source statement is required as input. -/
theorem ordinary_of_period_six_bounds (est : PeriodSixBounds) :
    ∀ ν : ℝ, KWA3OrdinaryCalculusImport.OrdinaryCalculus ν := by
  apply Input3StationAssembly.ordinary_of_local_germ
  intro k ν hν h1 Qstar hQ Ω N hP hnest c hc hb n hn μ hμ hm u hu hV
  let U := Ω (n+1)
  have huP : HeightPatch U := (hP (n+1)).1
  obtain ⟨V,G,d,hd,hD,hper,hF,hI,hE,hT,hrep⟩ := period_six (by linarith : -1< -1+ν/2) hQ huP
    (hP (n+1)).2.2 (c n) (hc n) (hb n) hu hV
  let Γ := shrink k '' U
  have hΓ : HeightPatch Γ := shrink_patch k huP
  have tube : ∀ p∈Γ, ∀ q∈Slab, dist q p<d → G q=0 ∧ q∈Q0box 0 := by
    rintro _ ⟨p,hp,rfl⟩ q hq hdist
    exact (hT p hp q hq hdist).2
  obtain ⟨B,L,r,hB,hL,hr,hval,hdif⟩ := est V G Γ d hd hΓ hD hper hF hI hE tube hrep
  have mem {p : Point} (hp : p∈U) : shrink k p∈Γ := mem_image_of_mem _ hp
  have val {p : Point} (hp : p∈U) : V (shrink k p)=T268 k u p := by
    have hx := hΓ _ (mem hp)
    have he := (hT p hp _ ⟨hx.1,hx.2.trans_lt (by norm_num)⟩ (by simpa only [dist_self] using hd)).1
    rw [undo] at he
    exact he.trans (KWC388.lift_eq_T268 k u (hb (n+1) hp))
  apply holder_of_growth (f:=T268 k u) huP (B:=B*(mag k)⁻¹) (L:=L*(mag k)⁻¹) (mul_nonneg hB (inv_pos.mpr (mag_pos k)).le)
    (mul_nonneg hL (inv_pos.mpr (mag_pos k)).le) hr _ _ hm.le (by norm_num) (by norm_num)
  · intro p hp
    rw [←val hp]
    exact (hval _ (mem hp)).trans_eq (by change B*((mag k)⁻¹*p 3)=_;ring)
  · intro p hp q hq hd' hhalf
    rw [←val hp,←val hq]
    have he := hdif _ (mem hp) _ (mem hq)
    rw [shrink_dist] at he
    have hr' : (mag k)⁻¹*dist p q<r := (mul_le_of_le_one_left dist_nonneg
      (inv_le_one_of_one_le₀ (mag_ge_one k))).trans_lt hd'
    have hh : (mag k)⁻¹*dist p q≤(shrink k p) 3/2 := by
      change (mag k)⁻¹*dist p q≤((mag k)⁻¹*p 3)/2
      calc
        _ ≤ (mag k)⁻¹*(p 3/2) := mul_le_mul_of_nonneg_left hhalf (inv_pos.mpr (mag_pos k)).le
        _ = _ := by ring
    exact (he hr' hh).trans_eq (by ring)

end Input3LocalGreen
