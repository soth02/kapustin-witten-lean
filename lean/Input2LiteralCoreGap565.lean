import Input2AngularSALiteral538
import Input2CoreGapOfModes548
import Input2CoreTransfer550
import Input2MemProject549
import Input2WcsSmooth550

set_option autoImplicit false

open KWSzaHtail258 Input2PolarTensorCore946 KWStaticKWAlgebra Input2ChargeOnePotentialClifford269 MeasureTheory
open scoped ContDiff BigOperators InnerProductSpace

namespace Input2LiteralCoreGap565

/-- `hC0le`: the band subcore `C0` (tsupport in `{0 < n₂ ∧ n₂ < 1}`) lies in the represented
core `C` (tsupport in `{0 < n₂}`), from the two membership characterizations. -/
theorem band_le_core
    (C : Submodule ℂ (Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
      {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})))
    (hC : ∀ x : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}),
      x ∈ C ↔ ∃ f : Euc3 → CValue,
        (ContDiff ℝ ∞ f ∧ tsupport (fun n : Sphere3 => f (n : Euc3)) ⊆
          {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}) ∧
        ∃ hi : MemLp (fun n : Sphere3 => f (n : Euc3)) 2
            ((volume : Measure Euc3).toSphere.restrict
              {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}),
          hi.toLp (fun n : Sphere3 => f (n : Euc3)) = x)
    (C0 : Submodule ℂ (Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
      {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})))
    (hC0 : ∀ x : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}),
      x ∈ C0 ↔ ∃ f : Euc3 → CValue,
        (ContDiff ℝ ∞ f ∧ tsupport (fun n : Sphere3 => f (n : Euc3)) ⊆
          {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3) ∧ (n : Euc3) (2 : Fin 3) < 1}) ∧
        ∃ hi : MemLp (fun n : Sphere3 => f (n : Euc3)) 2
            ((volume : Measure Euc3).toSphere.restrict
              {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}),
          hi.toLp (fun n : Sphere3 => f (n : Euc3)) = x) :
    C0 ≤ C := by
  intro x hx
  obtain ⟨f, ⟨hf, hKf⟩, hi, rfl⟩ := (hC0 x).mp hx
  exact (hC _).mpr ⟨f, ⟨hf, fun n hn => (hKf hn).1⟩, hi, rfl⟩

/-- `hmem0`: accepted memproject-1587 `polefree_project_mem` at the literal datum
(`rho := D.rho`, `W := D.W`, `U := D.U`), with `hrhoc`, `hrho` from circlehb-1576 and
`hWj` from wcssmooth-1584. -/
theorem band_project_mem
    (Dcs : ℝ → ℝ → Vec → Vec)
    (hDcs : ∀ (c s : ℝ) (v : Vec), Dcs c s v = ![v 0, (c ^ 2 - s ^ 2) * v 1 - (2 * s * c) * v 2,
      (2 * s * c) * v 1 + (c ^ 2 - s ^ 2) * v 2])
    (Grcs : ℝ → ℝ → (Fin 8 → Vec) → (Fin 8 → Vec))
    (hGrcs : ∀ (c s : ℝ) (w : Fin 8 → Vec), Grcs c s w = ![Dcs c s (w 0),
      Dcs c s (c • w 1 - s • w 2), Dcs c s (s • w 1 + c • w 2), Dcs c s (w 3), Dcs c s (w 4),
      Dcs c s (c • w 5 - s • w 6), Dcs c s (s • w 5 + c • w 6), Dcs c s (w 7)])
    (Wcs : ℝ → ℝ → CValue → CValue)
    (hWcs : ∀ (c s : ℝ) (z : CValue), Wcs c s z = KWPairPrincipal314.complexify
      (Grcs c s (KWPairPrincipal314.reSlots z)) (Grcs c s (KWPairPrincipal314.imSlots z)))
    (D : KWCircle.Datum (F := CValue) ((volume : Measure Euc3).toSphere.restrict
      {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}))
    (hrho : ∀ (s : ℝ) (n : Sphere3), ((D.rho s n : Sphere3) : Euc3) =
      (_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm
        ![Real.cos s * (n : Euc3) 0 + Real.sin s * (n : Euc3) 1,
          -(Real.sin s * (n : Euc3) 0) + Real.cos s * (n : Euc3) 1, (n : Euc3) 2])
    (hW : ∀ (s : ℝ) (z : CValue), D.W s z = Wcs (Real.cos s) (Real.sin s) z)
    (hc : ∀ x : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}), Continuous (fun s : ℝ => D.U s x))
    (C0 : Submodule ℂ (Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
      {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})))
    (hC0 : ∀ x : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}),
      x ∈ C0 ↔ ∃ f : Euc3 → CValue,
        (ContDiff ℝ ∞ f ∧ tsupport (fun n : Sphere3 => f (n : Euc3)) ⊆
          {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3) ∧ (n : Euc3) (2 : Fin 3) < 1}) ∧
        ∃ hi : MemLp (fun n : Sphere3 => f (n : Euc3)) 2
            ((volume : Measure Euc3).toSphere.restrict
              {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}),
          hi.toLp (fun n : Sphere3 => f (n : Euc3)) = x) :
    ∀ (k : ℤ) (u : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})),
      u ∈ C0 → CirclePairing1416.project D.U k u ∈ C0 :=
  Input2MemProject549.polefree_project_mem D.rho
    (Input2CircleHbLiteral538.rho_continuous Dcs hDcs Grcs hGrcs Wcs hWcs D hrho) D.mp
    (Input2CircleHbLiteral538.rho_coord D hrho) D.W
    (Input2WcsSmooth550.literal_fibre_smooth Dcs hDcs Grcs hGrcs Wcs hWcs D.W hW) D.U
    D.representative hc C0 hC0

/-- `hgap0`: accepted coregapmodes-1585 `core_gap_of_modes` at `H := K`, `U := D.U`,
`β := 3/4`, with the group laws from `KWCircle.Datum` and the per-mode bound in the
all-`k` type-`k` form (`hwC := hC0le hw`). No literal `C`/`B` context is used. -/
theorem band_gap_of_modes
    (D : KWCircle.Datum (F := CValue) ((volume : Measure Euc3).toSphere.restrict
      {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}))
    (C : Submodule ℂ (Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
      {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})))
    (hCd : Dense (C : Set (Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
      {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}))))
    (B : C →ₗ[ℂ] C)
    (hBs : ∀ u v : C, ⟪(B u : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})), (v : Lp CValue 2
        ((volume : Measure Euc3).toSphere.restrict {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}))⟫_ℂ =
      ⟪(u : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})), (B v : Lp CValue 2
        ((volume : Measure Euc3).toSphere.restrict {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}))⟫_ℂ)
    (hc : ∀ x : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}), Continuous (fun s : ℝ => D.U s x))
    (hp : ∀ (s : ℝ) (u : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})), u ∈ C → D.U s u ∈ C)
    (hb : ∀ (s : ℝ) (u : C), (B ⟨D.U s u, hp s u u.property⟩ : Lp CValue 2
        ((volume : Measure Euc3).toSphere.restrict {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})) =
      D.U s (B u))
    (C0 : Submodule ℂ (Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
      {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})))
    (hC0le : C0 ≤ C)
    (hmem0 : ∀ (k : ℤ) (u : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})),
      u ∈ C0 → CirclePairing1416.project D.U k u ∈ C0)
    (hmode' : ∀ (k : ℤ) (w : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})) (hw : w ∈ C0) (hwC : w ∈ C),
      (∀ t : ℝ, D.U t w = CirclePairing1416.phase k t • w) →
        (3 / 4 : ℝ) * ‖w‖ ≤ ‖(B ⟨w, hwC⟩ : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
          {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}))‖) :
    ∀ (u : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})) (hu : u ∈ C0),
      (3 / 4 : ℝ) * ‖u‖ ≤ ‖(B ⟨u, hC0le hu⟩ : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
          {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}))‖ :=
  fun u hu => Input2CoreGapOfModes548.core_gap_of_modes D.U hc (fun s => D.period_U s)
    (fun s t x => by rw [D.add_U, ContinuousLinearMap.comp_apply]) D.zero_U
    (fun s x => D.norm_U s x) C hCd B hBs hp hb C0 hC0le hmem0 (3 / 4) (by norm_num)
    (fun k w hw ht => hmode' k w hw (hC0le hw) ht) u hu

/-- Conclusion step, generic in the Hilbert space (no literal `C`/`B` context): accepted
coretransfer-1583 `core_transfer` at `β := 3/4`, with the `hdense'` adapter
(`⟨w, hwC⟩` and `⟨w, hC0le hw⟩` are the same subtype element by proof irrelevance). -/
theorem gap_transfer {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (C : Submodule ℂ H) (B : C →ₗ[ℂ] C) (C0 : Submodule ℂ H) (hC0le : C0 ≤ C)
    (hgap0 : ∀ (u : H) (hu : u ∈ C0), (3 / 4 : ℝ) * ‖u‖ ≤ ‖(B ⟨u, hC0le hu⟩ : H)‖)
    (hdense' : ∀ (u : C) (ε : ℝ), 0 < ε → ∃ (w : H) (hw : w ∈ C0) (hwC : w ∈ C),
      ‖w - (u : H)‖ < ε ∧ ‖(B ⟨w, hwC⟩ : H) - (B u : H)‖ < ε) :
    ∀ u : C, (3 / 4 : ℝ) * ‖(u : H)‖ ≤ ‖(B u : H)‖ := by
  have hdense : ∀ (u : C) (ε : ℝ), 0 < ε → ∃ (w : H) (hw : w ∈ C0),
      ‖w - (u : H)‖ < ε ∧ ‖(B ⟨w, hC0le hw⟩ : H) - (B u : H)‖ < ε := by
    intro u ε hε
    obtain ⟨w, hw, hwC, h1, h2⟩ := hdense' u ε hε
    exact ⟨w, hw, h1, h2⟩
  exact Input2CoreTransfer550.core_transfer C B C0 hC0le (3 / 4) hgap0 hdense

theorem literal_core_gap_cond
    (C : Submodule ℂ (Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
      {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})))
    (hC : ∀ x : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}),
      x ∈ C ↔ ∃ f : Euc3 → CValue,
        (ContDiff ℝ ∞ f ∧ tsupport (fun n : Sphere3 => f (n : Euc3)) ⊆
          {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}) ∧
        ∃ hi : MemLp (fun n : Sphere3 => f (n : Euc3)) 2
            ((volume : Measure Euc3).toSphere.restrict
              {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}),
          hi.toLp (fun n : Sphere3 => f (n : Euc3)) = x)
    (B : C →ₗ[ℂ] C)
    (hBeval : ∀ (f : Euc3 → CValue),
      (ContDiff ℝ ∞ f ∧ tsupport (fun n : Sphere3 => f (n : Euc3)) ⊆
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}) →
      ∀ (hi : MemLp (fun n : Sphere3 => f (n : Euc3)) 2
          ((volume : Measure Euc3).toSphere.restrict
            {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}))
        (ho : MemLp (fun n : Sphere3 =>
          (∑ j : Fin 3,
            Input2ActualAngularPrincipal268.tangentialC (fun i => (n : Euc3) i) j
              (fderiv ℝ f (n : Euc3)
                ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) -
          Input2ActualRadialClifford268.radialGamma (fun j => (n : Euc3) j)
            (Input2ChargeOnePotentialClifford269.complexPot (fun j => (n : Euc3) j)
              (((n : Euc3) 2)⁻¹ + (n : Euc3) 2) (((n : Euc3) 2)⁻¹) ((n : Euc3) 0)
              ((n : Euc3) 1) (f (n : Euc3))) - f (n : Euc3)) 2
          ((volume : Measure Euc3).toSphere.restrict
            {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})),
        ∃ hx : hi.toLp (fun n : Sphere3 => f (n : Euc3)) ∈ C,
          (B ⟨hi.toLp (fun n : Sphere3 => f (n : Euc3)), hx⟩ :
            Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
              {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})) =
          ho.toLp (fun n : Sphere3 =>
            (∑ j : Fin 3,
              Input2ActualAngularPrincipal268.tangentialC (fun i => (n : Euc3) i) j
                (fderiv ℝ f (n : Euc3)
                  ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) -
            Input2ActualRadialClifford268.radialGamma (fun j => (n : Euc3) j)
              (Input2ChargeOnePotentialClifford269.complexPot (fun j => (n : Euc3) j)
                (((n : Euc3) 2)⁻¹ + (n : Euc3) 2) (((n : Euc3) 2)⁻¹) ((n : Euc3) 0)
                ((n : Euc3) 1) (f (n : Euc3))) - f (n : Euc3)))
    (Dcs : ℝ → ℝ → Vec → Vec)
    (hDcs : ∀ (c s : ℝ) (v : Vec), Dcs c s v = ![v 0, (c ^ 2 - s ^ 2) * v 1 - (2 * s * c) * v 2,
      (2 * s * c) * v 1 + (c ^ 2 - s ^ 2) * v 2])
    (Grcs : ℝ → ℝ → (Fin 8 → Vec) → (Fin 8 → Vec))
    (hGrcs : ∀ (c s : ℝ) (w : Fin 8 → Vec), Grcs c s w = ![Dcs c s (w 0),
      Dcs c s (c • w 1 - s • w 2), Dcs c s (s • w 1 + c • w 2), Dcs c s (w 3), Dcs c s (w 4),
      Dcs c s (c • w 5 - s • w 6), Dcs c s (s • w 5 + c • w 6), Dcs c s (w 7)])
    (Wcs : ℝ → ℝ → CValue → CValue)
    (hWcs : ∀ (c s : ℝ) (z : CValue), Wcs c s z = KWPairPrincipal314.complexify
      (Grcs c s (KWPairPrincipal314.reSlots z)) (Grcs c s (KWPairPrincipal314.imSlots z)))
    (D : KWCircle.Datum (F := CValue) ((volume : Measure Euc3).toSphere.restrict
      {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}))
    (hrho : ∀ (s : ℝ) (n : Sphere3), ((D.rho s n : Sphere3) : Euc3) =
      (_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm
        ![Real.cos s * (n : Euc3) 0 + Real.sin s * (n : Euc3) 1,
          -(Real.sin s * (n : Euc3) 0) + Real.cos s * (n : Euc3) 1, (n : Euc3) 2])
    (hW : ∀ (s : ℝ) (z : CValue), D.W s z = Wcs (Real.cos s) (Real.sin s) z)
    (C0 : Submodule ℂ (Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
      {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})))
    (hC0 : ∀ x : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}),
      x ∈ C0 ↔ ∃ f : Euc3 → CValue,
        (ContDiff ℝ ∞ f ∧ tsupport (fun n : Sphere3 => f (n : Euc3)) ⊆
          {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3) ∧ (n : Euc3) (2 : Fin 3) < 1}) ∧
        ∃ hi : MemLp (fun n : Sphere3 => f (n : Euc3)) 2
            ((volume : Measure Euc3).toSphere.restrict
              {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}),
          hi.toLp (fun n : Sphere3 => f (n : Euc3)) = x)
    (hmode' : ∀ (k : ℤ) (w : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})) (hw : w ∈ C0) (hwC : w ∈ C),
      (∀ t : ℝ, D.U t w = CirclePairing1416.phase k t • w) →
        (3 / 4 : ℝ) * ‖w‖ ≤ ‖(B ⟨w, hwC⟩ : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
          {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}))‖)
    (hdense' : ∀ (u : C) (ε : ℝ), 0 < ε → ∃ (w : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})) (hw : w ∈ C0) (hwC : w ∈ C),
      ‖w - (u : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}))‖ < ε ∧
      ‖(B ⟨w, hwC⟩ : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
          {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})) -
        (B u : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
          {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}))‖ < ε) :
    ∀ u : C, (3 / 4 : ℝ) * ‖(u : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}))‖ ≤
      ‖(B u : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}))‖ := by
  -- hc, hp: accepted circlehchp-1577 (as 538 src:139-140).
  obtain ⟨hc, hp⟩ := Input2CircleBindersLiteral538.circle_hc_hp C hC B hBeval Dcs hDcs Grcs hGrcs
    Wcs hWcs D hrho hW
  -- hb: accepted circlehb-1576 at that hp (538 src:142-143).
  have hb := Input2CircleHbLiteral538.circle_hb C hC B hBeval Dcs hDcs Grcs hGrcs Wcs hWcs D hrho
    hW hp
  -- hBs: accepted literalsymmetric-1512 (538 src:148).
  have hBs := Input2RepresentedSymmetric516.represented_symmetric C hC B hBeval
  -- hCd: verified rule-40 binding SUPPLIER:input2-angularsa-1582-52febe:core_dense.
  have hCd := Input2AngularSALiteral538.core_dense C hC
  have hC0le := band_le_core C hC C0 hC0
  have hmem0 := band_project_mem Dcs hDcs Grcs hGrcs Wcs hWcs D hrho hW hc C0 hC0
  have hgap0 := band_gap_of_modes D C hCd B hBs hc hp hb C0 hC0le hmem0 hmode'
  -- conclusion: accepted coretransfer-1583 through the generic `gap_transfer`
  -- (elaborated first, then closed: advice L-338ad154a317).
  have h := gap_transfer C B C0 hC0le hgap0 hdense'
  exact h

end Input2LiteralCoreGap565
