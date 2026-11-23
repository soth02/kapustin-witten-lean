import Bridge381
import Row395
/-! Job 410 (MW-HYP-CONJ-B-Lean): MW-HYP conjunct (B) `KsetS k Lm lam ⊆ HmuS k mu` (lam < mu < 1).
(a) `ConjB` is the second conjunct of `KWMW248.MWHyp` (Model248.lean:35-36) at the 272 seam carriers
(Seam272.lean:39-40); `MWHypS_split` checks this by `Iff.rfl`. Read-set: (B) reads only `Lm` (through
`KsetS`); it reads none of `ext`, `extS`, `T`, `Gm`. (b) Both accepted `L0` objects are bound:
`KWL0350.L0 k` (149 background, the card's `L0`) and `KWL0321.PhysLm0 k` (321 seam binding); on kernel
elements they agree below height 2 (`KsetS_L0_phys_lo`, via 381 `bridge_sub`). (c) Kernel regularity is kept
as ONE named Prop on the 268 carriers (`KerReg268`), from which (B) follows (`ConjB_of_KerReg268`). -/
noncomputable section
open Set

namespace KWConjB410
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWL0321 KWL0350

/-- MW-HYP conjunct (B) on the seam carriers, for a given `Lm` (no `Gm`: (B) does not read it). -/
def ConjB (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (lam : ℝ) : Prop :=
  ∀ mu : ℝ, lam < mu → mu < 1 → KsetS k Lm lam ⊆ HmuS k mu

/-- Read-set row (kernel form): `MWHypS` is conjunct (A) (reads `Lm`, `Gm`) and `ConjB` (reads `Lm` only). -/
theorem MWHypS_split (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (Gm : MSource k →ₗ[ℝ] MState k) (lam : ℝ) :
    MWHypS k Lm Gm lam ↔
      (∀ x ∈ XlamS k lam, KWMW248.R1m (D268 k Lm Gm) x ∈ KsetS k Lm lam) ∧ ConjB k Lm lam :=
  Iff.rfl

/-- (B) does not read `Gm`: `MWHypS` at ANY `Gm` yields the same `ConjB`. -/
theorem ConjB_of_MWHypS (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (Gm : MSource k →ₗ[ℝ] MState k) (lam : ℝ)
    (h : MWHypS k Lm Gm lam) : ConjB k Lm lam := h.2

/-- (b) (B) at the card's `L0` (the 350 object bridged by 381). -/
def ConjB_L0 (k : ℕ) (lam : ℝ) : Prop := ConjB k (KWL0350.L0 k) lam

/-- (b) (B) at the 321 seam binding `PhysLm0` (the twin candidate). -/
def ConjB_Phys (k : ℕ) (lam : ℝ) : Prop := ConjB k (KWL0321.PhysLm0 k) lam

theorem ConjB_L0_unfold (k : ℕ) (lam : ℝ) :
    ConjB_L0 k lam ↔ ∀ mu : ℝ, lam < mu → mu < 1 → KsetS k (KWL0350.L0 k) lam ⊆ HmuS k mu := Iff.rfl

/-- Kernel elements lie in the linearity domain `DomT k` (Xlam's first clause is DomT's carrier). -/
theorem KsetS_sub_DomT (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (lam : ℝ) {u : MState k}
    (hu : u ∈ KsetS k Lm lam) : u ∈ DomT k := hu.1.2.1

/-- Binder link (381 bridge): an `L0`-kernel element is `PhysLm0`-harmonic at chart points below height 2. -/
theorem KsetS_L0_phys_lo (k : ℕ) (lam : ℝ) {u : MState k} (hu : u ∈ KsetS k (KWL0350.L0 k) lam) (m : MPt k)
    (hm : chart k m ∈ Q0box k → chart k m 3 < 2) : KWL0321.PhysLm0 k u m = 0 := by
  rw [← KWBridge381.bridge_sub k (KsetS_sub_DomT k _ lam hu) m hm, hu.2]; rfl

/-- R-395-LM, structural half: at `Lm = 0` the kernel carrier is all of `XlamS`. -/
theorem KsetS_zero (k : ℕ) (lam : ℝ) : KsetS k 0 lam = XlamS k lam := by
  ext u; simp [KsetS]

/-- (c) The ONE named Prop (kernel regularity) on the 268 carriers. -/
def KerReg268 (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (lam : ℝ) : Prop :=
  ∀ mu : ℝ, lam < mu → mu < 1 → Kset k Lm lam ⊆ Hmu k mu

/-- (c) (B) from the named Prop: the seam clause is inherited from `XlamS`. -/
theorem ConjB_of_KerReg268 (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (lam : ℝ) (h : KerReg268 k Lm lam) :
    ConjB k Lm lam := fun mu h1 h2 _ hu => ⟨hu.1.1, h mu h1 h2 (KsetS_sub k Lm lam hu)⟩

theorem ConjB_L0_of_KerReg268 (k : ℕ) (lam : ℝ) (h : KerReg268 k (KWL0350.L0 k) lam) : ConjB_L0 k lam :=
  ConjB_of_KerReg268 k _ lam h

/-- C2 (separation): the named Prop ranges over a strictly larger kernel set than (B) (the 268 seam field). -/
theorem C2_Kset_strict (Lm : MState 0 →ₗ[ℝ] MSource 0) (lam : ℝ) (h0 : Lm KWMW268Seam.u = 0) :
    KWMW268Seam.u ∈ Kset 0 Lm lam ∧ KWMW268Seam.u ∉ KsetS 0 Lm lam :=
  ⟨⟨KWMW268Seam.u_in_Xlam lam, h0⟩, KWMW272.u_not_KsetS Lm lam⟩

theorem C2_Kset_strict_zero (lam : ℝ) :
    KWMW268Seam.u ∈ Kset 0 0 lam ∧ KWMW268Seam.u ∉ KsetS 0 0 lam :=
  C2_Kset_strict 0 lam rfl

end KWConjB410
