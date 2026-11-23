import Inst396
import Hmu370
/-! Job 396 (b)-(c): the `H_mu` quotient carrier `HmuQ = HmuSub ⧸ (ker T268 ⊓ HmuSub)` at `gamma = 1/3`
with the descended `hmuNorm`, `NormedAddCommGroup` and `NormedSpace ℝ`; completeness is the named Prop
`HmuQBanach`. `HmuQ` is a plain `def`, so its only topology is the norm topology. -/
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false

namespace KWHmu396
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWFmu370

theorem lift_add (k : ℕ) (v w : MState k) : lift k (v + w) = lift k v + lift k w := by
  funext p; simp only [lift, Pi.add_apply]; split_ifs <;> simp

theorem lift_smul (k : ℕ) (c : ℝ) (v : MState k) : lift k (c • v) = c • lift k v := by
  funext p; simp only [lift, Pi.smul_apply]; split_ifs <;> simp

theorem hF_zero (k : ℕ) (mu : ℝ) : hF k mu (0 : MState k) = 0 := by
  funext p; simp [hF]

theorem hD_zero (k : ℕ) (mu : ℝ) (i : Fin 4) : hD k mu (0 : MState k) i = 0 := by
  funext p; simp [hD, hF_zero]

/-- `H_mu` (seam-aware carrier `HmuS`, Seam272.lean:31) is a real vector subspace. -/
noncomputable def HmuSub (k : ℕ) (mu : ℝ) : Submodule ℝ (MState k) where
  carrier := HmuS k mu
  add_mem' := by
    intro v w hv hw
    obtain ⟨lv, dv, C, hC, h0, hi⟩ := hv
    obtain ⟨lw, dw, D, hD0, g0, gi⟩ := hw
    refine ⟨by rw [lift_add]; exact lv.add lw, ?_, C + D, add_nonneg hC hD0, ?_, fun i => ?_⟩
    · show DifferentiableOn ℝ (hF k mu (v + w)) (Q0box k)
      rw [hF_add]; exact dv.add dw
    · show C0Bound k (1/3) (C + D) (hF k mu (v + w))
      rw [hF_add]; exact C0Bound_add h0 g0
    · show C0Bound k (1/3) (C + D) (hD k mu (v + w) i)
      exact C0Bound_congr (fun p hp => (hD_add k mu v w ⟨lv, dv, C, hC, h0, hi⟩ ⟨lw, dw, D, hD0, g0, gi⟩ i p hp).symm)
        (C0Bound_add (hi i) (gi i))
  zero_mem' := by
    refine ⟨by rw [show lift k (0 : MState k) = 0 by funext p; simp [lift]]; exact differentiableOn_const 0,
      ?_, 0, le_rfl, ?_, fun i => ?_⟩
    · show DifferentiableOn ℝ (hF k mu 0) (Q0box k)
      rw [hF_zero]; exact differentiableOn_const 0
    · show C0Bound k (1/3) 0 (hF k mu 0)
      rw [hF_zero]; exact C0Bound_zero k (1/3)
    · show C0Bound k (1/3) 0 (hD k mu 0 i)
      rw [hD_zero]; exact C0Bound_zero k (1/3)
  smul_mem' := by
    intro c v hv
    obtain ⟨lv, dv, C, hC, h0, hi⟩ := hv
    refine ⟨by rw [lift_smul]; exact lv.const_smul c, ?_, |c| * C, mul_nonneg (abs_nonneg c) hC, ?_, fun i => ?_⟩
    · show DifferentiableOn ℝ (hF k mu (c • v)) (Q0box k)
      rw [hF_smul]; exact dv.const_smul c
    · show C0Bound k (1/3) (|c| * C) (hF k mu (c • v))
      rw [hF_smul]; exact C0Bound_smul c h0
    · show C0Bound k (1/3) (|c| * C) (hD k mu (c • v) i)
      exact C0Bound_congr (fun p hp => (hD_smul k mu c v ⟨lv, dv, C, hC, h0, hi⟩ i p hp).symm)
        (C0Bound_smul c (hi i))

/-- `ker T268 ⊓ HmuSub`, as a submodule of the subtype `HmuSub`. -/
def Kh (k : ℕ) (mu : ℝ) : Submodule ℝ (HmuSub k mu) := (LinearMap.ker (T268 k)).comap (HmuSub k mu).subtype

/-- (b) The quotient carrier `H_mu = HmuSub ⧸ (ker T268 ⊓ HmuSub)` at `gamma = 1/3`. -/
def HmuQ (k : ℕ) (mu : ℝ) : Type := HmuSub k mu ⧸ Kh k mu

instance (k : ℕ) (mu : ℝ) : AddCommGroup (HmuQ k mu) :=
  inferInstanceAs (AddCommGroup (HmuSub k mu ⧸ Kh k mu))

instance (k : ℕ) (mu : ℝ) : Module ℝ (HmuQ k mu) :=
  inferInstanceAs (Module ℝ (HmuSub k mu ⧸ Kh k mu))

/-- Quotient map. -/
def mkH (k : ℕ) (mu : ℝ) : HmuSub k mu →ₗ[ℝ] HmuQ k mu := (Kh k mu).mkQ

/-- `T268` descended to the quotient. -/
def Tq (k : ℕ) (mu : ℝ) : HmuQ k mu →ₗ[ℝ] StateField :=
  (Kh k mu).liftQ ((T268 k).comp (HmuSub k mu).subtype) (fun _ hx => hx)

theorem Tq_mk {k : ℕ} {mu : ℝ} (v : HmuSub k mu) : Tq k mu (mkH k mu v) = T268 k v := rfl

theorem mkH_surj {k : ℕ} {mu : ℝ} (x : HmuQ k mu) : ∃ v, mkH k mu v = x :=
  Submodule.Quotient.mk_surjective _ x

theorem mkH_eq_zero {k : ℕ} {mu : ℝ} (v : HmuSub k mu) : mkH k mu v = 0 ↔ T268 k v = 0 :=
  Submodule.Quotient.mk_eq_zero (Kh k mu)

/-- The descended `hmuNorm`, defined through `Tq` (well defined by construction). -/
def hq (k : ℕ) (mu : ℝ) (x : HmuQ k mu) : ℝ :=
  c0Norm k (1/3) (fun p : Point => (rS (p 3)) ^ (-mu) • Tq k mu x p) +
    ∑ i : Fin 4, c0Norm k (1/3) (fun p : Point =>
      rS (p 3) • fderiv ℝ (fun p : Point => (rS (p 3)) ^ (-mu) • Tq k mu x p) p (Pi.single i 1))

theorem hq_mk {k : ℕ} {mu : ℝ} (v : HmuSub k mu) : hq k mu (mkH k mu v) = hmuNorm k (1/3) mu (v : MState k) := rfl

theorem hq_zero (k : ℕ) (mu : ℝ) : hq k mu 0 = 0 := by
  rw [← map_zero (mkH k mu), hq_mk]
  exact hmuNorm_of_T_zero k mu _ (by simp)

theorem hq_add_le {k : ℕ} {mu : ℝ} (x y : HmuQ k mu) : hq k mu (x + y) ≤ hq k mu x + hq k mu y := by
  obtain ⟨v, rfl⟩ := mkH_surj x; obtain ⟨w, rfl⟩ := mkH_surj y
  rw [← map_add, hq_mk, hq_mk, hq_mk, Submodule.coe_add]
  exact hmuNorm_add k mu _ _ v.2 w.2

theorem hq_smul {k : ℕ} {mu : ℝ} (c : ℝ) (x : HmuQ k mu) : hq k mu (c • x) = |c| * hq k mu x := by
  obtain ⟨v, rfl⟩ := mkH_surj x
  rw [← map_smul, hq_mk, hq_mk, Submodule.coe_smul]
  exact hmuNorm_smul k mu c _ v.2

theorem hq_neg {k : ℕ} {mu : ℝ} (x : HmuQ k mu) : hq k mu (-x) = hq k mu x := by
  rw [← neg_one_smul ℝ x, hq_smul, abs_neg, abs_one, one_mul]

theorem hq_eq_zero {k : ℕ} {mu : ℝ} (x : HmuQ k mu) (h : hq k mu x = 0) : x = 0 := by
  obtain ⟨v, rfl⟩ := mkH_surj x
  rw [hq_mk] at h
  exact (mkH_eq_zero v).2 (hmuNorm_eq_zero k mu _ v.2 h)

/-- The descended functional as an `AddGroupNorm`. -/
def hNormG (k : ℕ) (mu : ℝ) : AddGroupNorm (HmuQ k mu) where
  toFun := hq k mu
  map_zero' := hq_zero k mu
  add_le' := hq_add_le
  neg' := hq_neg
  eq_zero_of_map_eq_zero' := hq_eq_zero

/-- (b) `NormedAddCommGroup` on the `H_mu` quotient carrier. -/
instance instNormedAddCommGroupHmuQ (k : ℕ) (mu : ℝ) : NormedAddCommGroup (HmuQ k mu) :=
  (hNormG k mu).toNormedAddCommGroup

theorem norm_mkH {k : ℕ} {mu : ℝ} (v : HmuSub k mu) : ‖mkH k mu v‖ = hmuNorm k (1/3) mu (v : MState k) := hq_mk v

/-- (b) `NormedSpace ℝ` on the `H_mu` quotient carrier. -/
instance instNormedSpaceHmuQ (k : ℕ) (mu : ℝ) : NormedSpace ℝ (HmuQ k mu) where
  norm_smul_le c x := by
    show hq k mu (c • x) ≤ ‖c‖ * hq k mu x
    rw [hq_smul, Real.norm_eq_abs]

/-- (b) Named target: the `H_mu` quotient carrier is Banach. -/
def HmuQBanach (k : ℕ) (mu : ℝ) : Prop := CompleteSpace (HmuQ k mu)

/-- (c) Non-vacuity: the 272 witness `vH` gives a non-zero class. -/
def vHq (k : ℕ) (mu : ℝ) : HmuQ k mu := mkH k mu ⟨vH k mu, vH_in_HmuS k mu⟩

theorem vHq_norm_pos (k : ℕ) (mu : ℝ) : 0 < ‖vHq k mu‖ := by
  unfold vHq; rw [norm_mkH]; exact hmuNorm_vH_pos k mu

theorem vHq_ne_zero (k : ℕ) (mu : ℝ) : vHq k mu ≠ 0 := norm_pos_iff.1 (vHq_norm_pos k mu)

instance HmuQ_nontrivial (k : ℕ) (mu : ℝ) : Nontrivial (HmuQ k mu) := ⟨⟨vHq k mu, 0, vHq_ne_zero k mu⟩⟩

/-- (C2) a class that is zero in `hmuNorm` has representatives in `ker T268`. -/
theorem C2_norm_zero_ker {k : ℕ} {mu : ℝ} (v : HmuSub k mu) (h : ‖mkH k mu v‖ = 0) :
    (v : MState k) ∈ LinearMap.ker (T268 k) := by
  rw [LinearMap.mem_ker, ← mkH_eq_zero]; exact norm_eq_zero.1 h

end KWHmu396
