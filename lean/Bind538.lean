import Order538
import LitLift536
set_option autoImplicit false
noncomputable section
namespace KWLitOrd538
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWHmu396 KWLit

noncomputable def mwLitOrder : ℕ := 1

theorem scaledC1InteriorOrd_one (r : ℝ → ℝ) (k : ℕ) (mu : ℝ) (u : MState k) :
    ScaledC1InteriorOrd mwLitOrder r k mu u ↔ ScaledC1Interior r k mu u := Iff.rfl
theorem hmuSLitOrd_one (k : ℕ) (mu : ℝ) : HmuSLitOrd mwLitOrder k mu = HmuSLit k mu := rfl
theorem hmuS1LitOrd_one (k : ℕ) (mu : ℝ) : HmuS1LitOrd mwLitOrder k mu = HmuS1Lit k mu := rfl
theorem xlamS1LitOrd_one (k : ℕ) (lam : ℝ) : XlamS1LitOrd mwLitOrder k lam = XlamS1Lit k lam := rfl
theorem ksetS1LitOrd_one (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (lam : ℝ) :
    KsetS1LitOrd mwLitOrder k Lm lam = KsetS1Lit k Lm lam := rfl
theorem hmuSubLitOrd_one (k : ℕ) (mu : ℝ) : HmuSubLitOrd mwLitOrder k mu = HmuSubLit k mu := rfl

-- C2: membership rows expose the exact accepted carrier constants, without restating them.
theorem hmuSLitOrd_mem_iff (n k : ℕ) (mu : ℝ) (u : MState k) :
    u ∈ HmuSLitOrd n k mu ↔ u ∈ HmuS k mu ∧ ScaledC1InteriorOrd n rS k mu u := Iff.rfl
theorem hmuS1LitOrd_mem_iff (n k : ℕ) (mu : ℝ) (u : MState k) :
    u ∈ HmuS1LitOrd n k mu ↔ u ∈ KWOneSided419.HmuS1 k mu ∧
      ScaledC1InteriorOrd n KWOneSided419.rS1 k mu u := Iff.rfl
theorem xlamS1LitOrd_mem_iff (n k : ℕ) (lam : ℝ) (u : MState k) :
    u ∈ XlamS1LitOrd n k lam ↔ u ∈ KWOneSided419.XlamS1 k lam ∧
      ScaledC1InteriorOrd n KWOneSided419.rS1 k lam u := Iff.rfl
theorem ksetS1LitOrd_restriction_iff (n k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k)
    (lam : ℝ) (u : MState k) :
    u ∈ KsetS1LitOrd n k Lm lam ↔ u ∈ KWOneSided419.KsetS1 k Lm lam ∧
      ScaledC1InteriorOrd n KWOneSided419.rS1 k lam u := Iff.rfl
theorem hmuSubLitOrd_mem_iff (n k : ℕ) (mu : ℝ) (u : MState k) :
    u ∈ HmuSubLitOrd n k mu ↔ u ∈ HmuSLitOrd n k mu := Iff.rfl

-- Reuse the accepted LIFT exports through the new inclusions.
theorem hmuSLitOrd_forall (n k : ℕ) (mu : ℝ) (P : MState k → Prop)
    (hP : ∀ u ∈ HmuS k mu, P u) : ∀ u ∈ HmuSLitOrd n k mu, P u :=
  KWLitLift.lift_forall (hmuSLitOrd_subset n k mu) hP
theorem hmuS1LitOrd_forall (n k : ℕ) (mu : ℝ) (P : MState k → Prop)
    (hP : ∀ u ∈ KWOneSided419.HmuS1 k mu, P u) : ∀ u ∈ HmuS1LitOrd n k mu, P u :=
  KWLitLift.lift_forall (hmuS1LitOrd_subset n k mu) hP
theorem xlamS1LitOrd_forall (n k : ℕ) (lam : ℝ) (P : MState k → Prop)
    (hP : ∀ u ∈ KWOneSided419.XlamS1 k lam, P u) : ∀ u ∈ XlamS1LitOrd n k lam, P u :=
  KWLitLift.lift_forall (xlamS1LitOrd_subset n k lam) hP
theorem ksetS1LitOrd_forall (n k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k)
    (lam : ℝ) (P : MState k → Prop)
    (hP : ∀ u ∈ KWOneSided419.KsetS1 k Lm lam, P u) : ∀ u ∈ KsetS1LitOrd n k Lm lam, P u :=
  KWLitLift.lift_forall (ksetS1LitOrd_subset n k Lm lam) hP

-- This specializes the accepted general quotient construction; no new quotient theory.
theorem quotient_forall (n k : ℕ) (mu : ℝ) (P : HmuQ k mu → Prop)
    (hP : ∀ q, P q) :
    ∀ q : KWLitLift.restrictedQuot (HmuSubLitOrd n k mu) (hmuSubLitOrd_le n k mu),
      P (KWLitLift.restrictedQuotMap (HmuSubLitOrd n k mu) (hmuSubLitOrd_le n k mu) q) :=
  fun q => hP (KWLitLift.restrictedQuotMap _ _ q)

theorem order_one_quotient_seam (k : ℕ) (mu : ℝ) :
    KWLitLift.restrictedQuot (HmuSubLitOrd mwLitOrder k mu) (hmuSubLitOrd_le mwLitOrder k mu) =
      KWLitLift.HmuQLit k mu := rfl
end KWLitOrd538