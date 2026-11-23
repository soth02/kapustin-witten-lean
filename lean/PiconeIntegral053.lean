/-
Packet 053 -- the compact-interval derivative-weight (Picone) identity and its literal
finite-sum specialization.

PRIMARY CONSUMER of this packet.  It supplies the derivative-shift line of review052
MATHEMATICAL-CHECKS section 2, on compact interior intervals only:

    int_a^b p (z')^2  =  int_a^b [ p (z' - alpha z)^2 + lambda z^2 ]  +  beta(b) z(b)^2 - beta(a) z(a)^2

for 0 < a <= b < 1.  Both singular endpoints are excluded.  See FORMALIZATION-MAP053.md:
this is NOT a definition of CoreEnergyNonneg, NOT a sign statement, and does NOT supply the
projectors or identify the actual angular density.
-/
import PiconeDifferential053
import PiconeRegularity053

set_option autoImplicit false

open MeasureTheory intervalIntegral

namespace KWPicone053

/-! ### 1. The scalar compact-interval identity -/

/-- The identity in terms of the frozen named densities. -/
theorem scalar_compact_identity053_defs {a b k : ℝ} {z zd : ℝ → ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (hz : ContinuousOn z (Set.Icc a b)) (hzd : ContinuousOn zd (Set.Icc a b))
    (hderiv : ∀ h ∈ Set.Icc a b, HasDerivAt z (zd h) h) :
    (∫ h in a..b, energy053 z zd h)
      = (∫ h in a..b, residual053 k z zd h)
        + (boundary053 k z b - boundary053 k z a) := by
  have huIcc : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab
  have hBd : ∀ h ∈ Set.uIcc a b, HasDerivAt (boundary053 k z) (boundaryDeriv053 k z zd h) h := by
    intro h hh
    rw [huIcc] at hh
    obtain ⟨h0, h1⟩ := mem_domain053 ha hb hh
    exact boundary_hasDerivAt053 h0 h1 (hderiv h hh)
  have hBint : IntervalIntegrable (boundaryDeriv053 k z zd) volume a b :=
    intervalIntegrable_boundaryDeriv053 k ha hab hb hz hzd
  have hRint : IntervalIntegrable (residual053 k z zd) volume a b :=
    intervalIntegrable_residual053 k ha hab hb hz hzd
  have hFTC : (∫ h in a..b, boundaryDeriv053 k z zd h)
      = boundary053 k z b - boundary053 k z a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hBd hBint
  have hEq : Set.EqOn (energy053 z zd)
      (fun h => residual053 k z zd h + boundaryDeriv053 k z zd h) (Set.uIcc a b) := by
    intro h hh
    rw [huIcc] at hh
    obtain ⟨h0, h1⟩ := mem_domain053 ha hb hh
    exact picone_pointwise053 h0 h1 (hderiv h hh)
  calc (∫ h in a..b, energy053 z zd h)
      = ∫ h in a..b, (residual053 k z zd h + boundaryDeriv053 k z zd h) :=
        intervalIntegral.integral_congr hEq
    _ = (∫ h in a..b, residual053 k z zd h) + ∫ h in a..b, boundaryDeriv053 k z zd h :=
        intervalIntegral.integral_add hRint hBint
    _ = (∫ h in a..b, residual053 k z zd h) + (boundary053 k z b - boundary053 k z a) := by
        rw [hFTC]

/-- **Primary consumer.**  The compact-interval derivative-weight identity, written out
literally in `p`, `alpha`, `lambda`, `beta`.  Every premise is displayed: `0 < a <= b < 1`,
continuity of the profile and of its derivative on `Icc a b`, and an actual
`HasDerivAt z (zd h) h` at every point of `Icc a b`. -/
theorem scalar_compact_identity053 {a b k : ℝ} {z zd : ℝ → ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (hz : ContinuousOn z (Set.Icc a b)) (hzd : ContinuousOn zd (Set.Icc a b))
    (hderiv : ∀ h ∈ Set.Icc a b, HasDerivAt z (zd h) h) :
    (∫ h in a..b, p053 h * (zd h) ^ 2)
      = (∫ h in a..b, (p053 h * (zd h - alpha053 k h * z h) ^ 2 + lambda053 k h * (z h) ^ 2))
        + (beta053 k b * (z b) ^ 2 - beta053 k a * (z a) ^ 2) := by
  simpa [energy053, residual053, boundary053] using
    scalar_compact_identity053_defs (k := k) ha hab hb hz hzd hderiv

/-! ### 2. The three actual coefficient values, literally instantiated -/

theorem scalar_compact_identity053_zero {a b : ℝ} {z zd : ℝ → ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (hz : ContinuousOn z (Set.Icc a b)) (hzd : ContinuousOn zd (Set.Icc a b))
    (hderiv : ∀ h ∈ Set.Icc a b, HasDerivAt z (zd h) h) :
    (∫ h in a..b, p053 h * (zd h) ^ 2)
      = (∫ h in a..b, (p053 h * (zd h - alpha053 0 h * z h) ^ 2 + lambda053 0 h * (z h) ^ 2))
        + (beta053 0 b * (z b) ^ 2 - beta053 0 a * (z a) ^ 2) :=
  scalar_compact_identity053 ha hab hb hz hzd hderiv

theorem scalar_compact_identity053_one {a b : ℝ} {z zd : ℝ → ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (hz : ContinuousOn z (Set.Icc a b)) (hzd : ContinuousOn zd (Set.Icc a b))
    (hderiv : ∀ h ∈ Set.Icc a b, HasDerivAt z (zd h) h) :
    (∫ h in a..b, p053 h * (zd h) ^ 2)
      = (∫ h in a..b, (p053 h * (zd h - alpha053 1 h * z h) ^ 2 + lambda053 1 h * (z h) ^ 2))
        + (beta053 1 b * (z b) ^ 2 - beta053 1 a * (z a) ^ 2) :=
  scalar_compact_identity053 ha hab hb hz hzd hderiv

theorem scalar_compact_identity053_two {a b : ℝ} {z zd : ℝ → ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (hz : ContinuousOn z (Set.Icc a b)) (hzd : ContinuousOn zd (Set.Icc a b))
    (hderiv : ∀ h ∈ Set.Icc a b, HasDerivAt z (zd h) h) :
    (∫ h in a..b, p053 h * (zd h) ^ 2)
      = (∫ h in a..b, (p053 h * (zd h - alpha053 2 h * z h) ^ 2 + lambda053 2 h * (z h) ^ 2))
        + (beta053 2 b * (z b) ^ 2 - beta053 2 a * (z a) ^ 2) :=
  scalar_compact_identity053 ha hab hb hz hzd hderiv

/-! ### 3. The literal finite sum over `k : Fin 3` and `i : Fin 48`

`z k i` is an arbitrary family of real profiles.  The intended future application is
`z k i h = (P k (w h)) i` for constant orthogonal projectors `P 0, P 1, P 2` of ranks
12, 24, 12; **this theorem does not supply those projectors and does not identify the
left-hand side with the actual angular density** (FORMALIZATION-MAP053.md section 3).
The sums are literal finite sums of squares, never a supremum norm. -/
/-- Exchange a double finite sum with the interval integral, given summandwise
integrability.  Stated over arbitrary `Finset`s so that no `Fintype` instance has to be
unfolded during elaboration. -/
theorem integral_double_sum_finset053 {a b : ℝ} {ι κ : Type} (s : Finset ι) (t : Finset κ)
    {f : ι → κ → ℝ → ℝ}
    (hf : ∀ k ∈ s, ∀ i ∈ t, IntervalIntegrable (f k i) volume a b) :
    (∫ h in a..b, ∑ k ∈ s, ∑ i ∈ t, f k i h)
      = ∑ k ∈ s, ∑ i ∈ t, ∫ h in a..b, f k i h := by
  have hsum : ∀ k ∈ s, IntervalIntegrable (fun h => ∑ i ∈ t, f k i h) volume a b := by
    intro k hk
    have h2 : IntervalIntegrable (∑ i ∈ t, f k i) volume a b :=
      IntervalIntegrable.sum (μ := volume) t (f := fun i => f k i) (fun i hi => hf k hk i hi)
    have hfun : (∑ i ∈ t, f k i) = fun h => ∑ i ∈ t, f k i h := by
      funext h; simp
    rwa [hfun] at h2
  rw [intervalIntegral.integral_finset_sum (f := fun k h => ∑ i ∈ t, f k i h) hsum]
  exact Finset.sum_congr rfl fun k hk =>
    intervalIntegral.integral_finset_sum (fun i hi => hf k hk i hi)

/-- The `Fin 3` x `Fin 48` specialization actually used by the capstone. -/
theorem integral_double_sum053 {a b : ℝ} {f : Fin 3 → Fin 48 → ℝ → ℝ}
    (hf : ∀ k i, IntervalIntegrable (f k i) volume a b) :
    (∫ h in a..b, ∑ k : Fin 3, ∑ i : Fin 48, f k i h)
      = ∑ k : Fin 3, ∑ i : Fin 48, ∫ h in a..b, f k i h :=
  integral_double_sum_finset053 Finset.univ Finset.univ (fun k _ i _ => hf k i)

theorem sector_compact_identity053 {a b : ℝ} {z zd : Fin 3 → Fin 48 → ℝ → ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (hz : ∀ k i, ContinuousOn (z k i) (Set.Icc a b))
    (hzd : ∀ k i, ContinuousOn (zd k i) (Set.Icc a b))
    (hderiv : ∀ k i, ∀ h ∈ Set.Icc a b, HasDerivAt (z k i) (zd k i h) h) :
    (∫ h in a..b, ∑ k : Fin 3, ∑ i : Fin 48, p053 h * (zd k i h) ^ 2)
      = (∫ h in a..b, ∑ k : Fin 3, ∑ i : Fin 48,
            (p053 h * (zd k i h - alpha053 ((k : ℕ) : ℝ) h * z k i h) ^ 2
              + lambda053 ((k : ℕ) : ℝ) h * (z k i h) ^ 2))
        + ∑ k : Fin 3, ∑ i : Fin 48,
            (beta053 ((k : ℕ) : ℝ) b * (z k i b) ^ 2
              - beta053 ((k : ℕ) : ℝ) a * (z k i a) ^ 2) := by
  have hEint : ∀ (k : Fin 3) (i : Fin 48),
      IntervalIntegrable (fun h => p053 h * (zd k i h) ^ 2) volume a b := by
    intro k i
    simpa [energy053] using
      intervalIntegrable_energy053 (z := z k i) (zd := zd k i) ha hab hb (hz k i) (hzd k i)
  have hRint : ∀ (k : Fin 3) (i : Fin 48),
      IntervalIntegrable (fun h =>
        p053 h * (zd k i h - alpha053 ((k : ℕ) : ℝ) h * z k i h) ^ 2
          + lambda053 ((k : ℕ) : ℝ) h * (z k i h) ^ 2) volume a b := by
    intro k i
    simpa [residual053] using
      intervalIntegrable_residual053 (((k : ℕ) : ℝ)) (z := z k i) (zd := zd k i)
        ha hab hb (hz k i) (hzd k i)
  have hscalar : ∀ (k : Fin 3) (i : Fin 48),
      (∫ h in a..b, p053 h * (zd k i h) ^ 2)
        = (∫ h in a..b, (p053 h * (zd k i h - alpha053 ((k : ℕ) : ℝ) h * z k i h) ^ 2
              + lambda053 ((k : ℕ) : ℝ) h * (z k i h) ^ 2))
          + (beta053 ((k : ℕ) : ℝ) b * (z k i b) ^ 2
              - beta053 ((k : ℕ) : ℝ) a * (z k i a) ^ 2) := fun k i =>
    scalar_compact_identity053 (k := ((k : ℕ) : ℝ)) ha hab hb (hz k i) (hzd k i) (hderiv k i)
  calc (∫ h in a..b, ∑ k : Fin 3, ∑ i : Fin 48, p053 h * (zd k i h) ^ 2)
      = ∑ k : Fin 3, ∑ i : Fin 48, ∫ h in a..b, p053 h * (zd k i h) ^ 2 :=
        integral_double_sum053 hEint
    _ = ∑ k : Fin 3, ∑ i : Fin 48,
          ((∫ h in a..b, (p053 h * (zd k i h - alpha053 ((k : ℕ) : ℝ) h * z k i h) ^ 2
              + lambda053 ((k : ℕ) : ℝ) h * (z k i h) ^ 2))
            + (beta053 ((k : ℕ) : ℝ) b * (z k i b) ^ 2
              - beta053 ((k : ℕ) : ℝ) a * (z k i a) ^ 2)) :=
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => hscalar k i
    _ = (∑ k : Fin 3, ∑ i : Fin 48, ∫ h in a..b,
            (p053 h * (zd k i h - alpha053 ((k : ℕ) : ℝ) h * z k i h) ^ 2
              + lambda053 ((k : ℕ) : ℝ) h * (z k i h) ^ 2))
          + ∑ k : Fin 3, ∑ i : Fin 48,
            (beta053 ((k : ℕ) : ℝ) b * (z k i b) ^ 2
              - beta053 ((k : ℕ) : ℝ) a * (z k i a) ^ 2) := by
        simp [Finset.sum_add_distrib]
    _ = (∫ h in a..b, ∑ k : Fin 3, ∑ i : Fin 48,
            (p053 h * (zd k i h - alpha053 ((k : ℕ) : ℝ) h * z k i h) ^ 2
              + lambda053 ((k : ℕ) : ℝ) h * (z k i h) ^ 2))
          + ∑ k : Fin 3, ∑ i : Fin 48,
            (beta053 ((k : ℕ) : ℝ) b * (z k i b) ^ 2
              - beta053 ((k : ℕ) : ℝ) a * (z k i a) ^ 2) := by
        rw [integral_double_sum053 hRint]

end KWPicone053

#print axioms KWPicone053.scalar_compact_identity053
#print axioms KWPicone053.sector_compact_identity053
#print axioms KWPicone053.integral_double_sum053
