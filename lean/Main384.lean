import First384
/-! Job 384: weighted C2. `wW k mu = r^mu * wT k` is in `HmuS k mu` for EVERY real `mu` and every `k`;
the accepted inclusion `KWG2328.HmuS_sub_HmuS2` carries it into `HmuS2 k mu`, where it is tangentially
non-constant. Reuses accepted `KWG2366.Phi_BL`, `Psi_BL` (via `BL_prod_trig`), `c0_of_BL`, `deriv_val`. -/
noncomputable section
open Set Filter Metric
open scoped Topology Classical

namespace KWG2384
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWMW272R KWHoelder283S KWG1305S KWG2318 KWG2328 KWG2366

/-- The periodic lift of `wW` on the closed height window. -/
theorem lift_wW (k : ℕ) (mu : ℝ) {p : Point} (hp : p 3 ∈ Icc (0:ℝ) 4) :
    lift k (wW k mu) p = rS (p 3) ^ mu • (g k (p 0) • hy (p 3)) := by
  simp only [lift, dif_pos hp]
  rfl

/-- Seam clause for every `mu`: on the slab `rS > 0`, so `rS^mu` is differentiable. -/
theorem wW_seam (k : ℕ) (mu : ℝ) : DifferentiableOn ℝ (lift k (wW k mu)) Slab := by
  intro p hp
  have hrp : 0 < rS (p 3) := rS_pos hp.1 hp.2
  have ha : DifferentiableAt ℝ (fun q : Point => q 3) p := differentiableAt_apply 3 p
  have hb : DifferentiableAt ℝ rS (p 3) := (rS_contDiff (n := 1)).differentiable le_rfl (p 3)
  have hr1 : DifferentiableAt ℝ (fun q : Point => rS (q 3)) p :=
    DifferentiableAt.comp (g := rS) (f := fun q : Point => q 3) p hb ha
  have hr2 : DifferentiableAt ℝ (fun q : Point => rS (q 3) ^ mu) p := hr1.rpow_const (Or.inl hrp.ne')
  have hphi : DifferentiableAt ℝ (fun q : Point => g k (q 0) • hy (q 3)) p :=
    (Phi0_hasFDeriv k p).differentiableAt
  exact (hr2.smul hphi).differentiableWithinAt.congr (fun q hq => lift_wW k mu ⟨hq.1.le, hq.2.le⟩)
    (lift_wW k mu ⟨hp.1.le, hp.2.le⟩)

/-- Scaled partials of the weighted F-profile equal the accepted `Psi` profiles (every `mu`). -/
theorem deriv_valW (k : ℕ) (mu : ℝ) (i : Fin 4) {p : Point} (hp : p ∈ Q0box k) :
    rS (p 3) • fderiv ℝ (fun p : Point => (rS (p 3)) ^ (-mu) • T268 k (wW k mu) p) p (Pi.single i 1) =
      Psi k i p := by
  have hev : (fun p : Point => (rS (p 3)) ^ (-mu) • T268 k (wW k mu) p) =ᶠ[𝓝 p]
      (fun p : Point => (rS (p 3)) ^ (-(0:ℝ)) • T268 k (wT k) p) :=
    Filter.eventually_of_mem ((KWMW268Seam.Q0box_open k).mem_nhds hp) fun q hq =>
      (T_wW k mu hq).trans (T_wT k hq).symm
  rw [hev.fderiv_eq]
  exact deriv_val k i hp

/-- Card (a): `r^mu * wT k ∈ HmuS k mu` for every real `mu` and every `k`. -/
theorem wW_in_HmuS (k : ℕ) (mu : ℝ) : wW k mu ∈ HmuS k mu := by
  have hF : ∀ p ∈ Q0box k, (fun p : Point => (rS (p 3)) ^ (-mu) • T268 k (wW k mu) p) p = Phi k p :=
    fun p hp => (T_wW k mu hp).trans (by simp only [Phi, ← g_trig])
  refine ⟨wW_seam k mu, ?_⟩
  simp only [HmuG, Set.mem_setOf_eq]
  refine ⟨fun p hp => ?_, ?_⟩
  · exact (Phi0_hasFDeriv k p).differentiableAt.differentiableWithinAt.congr (fun q hq => T_wW k mu hq)
      (T_wW k mu hp)
  obtain ⟨C0, hC0, hC0b⟩ := c0_of_BL k (Phi_BL k)
  choose Ci hCi0 hCib using fun i : Fin 4 => c0_of_BL k (Psi_BL k i)
  have hsum : ∀ i, Ci i ≤ ∑ j, Ci j := fun i =>
    Finset.single_le_sum (fun j _ => hCi0 j) (Finset.mem_univ i)
  have hS : 0 ≤ ∑ j, Ci j := Finset.sum_nonneg fun j _ => hCi0 j
  refine ⟨C0 + ∑ j, Ci j, by linarith, hC0b _ (by linarith) _ hF,
    fun i => hCib i _ (by linarith [hsum i]) _ fun p hp => deriv_valW k mu i hp⟩

/-- Card (b): the literal accepted inclusion carries `wW k mu` into `HmuS2 k mu`. -/
theorem wW_in_HmuS2 (k : ℕ) (mu : ℝ) : wW k mu ∈ HmuS2 k mu := HmuS_sub_HmuS2 k mu (wW_in_HmuS k mu)

/-- The weighted lift still varies tangentially (both test points sit at height 1, where `rS = 1`). -/
theorem wW_varies (k : ℕ) (mu : ℝ) : lift k (wW k mu) (q1 k) ≠ lift k (wW k mu) q0 := by
  have y0 : q0 3 ∈ Icc (0:ℝ) 4 := by simp [q0]
  have y1 : q1 k 3 ∈ Icc (0:ℝ) 4 := by simp [q1]
  have h0 : q0 3 = 1 := by simp [q0]
  have h1 : q1 k 3 = 1 := by simp [q1]
  rw [lift_wW k mu y1, lift_wW k mu y0, ← lift_wT k y1, ← lift_wT k y0, h1, h0,
    rS_lo (by norm_num : (1:ℝ) ≤ 2), Real.one_rpow, one_smul, one_smul]
  exact wT_varies k

/-- Card (b) headline: for every `k` and every real `mu`, `HmuS2 k mu` contains a tangentially
NON-constant element, reached through the literal accepted consumer `KWG2328.HmuS_sub_HmuS2`. -/
theorem HmuS2_nonconst_all (k : ℕ) (mu : ℝ) : ∃ v ∈ HmuS2 k mu, lift k v (q1 k) ≠ lift k v q0 :=
  ⟨wW k mu, wW_in_HmuS2 k mu, wW_varies k mu⟩

end KWG2384
