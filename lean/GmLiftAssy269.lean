import MWLitLprimeCLM775
import Seam272
import Mathlib.Topology.Instances.Matrix
open scoped BigOperators
open KWTargetPerturbation
set_option autoImplicit false
namespace GmLiftAssy269
/-- The continuous-linear lift of a real `24 × 24` matrix to the fibre `KWFmu370.St`, exactly the
772/775 template `toCLM (flat.symm ∘ₗ Matrix.toLin' A ∘ₗ flat)`, bundled as a linear map in `A`. -/
noncomputable def liftL269 : Matrix (Fin 24) (Fin 24) ℝ →ₗ[ℝ] (KWFmu370.St →L[ℝ] KWFmu370.St) where
  toFun A := LinearMap.toContinuousLinearMap
    ((KWXprimeU0.flat.symm.toLinearMap ∘ₗ Matrix.toLin' A ∘ₗ
      KWXprimeU0.flat.toLinearMap : KWFmu370.St →ₗ[ℝ] KWFmu370.St))
  map_add' A B := by
    apply ContinuousLinearMap.ext
    intro x
    simp [map_add]
  map_smul' c A := by
    apply ContinuousLinearMap.ext
    intro x
    simp [map_smul]

theorem liftL269_apply (A : Matrix (Fin 24) (Fin 24) ℝ) :
    liftL269 A = LinearMap.toContinuousLinearMap
      ((KWXprimeU0.flat.symm.toLinearMap ∘ₗ Matrix.toLin' A ∘ₗ
        KWXprimeU0.flat.toLinearMap : KWFmu370.St →ₗ[ℝ] KWFmu370.St)) := rfl

/-- The lift is continuous (finite-dimensional domain). -/
theorem liftL269_continuous : Continuous liftL269 :=
  LinearMap.continuous_of_finiteDimensional liftL269

theorem assy_cont269 (rT : Point → Point → ℝ)
    (hne : ∀ p q : Point, rT p q ≠ 0 ↔
      (∃ j : Fin 3, ¬ ∃ k : ℤ, p j.castSucc - q j.castSucc = 6 * (k : ℝ)) ∨ p 3 ≠ q 3)
    (HR : (Fin 3 → ℝ) → ℝ → ℝ → Matrix (Fin 24) (Fin 24) ℝ)
    (hcont : ContinuousOn (fun x : (ℝ × ℝ) × (Fin 3 → ℝ) => HR x.2 x.1.1 x.1.2)
      {x : (ℝ × ℝ) × (Fin 3 → ℝ) | ((∃ j : Fin 3, ¬ ∃ k : ℤ, x.2 j = 6 * (k : ℝ)) ∨ x.1.1 ≠ x.1.2) ∧
        0 < x.1.1 ∧ x.1.1 < 4 ∧ 0 < x.1.2 ∧ x.1.2 < 4})
    (Hact : Point → Point → (KWFmu370.St →L[ℝ] KWFmu370.St))
    (hHact : ∀ p q : Point, p ∈ KWMW272.Slab → q ∈ KWMW272.Slab → rT p q ≠ 0 →
      Hact p q = LinearMap.toContinuousLinearMap
        ((KWXprimeU0.flat.symm.toLinearMap ∘ₗ
          Matrix.toLin' (HR (fun j : Fin 3 => p j.castSucc - q j.castSucc) (p 3) (q 3)) ∘ₗ
          KWXprimeU0.flat.toLinearMap : KWFmu370.St →ₗ[ℝ] KWFmu370.St))) :
    ContinuousOn (fun pq : Point × Point => Hact pq.1 pq.2)
      {pq : Point × Point | pq.1 ∈ KWMW272.Slab ∧ pq.2 ∈ KWMW272.Slab ∧ rT pq.1 pq.2 ≠ 0} := by
  have hι : Continuous (fun pq : Point × Point =>
      (((pq.1 3, pq.2 3) : ℝ × ℝ), (fun j : Fin 3 => pq.1 j.castSucc - pq.2 j.castSucc))) := by
    refine Continuous.prodMk (Continuous.prodMk ?_ ?_) (continuous_pi fun j => ?_)
    · exact (continuous_apply 3).comp continuous_fst
    · exact (continuous_apply 3).comp continuous_snd
    · exact ((continuous_apply _).comp continuous_fst).sub ((continuous_apply _).comp continuous_snd)
  have hmaps : Set.MapsTo (fun pq : Point × Point =>
      (((pq.1 3, pq.2 3) : ℝ × ℝ), (fun j : Fin 3 => pq.1 j.castSucc - pq.2 j.castSucc)))
      {pq : Point × Point | pq.1 ∈ KWMW272.Slab ∧ pq.2 ∈ KWMW272.Slab ∧ rT pq.1 pq.2 ≠ 0}
      {x : (ℝ × ℝ) × (Fin 3 → ℝ) | ((∃ j : Fin 3, ¬ ∃ k : ℤ, x.2 j = 6 * (k : ℝ)) ∨ x.1.1 ≠ x.1.2) ∧
        0 < x.1.1 ∧ x.1.1 < 4 ∧ 0 < x.1.2 ∧ x.1.2 < 4} := by
    intro pq h
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := h
    exact ⟨(hne pq.1 pq.2).mp h5, h1, h2, h3, h4⟩
  refine (liftL269_continuous.comp_continuousOn (hcont.comp hι.continuousOn hmaps)).congr ?_
  intro pq h
  exact hHact pq.1 pq.2 h.1 h.2.1 h.2.2
theorem assy_perG269 (rT : Point → Point → ℝ)
    (hguard : ∀ p q : Point, p ∈ KWMW272.Slab → q ∈ KWMW272.Slab → rT p q ≠ 0 → ∀ i : Fin 3,
      p + (Pi.single i.castSucc (6 : ℝ) : Point) ∈ KWMW272.Slab ∧
        q + (Pi.single i.castSucc (6 : ℝ) : Point) ∈ KWMW272.Slab ∧
        rT p (q + (Pi.single i.castSucc (6 : ℝ) : Point)) ≠ 0 ∧
        rT (p + (Pi.single i.castSucc (6 : ℝ) : Point)) q ≠ 0)
    (hheight : ∀ (p : Point) (i : Fin 3) (c : ℝ), (p + (Pi.single i.castSucc c : Point)) 3 = p 3)
    (hdisp : ∀ (p q : Point) (i : Fin 3),
      (fun j : Fin 3 => p j.castSucc - (q + (Pi.single i.castSucc (6 : ℝ) : Point)) j.castSucc) =
          (fun j : Fin 3 => p j.castSucc - q j.castSucc) - (Pi.single i (6 : ℝ) : Fin 3 → ℝ) ∧
        (fun j : Fin 3 => (p + (Pi.single i.castSucc (6 : ℝ) : Point)) j.castSucc - q j.castSucc) =
          (fun j : Fin 3 => p j.castSucc - q j.castSucc) + (Pi.single i (6 : ℝ) : Fin 3 → ℝ))
    (HR : (Fin 3 → ℝ) → ℝ → ℝ → Matrix (Fin 24) (Fin 24) ℝ)
    (hper : ∀ (r : Fin 3 → ℝ) (y s : ℝ) (k : Fin 3),
      HR (r + (Pi.single k (6 : ℝ) : Fin 3 → ℝ)) y s = HR r y s ∧
        HR (r - (Pi.single k (6 : ℝ) : Fin 3 → ℝ)) y s = HR r y s)
    (Hact : Point → Point → (KWFmu370.St →L[ℝ] KWFmu370.St))
    (hHact : ∀ p q : Point, p ∈ KWMW272.Slab → q ∈ KWMW272.Slab → rT p q ≠ 0 →
      Hact p q = LinearMap.toContinuousLinearMap
        ((KWXprimeU0.flat.symm.toLinearMap ∘ₗ
          Matrix.toLin' (HR (fun j : Fin 3 => p j.castSucc - q j.castSucc) (p 3) (q 3)) ∘ₗ
          KWXprimeU0.flat.toLinearMap : KWFmu370.St →ₗ[ℝ] KWFmu370.St))) :
    ∀ p q : Point, p ∈ KWMW272.Slab → q ∈ KWMW272.Slab → rT p q ≠ 0 → ∀ i : Fin 3,
      (p + (Pi.single i.castSucc (6 : ℝ) : Point) ∈ KWMW272.Slab ∧
        q + (Pi.single i.castSucc (6 : ℝ) : Point) ∈ KWMW272.Slab ∧
        rT p (q + (Pi.single i.castSucc (6 : ℝ) : Point)) ≠ 0 ∧
        rT (p + (Pi.single i.castSucc (6 : ℝ) : Point)) q ≠ 0) ∧
      Hact p (q + (Pi.single i.castSucc (6 : ℝ) : Point)) = Hact p q ∧
      Hact (p + (Pi.single i.castSucc (6 : ℝ) : Point)) q = Hact p q := by
  intro p q hp hq hpq i
  obtain ⟨hp', hq', hpq', hp'q⟩ := hguard p q hp hq hpq i
  refine ⟨⟨hp', hq', hpq', hp'q⟩, ?_, ?_⟩
  · rw [hHact p _ hp hq' hpq', hHact p q hp hq hpq, (hdisp p q i).1, hheight q i 6,
      (hper _ _ _ i).2]
  · rw [hHact _ q hp' hq hp'q, hHact p q hp hq hpq, (hdisp p q i).2, hheight p i 6,
      (hper _ _ _ i).1]
end GmLiftAssy269
