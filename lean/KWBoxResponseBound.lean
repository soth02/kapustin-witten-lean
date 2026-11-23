import KWBoxSmoothDensity

noncomputable section
open Set KWCoordinateLaplacian KWDataExist212 KWQuadraticPerturbation KWRLap453
open scoped ContDiff
namespace KWBoxLinear

/-- Solution operator for the family -Δ + tV with the fixed smooth floor on the boundary. -/
structure Response (n : ℕ) (t : ℝ) where
  solve : Field n → Field n
  stable : Continuous solve
  gain : ∀ f, Reg 1 (solve f)
  classical : ∀ f, Reg 1 f → Reg 2 (solve f) ∧
    ∀ p ∈ interior (domain n), (t*V p)*lift (solve f) p-classicalLap (lift (solve f)) p = lift f p
  boundary : ∀ f p, p ∈ domain n \ interior (domain n) → lift (solve f) p = scal p

private theorem smooth_psi (C d : ℝ) : ContDiff ℝ 2 (fun p : Point => d * psi C p) :=
  contDiff_const.mul (contDiff_const.sub (((contDiff_fst.pow 2).add
    ((contDiff_fst.comp contDiff_snd).pow 2)).add ((contDiff_snd.comp contDiff_snd).pow 2)))

private theorem side {n : ℕ} {t C : ℝ} (ht : 0 ≤ t) (R : Response n t)
    (hC : ∀ p ∈ domain n, normSq p ≤ C) (f g : Field n) (hf : Reg 1 f) (hg : Reg 1 g) (x : domain n) :
    R.solve f x ≤ R.solve g x + dist f g * psi C x := by
  let d := dist f g
  let W := lift (R.solve g)
  let b := fun p : Point => d*psi C p
  have hW := (R.classical g hg).1
  have hb := smooth_psi C d
  have h := maximum (KWScalarBox.compact_box _) (fun p => t*V p) (lift (R.solve f)) (fun p => W p+b p)
    (lift_cont _) ((lift_cont _).add hb.continuous.continuousOn) (R.classical f hf).1 (hW.add hb.contDiffOn)
    (fun p hp => by
      dsimp only [W]
      rw [R.boundary _ p hp, R.boundary _ p hp]
      exact le_add_of_nonneg_right (mul_nonneg dist_nonneg (sub_nonneg.mpr (hC p hp.1))))
    (fun p _ => mul_nonneg ht (potential_nonneg p)) (by
      intro p hp
      have hpK := interior_subset hp
      let z : domain n := ⟨p,hpK⟩
      have ed := ContinuousMap.dist_apply_le_dist (f := f) (g := g) z
      rw [Real.dist_eq] at ed
      have eval := (le_abs_self _).trans ed
      have e1 := (R.classical f hf).2 p hp
      have e2 := (R.classical g hg).2 p hp
      rw [lift_mem f hpK] at e1
      rw [lift_mem g hpK] at e2
      have hsum := rlap isOpen_interior (hW.add hb.contDiffOn) hp
      have hw := rlap isOpen_interior hW hp
      have eq : classicalLap (fun p => W p+b p) p = classicalLap W p - 6*d := by
        rw [← hsum.1,laplacian_add hw.2 (scaled_regular C d p),hw.1,scaled_laplacian]
        ring
      have hbpos : 0 ≤ (t*V p)*b p := mul_nonneg (mul_nonneg ht (potential_nonneg p))
        (mul_nonneg dist_nonneg (sub_nonneg.mpr (hC p hpK)))
      change t*V p*W p-classicalLap W p = g z at e2
      change t*V p*lift (R.solve f) p-classicalLap _ p = f z at e1
      rw [eq,mul_add,e1]
      change f z-g z ≤ d at eval
      change f z ≤ t*V p*W p+t*V p*b p-(classicalLap W p-6*d)
      linarith only [eval,e2,hbpos,show 0 ≤ d from dist_nonneg])
  simpa only [W,b,d,lift_mem _ x.property] using h x x.property

set_option maxHeartbeats 1200000 in
/-- The box constant controls the sup norm uniformly in the nonnegative potential multiplier.
The extension to all continuous sources uses smooth density and continuity of the response. -/
theorem uniform_bound (n : ℕ) : ∃ B : ℝ, 0 < B ∧ ∀ t : ℝ, 0 ≤ t → ∀ R : Response n t,
    ∀ f g : Field n, dist (R.solve f) (R.solve g) ≤ B * dist f g := by
  obtain ⟨c,hc⟩ := compact_normSq_bound (domain n) (KWScalarBox.compact_box _)
  let B := |c|+1
  have hb : 0 < B := by dsimp [B]; positivity
  have hB : ∀ p ∈ domain n, normSq p ≤ B := fun p hp => by dsimp [B]; linarith [hc p hp,le_abs_self c]
  refine ⟨B,hb,?_⟩
  intro t ht R f g
  let S : Set (Field n × Field n) := {z | dist (R.solve z.1) (R.solve z.2) ≤ B*dist z.1 z.2}
  have closed : IsClosed S := isClosed_le ((R.stable.comp continuous_fst).dist (R.stable.comp continuous_snd))
    (continuous_const.mul (continuous_fst.dist continuous_snd))
  have incl : ({u : Field n | Reg 1 u} ×ˢ {u : Field n | Reg 1 u}) ⊆ S := by
    rintro ⟨a,b⟩ ⟨ha,hb'⟩
    change dist (R.solve a) (R.solve b) ≤ B * dist a b
    apply (ContinuousMap.dist_le (f := R.solve a) (g := R.solve b) (mul_nonneg hb.le dist_nonneg)).mpr
    intro x
    have a1 := side ht R hB a b ha hb' x
    have b1 := side ht R hB b a hb' ha x
    rw [dist_comm b a] at b1
    have hpsi : psi B x ≤ B := by
      unfold psi normSq
      nlinarith [sq_nonneg x.val.1,sq_nonneg x.val.2.1,sq_nonneg x.val.2.2]
    have hmul := mul_le_mul_of_nonneg_left hpsi (dist_nonneg (x := a) (y := b))
    rw [Real.dist_eq,abs_le]
    rw [mul_comm (dist a b) B] at hmul
    constructor <;> linarith only [a1,b1,hmul]
  have H : (f,g) ∈ closure ({u : Field n | Reg 1 u} ×ˢ {u : Field n | Reg 1 u}) := ((dense_reg n).prod (dense_reg n)) (f,g)
  exact (closure_minimal incl closed) H

end KWBoxLinear
