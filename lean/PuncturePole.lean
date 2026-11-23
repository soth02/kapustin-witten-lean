import QuadraticPerturbation
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv

noncomputable section
open scoped Topology
namespace KWPuncturePole
open KWCoordinateLaplacian KWQuadraticPerturbation

def pole (q p : Point) : ℝ := 1 / Real.sqrt (normSq (p-q))

theorem normSq_pos (q p : Point) (hp : p ≠ q) : 0 < normSq (p-q) := by
  have hn : 0 ≤ normSq (p-q) := by unfold normSq; positivity
  apply lt_of_le_of_ne hn
  intro he
  have hx : (p.1-q.1)^2 = 0 := by dsimp [normSq] at he; nlinarith [sq_nonneg (p.2.1-q.2.1),sq_nonneg (p.2.2-q.2.2)]
  have hw : (p.2.1-q.2.1)^2 = 0 := by dsimp [normSq] at he; nlinarith [sq_nonneg (p.1-q.1),sq_nonneg (p.2.2-q.2.2)]
  have hy : (p.2.2-q.2.2)^2 = 0 := by dsimp [normSq] at he; nlinarith [sq_nonneg (p.1-q.1),sq_nonneg (p.2.1-q.2.1)]
  apply hp
  apply Prod.ext
  · nlinarith
  · apply Prod.ext <;> nlinarith

theorem pole_pos (q p : Point) (hp : p ≠ q) : 0 < pole q p :=
  one_div_pos.mpr (Real.sqrt_pos.mpr (normSq_pos q p hp))

theorem pole_continuousAt (q p : Point) (hp : p ≠ q) : ContinuousAt (pole q) p := by
  exact continuousAt_const.div
    (Real.continuous_sqrt.continuousAt.comp (normSq_continuous.continuousAt.comp
      (continuousAt_id.sub continuousAt_const)))
    (ne_of_gt (Real.sqrt_pos.mpr (normSq_pos q p hp)))

private theorem first_radial (a b t : ℝ) (hp : 0 < (t-a)^2+b) :
    HasDerivAt (fun z => 1 / Real.sqrt ((z-a)^2+b))
      (-(t-a) / (Real.sqrt ((t-a)^2+b))^3) t := by
  have hs := (((hasDerivAt_id t).sub_const a).pow 2).add_const b
  have hd := (hs.sqrt (ne_of_gt hp)).inv (ne_of_gt (Real.sqrt_pos.mpr hp))
  convert hd using 1
  · simp
  · dsimp
    have hn := ne_of_gt (Real.sqrt_pos.mpr hp)
    generalize Real.sqrt ((t-a)^2+b) = r at *
    field_simp
    ring

private theorem second_radial_formula (a b t : ℝ) (hp : 0 < (t-a)^2+b) :
    HasDerivAt (fun z => -(z-a) / (Real.sqrt ((z-a)^2+b))^3)
      ((3*(t-a)^2-((t-a)^2+b)) / (Real.sqrt ((t-a)^2+b))^5) t := by
  have hs := (((hasDerivAt_id t).sub_const a).pow 2).add_const b
  have hd := (((hasDerivAt_id t).sub_const a).neg).div
    ((hs.sqrt (ne_of_gt hp)).pow 3) (pow_ne_zero 3 (ne_of_gt (Real.sqrt_pos.mpr hp)))
  convert hd using 1
  dsimp
  have hsqr := Real.sq_sqrt hp.le
  have hn := ne_of_gt (Real.sqrt_pos.mpr hp)
  generalize Real.sqrt ((t-a)^2+b) = r at *
  rw [← hsqr]
  field_simp
  ring

private theorem radial_jets (a b t : ℝ) (hp : 0 < (t-a)^2+b) :
    SliceRegular1 (fun z => 1 / Real.sqrt ((z-a)^2+b)) t ∧
    deriv (deriv (fun z => 1 / Real.sqrt ((z-a)^2+b))) t =
      (3*(t-a)^2-((t-a)^2+b)) / (Real.sqrt ((t-a)^2+b))^5 := by
  have hc : Continuous (fun z : ℝ => (z-a)^2+b) := by fun_prop
  have he : ∀ᶠ z in 𝓝 t, 0 < (z-a)^2+b := hc.continuousAt.eventually (lt_mem_nhds hp)
  have hj : ∀ᶠ z in 𝓝 t, HasDerivAt (fun z => 1 / Real.sqrt ((z-a)^2+b))
      (-(z-a) / (Real.sqrt ((z-a)^2+b))^3) z := he.mono (fun z hz => first_radial a b z hz)
  have hsecond := (second_radial_formula a b t hp).congr_of_eventuallyEq
    (hj.mono (fun z hz => hz.deriv))
  exact ⟨⟨hj.mono (fun z hz => hz.differentiableAt), hsecond.differentiableAt⟩,hsecond.deriv⟩

theorem pole_regular_harmonic (q p : Point) (hp : p ≠ q) :
    SliceRegular (pole q) p ∧ laplacian (pole q) p = 0 := by
  have hs := normSq_pos q p hp
  have hx : xSlice (pole q) p =
      (fun t => 1 / Real.sqrt ((t-q.1)^2+((p.2.1-q.2.1)^2+(p.2.2-q.2.2)^2))) := by
    funext t
    dsimp [xSlice, pole, normSq]
    ring_nf
  have hw : wSlice (pole q) p =
      (fun t => 1 / Real.sqrt ((t-q.2.1)^2+((p.1-q.1)^2+(p.2.2-q.2.2)^2))) := by
    funext t
    dsimp [wSlice, pole, normSq]
    ring_nf
  have hy : ySlice (pole q) p =
      (fun t => 1 / Real.sqrt ((t-q.2.2)^2+((p.1-q.1)^2+(p.2.1-q.2.1)^2))) := by
    funext t
    dsimp [ySlice, pole, normSq]
    ring_nf
  have ex : (p.1-q.1)^2+((p.2.1-q.2.1)^2+(p.2.2-q.2.2)^2) = normSq (p-q) := by
    dsimp [normSq]; ring
  have ew : (p.2.1-q.2.1)^2+((p.1-q.1)^2+(p.2.2-q.2.2)^2) = normSq (p-q) := by
    dsimp [normSq]; ring
  have ey : (p.2.2-q.2.2)^2+((p.1-q.1)^2+(p.2.1-q.2.1)^2) = normSq (p-q) := by
    dsimp [normSq]; ring
  have jx := radial_jets q.1 ((p.2.1-q.2.1)^2+(p.2.2-q.2.2)^2) p.1 (ex.symm ▸ hs)
  have jw := radial_jets q.2.1 ((p.1-q.1)^2+(p.2.2-q.2.2)^2) p.2.1 (ew.symm ▸ hs)
  have jy := radial_jets q.2.2 ((p.1-q.1)^2+(p.2.1-q.2.1)^2) p.2.2 (ey.symm ▸ hs)
  constructor
  · unfold SliceRegular
    rw [hx,hw,hy]
    exact ⟨jx.1,jw.1,jy.1⟩
  · unfold laplacian
    rw [hx,hw,hy,jx.2,jw.2,jy.2,ex,ew,ey]
    rw [← add_div, ← add_div]
    have hnum : (3*(p.1-q.1)^2-normSq (p-q)) +
        (3*(p.2.1-q.2.1)^2-normSq (p-q)) +
        (3*(p.2.2-q.2.2)^2-normSq (p-q)) = 0 := by dsimp [normSq]; ring
    rw [hnum,zero_div]

end KWPuncturePole
