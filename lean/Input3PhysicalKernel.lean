import GmLiteralCont275
import GmLiteralPer275
import GmLiftAssy269
import GmLiftGeom268
import GmLiftRTZero271

open scoped BigOperators
open KWTargetPerturbation GmOffDiagSym159 GmOffDiagOverlap159
set_option autoImplicit false
noncomputable section
namespace Input3PhysicalKernel

/-- The distance on the tangential torus of period six, with ordinary vertical distance. -/
def rT (p q : Point) : ℝ :=
  Real.sqrt ((∑ j : Fin 3, |toIocMod (by norm_num : (0 : ℝ) < 6) (-3)
    (p j.castSucc - q j.castSucc)| ^ 2) + (p 3 - q 3) ^ 2)

noncomputable def disp (p q : Point) : Fin 3 → ℝ := fun j => p j.castSucc - q j.castSucc

def coeff (i : Fin 5) (p : ℝ × ℝ) (m : Fin 3 → ℤ) : M24 :=
  mult i (if p.2 ≤ p.1 then kPlus m p.1 p.2 else kMinus m p.1 p.2) m p.1

def quotient (i : Fin 5) (k : Fin 3) (p : ℝ × ℝ) (r : Fin 3 → ℝ) : M24 :=
  (dj k r ^ 6)⁻¹ • F216 (Nat.iterate (diff k) 6 (coeff i p)) r

def complexRow (i : Fin 5) (p : ℝ × ℝ) (r : Fin 3 → ℝ) : M24 :=
  if dj 0 r ≠ 0 then quotient i 0 p r
  else if dj 1 r ≠ 0 then quotient i 1 p r
  else if dj 2 r ≠ 0 then quotient i 2 p r
  else F216 (coeff i p) r

def realRow (i : Fin 5) (r : Fin 3 → ℝ) (y s : ℝ) : Matrix (Fin 24) (Fin 24) ℝ :=
  (complexRow i (y,s) r).map Complex.re

def Guard (p q : Point) : Prop := p ∈ KWMW272.Slab ∧ q ∈ KWMW272.Slab ∧ rT p q ≠ 0

/-- Values off the guarded slab are set to zero. The definition on the guard is the real
operator in the fixed fibre coordinates of the ordinary calculus. -/
def physical (i : Fin 5) (p q : Point) : KWFmu370.St →L[ℝ] KWFmu370.St := by
  classical
  exact if Guard p q then GmLiftAssy269.liftL269 (realRow i (disp p q) (p 3) (q 3)) else 0

theorem onGuard (i : Fin 5) (p q : Point)
    (hp : p ∈ KWMW272.Slab) (hq : q ∈ KWMW272.Slab) (hne : rT p q ≠ 0) :
    physical i p q = GmLiftAssy269.liftL269 (realRow i (disp p q) (p 3) (q 3)) := by
  classical
  simp [physical, Guard, hp, hq, hne]

theorem offGuard (i : Fin 5) (p q : Point) (h : ¬Guard p q) : physical i p q = 0 := by
  classical
  simp [physical, h]

theorem guard_iff (p q : Point) : rT p q ≠ 0 ↔
    (∃ j : Fin 3, ¬ ∃ k : ℤ, p j.castSucc - q j.castSucc = 6 * (k : ℝ)) ∨ p 3 ≠ q 3 :=
  GmLiftRTZero271.rT_ne_zero_iff271 (by norm_num) rT (fun _ _ => rfl) p q

theorem perGuard (i : Fin 5) (p q : Point) (h : Guard p q) (k : Fin 3) :
    (p + Pi.single k.castSucc (6 : ℝ) ∈ KWMW272.Slab ∧
     q + Pi.single k.castSucc (6 : ℝ) ∈ KWMW272.Slab ∧
     rT p (q + Pi.single k.castSucc 6) ≠ 0 ∧ rT (p + Pi.single k.castSucc 6) q ≠ 0) ∧
    physical i p (q + Pi.single k.castSucc 6) = physical i p q ∧
    physical i (p + Pi.single k.castSucc 6) q = physical i p q :=
  GmLiftAssy269.assy_perG269 rT
    (GmLiftGeom268.guards268 (by norm_num) rT (fun _ _ => rfl))
    GmLiftGeom268.height_shift268 GmLiftGeom268.disp_shift268
    (realRow i) (GmLiteralPer275.literal_hr_per272 i) (physical i)
    (onGuard i) p q h.1 h.2.1 h.2.2 k

/-- The zero extension is separately periodic even for representatives outside the guard. -/
theorem periodic (i : Fin 5) (p q : Point) (k : Fin 3) :
    physical i p (q + Pi.single k.castSucc 6) = physical i p q ∧
    physical i (p + Pi.single k.castSucc 6) q = physical i p q := by
  by_cases h : Guard p q
  · exact (perGuard i p q h k).2
  · obtain ⟨hq, hp⟩ := GmLiftGeom268.rT_shift268 (by norm_num) rT (fun _ _ => rfl) p q k
    have hnq : ¬Guard p (q + Pi.single k.castSucc 6) := by
      simpa only [Guard, GmLiftGeom268.slab_shift268 q k 6, hq] using h
    have hnp : ¬Guard (p + Pi.single k.castSucc 6) q := by
      simpa only [Guard, GmLiftGeom268.slab_shift268 p k 6, hp] using h
    rw [offGuard i _ _ hnq, offGuard i _ _ hnp, offGuard i _ _ h]
    exact ⟨rfl, rfl⟩

def Jump : Prop := ∀ (i : Fin 5) (n : Fin 3 → ℤ) (y : ℝ), 0 < y →
      mult i (kPlus n y y) n y - mult i (kMinus n y y) n y = mult i 1 n y

def Sixth : Prop := ∀ c : ℝ, 0 < c → c < 2 →
      ∃ C : ℝ, 0 < C ∧
        ∀ (i : Fin 5) (j : Fin 3) (y s : ℝ),
          c ≤ y → y ≤ 4 - c → c ≤ s → s ≤ 4 - c →
          ∀ n : Fin 3 → ℤ,
            letI : NormedAddCommGroup (Matrix (Fin 24) (Fin 24) ℂ) :=
              Matrix.linftyOpNormedAddCommGroup;
            ‖Nat.iterate (diff j) 6
                (fun m : Fin 3 → ℤ =>
                  mult i (if s ≤ y then kPlus m y s else kMinus m y s) m y) n‖ ≤
              C * (1 + ∑ l : Fin 3, |(n l : ℝ)|) ^ (-5 : ℤ)

def WeightSummable : Prop := Summable (fun n : Fin 3 → ℤ => (1 + ∑ l : Fin 3, |(n l : ℝ)|) ^ (-5 : ℤ))

theorem continuousOn_of_estimates (hjump : Jump) (hJ : Sixth) (hW : WeightSummable) (i : Fin 5) :
    ContinuousOn (fun pq : Point × Point => physical i pq.1 pq.2) {pq | Guard pq.1 pq.2} :=
  GmLiftAssy269.assy_cont269 rT guard_iff (realRow i)
    (GmLiteralCont275.literal_hr_cont272 hjump hJ hW i) (physical i) (onGuard i)

end Input3PhysicalKernel
