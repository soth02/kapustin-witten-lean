import GeometryBounds
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
import Mathlib.Topology.Algebra.Ring.Real

noncomputable section
namespace KWPolarizedWeight

def productWeight (radii : List ℝ) (y t : ℝ) : ℝ :=
  (radii.map (fun r => r+t*y)).prod

theorem productWeight_continuous (radii : List ℝ) (y : ℝ) :
    Continuous (productWeight radii y) := by
  induction radii with
  | nil => simpa [productWeight] using (continuous_const : Continuous (fun _ : ℝ => (1:ℝ)))
  | cons r rs ih =>
    simpa only [productWeight, List.map_cons, List.prod_cons] using
      (continuous_const.add (continuous_id.mul continuous_const)).mul ih

theorem productWeight_nonnegative (radii : List ℝ) (y t : ℝ)
    (hy : 0 ≤ y) (ht : -1 ≤ t) (hr : ∀ r ∈ radii, y ≤ r) :
    0 ≤ productWeight radii y t := by
  unfold productWeight
  apply List.prod_nonneg
  intro a ha
  obtain ⟨r,hrmem,rfl⟩ := List.mem_map.mp ha
  have h := hr r hrmem
  nlinarith

theorem productWeight_positive (radii : List ℝ) (y t : ℝ)
    (hy : 0 < y) (ht : -1 < t) (hr : ∀ r ∈ radii, y ≤ r) :
    0 < productWeight radii y t := by
  unfold productWeight
  apply List.prod_pos
  intro a ha
  obtain ⟨r,hrmem,rfl⟩ := List.mem_map.mp ha
  have h := hr r hrmem
  nlinarith

def physicalWeight (centers : List (ℝ × ℝ)) (x w y t : ℝ) : ℝ :=
  productWeight (centers.map (fun p => KWGeometryBounds.radius x w y p.1 p.2)) y t

theorem physicalWeight_continuous (centers : List (ℝ × ℝ)) (x w y : ℝ) :
    Continuous (physicalWeight centers x w y) := productWeight_continuous _ _

theorem physicalWeight_nonnegative (centers : List (ℝ × ℝ)) (x w y t : ℝ)
    (hy : 0 < y) (ht : -1 ≤ t) : 0 ≤ physicalWeight centers x w y t := by
  apply productWeight_nonnegative _ _ _ (le_of_lt hy) ht
  intro r hr
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hr
  exact KWGeometryBounds.height_le_radius _ _ _ _ _

theorem physicalWeight_positive (centers : List (ℝ × ℝ)) (x w y t : ℝ)
    (hy : 0 < y) (ht : -1 < t) : 0 < physicalWeight centers x w y t := by
  apply productWeight_positive _ _ _ hy ht
  intro r hr
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hr
  exact KWGeometryBounds.height_le_radius _ _ _ _ _

end KWPolarizedWeight
