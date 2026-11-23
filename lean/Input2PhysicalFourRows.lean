import Input2MeridianRowAction
set_option autoImplicit false
noncomputable section
open KWSzaHtail258 KWPairPrincipal314
namespace Input2ConeComparison

private theorem fourth {r b : ℂ} (h : r^2=1-b^2) : r^4=(1-b^2)^2 := by
  rw [show r^4=(r^2)^2 by ring,h]
private theorem third {r b : ℂ} (h : r^2=1-b^2) : r^3=(1-b^2)*r := by rw [pow_succ,h]
private theorem fifth {r b : ℂ} (h : r^2=1-b^2) : r^5=(1-b^2)^2*r := by rw [pow_succ,fourth h]

private theorem four_entry00 (b r : ℝ) (k t : ℂ) (x : Four)
    (_hb : (b:ℂ) ≠ 0) (_hr : (r:ℂ) ≠ 0) (_hr₂ : (r:ℂ)^2 = 1-(b:ℂ)^2)
    (_ht : t^2 = 2) :
    rowCoefficient r b k (fourRows t (x 0) (x 1) (x 2) (x 3)) 0 0 =
      let v := fourPotential k b r t x
      fourRows t (v 0) (v 1) (v 2) (v 3) 0 0 := by
  simp [fourRows,fourPotential,rowCoefficient,gammaRows,potentialRows,potentialRow0,potentialRow1,potentialRow2,potentialRow3,potentialRow4,potentialRow5,potentialRow6,potentialRow7,genRows,spin,dir0,dir1,dir2,Complex.real_smul,Complex.ofReal_add,Complex.ofReal_inv]

private theorem four_entry01 (b r : ℝ) (k t : ℂ) (x : Four)
    (hb : (b:ℂ) ≠ 0) (hr : (r:ℂ) ≠ 0) (hr₂ : (r:ℂ)^2 = 1-(b:ℂ)^2)
    (_ht : t^2 = 2) :
    rowCoefficient r b k (fourRows t (x 0) (x 1) (x 2) (x 3)) 0 1 =
      let v := fourPotential k b r t x
      fourRows t (v 0) (v 1) (v 2) (v 3) 0 1 := by
  simp [fourRows,fourPotential,rowCoefficient,gammaRows,potentialRows,potentialRow0,potentialRow1,potentialRow2,potentialRow3,potentialRow4,potentialRow5,potentialRow6,potentialRow7,genRows,spin,dir0,dir1,dir2,Complex.real_smul,Complex.ofReal_add,Complex.ofReal_inv]
  field_simp [hb,hr]
  ring_nf
  simp only [Complex.I_sq,fifth hr₂,fourth hr₂,third hr₂,hr₂]
  ring

private theorem four_entry02 (b r : ℝ) (k t : ℂ) (x : Four)
    (hb : (b:ℂ) ≠ 0) (hr : (r:ℂ) ≠ 0) (hr₂ : (r:ℂ)^2 = 1-(b:ℂ)^2)
    (_ht : t^2 = 2) :
    rowCoefficient r b k (fourRows t (x 0) (x 1) (x 2) (x 3)) 0 2 =
      let v := fourPotential k b r t x
      fourRows t (v 0) (v 1) (v 2) (v 3) 0 2 := by
  simp [fourRows,fourPotential,rowCoefficient,gammaRows,potentialRows,potentialRow0,potentialRow1,potentialRow2,potentialRow3,potentialRow4,potentialRow5,potentialRow6,potentialRow7,genRows,spin,dir0,dir1,dir2,Complex.real_smul,Complex.ofReal_add,Complex.ofReal_inv]
  field_simp [hb,hr]
  ring_nf
  simp only [Complex.I_sq,fifth hr₂,fourth hr₂,third hr₂,hr₂]
  ring

private theorem four_entry10 (b r : ℝ) (k t : ℂ) (x : Four)
    (hb : (b:ℂ) ≠ 0) (hr : (r:ℂ) ≠ 0) (hr₂ : (r:ℂ)^2 = 1-(b:ℂ)^2)
    (ht : t^2 = 2) :
    rowCoefficient r b k (fourRows t (x 0) (x 1) (x 2) (x 3)) 1 0 =
      let v := fourPotential k b r t x
      fourRows t (v 0) (v 1) (v 2) (v 3) 1 0 := by
  simp [fourRows,fourPotential,rowCoefficient,gammaRows,potentialRows,potentialRow0,potentialRow1,potentialRow2,potentialRow3,potentialRow4,potentialRow5,potentialRow6,potentialRow7,genRows,spin,dir0,dir1,dir2,Complex.real_smul,Complex.ofReal_add,Complex.ofReal_inv]
  field_simp [hb,hr]
  ring_nf
  simp only [Complex.I_sq,ht,fifth hr₂,fourth hr₂,third hr₂,hr₂]
  ring

private theorem four_entry11 (b r : ℝ) (k t : ℂ) (x : Four)
    (_hb : (b:ℂ) ≠ 0) (_hr : (r:ℂ) ≠ 0) (_hr₂ : (r:ℂ)^2 = 1-(b:ℂ)^2)
    (_ht : t^2 = 2) :
    rowCoefficient r b k (fourRows t (x 0) (x 1) (x 2) (x 3)) 1 1 =
      let v := fourPotential k b r t x
      fourRows t (v 0) (v 1) (v 2) (v 3) 1 1 := by
  simp [fourRows,fourPotential,rowCoefficient,gammaRows,potentialRows,potentialRow0,potentialRow1,potentialRow2,potentialRow3,potentialRow4,potentialRow5,potentialRow6,potentialRow7,genRows,spin,dir0,dir1,dir2,Complex.real_smul,Complex.ofReal_add,Complex.ofReal_inv]

private theorem four_entry12 (b r : ℝ) (k t : ℂ) (x : Four)
    (_hb : (b:ℂ) ≠ 0) (_hr : (r:ℂ) ≠ 0) (_hr₂ : (r:ℂ)^2 = 1-(b:ℂ)^2)
    (_ht : t^2 = 2) :
    rowCoefficient r b k (fourRows t (x 0) (x 1) (x 2) (x 3)) 1 2 =
      let v := fourPotential k b r t x
      fourRows t (v 0) (v 1) (v 2) (v 3) 1 2 := by
  simp [fourRows,fourPotential,rowCoefficient,gammaRows,potentialRows,potentialRow0,potentialRow1,potentialRow2,potentialRow3,potentialRow4,potentialRow5,potentialRow6,potentialRow7,genRows,spin,dir0,dir1,dir2,Complex.real_smul,Complex.ofReal_add,Complex.ofReal_inv]

private theorem four_entry20 (b r : ℝ) (k t : ℂ) (x : Four)
    (hb : (b:ℂ) ≠ 0) (hr : (r:ℂ) ≠ 0) (hr₂ : (r:ℂ)^2 = 1-(b:ℂ)^2)
    (ht : t^2 = 2) :
    rowCoefficient r b k (fourRows t (x 0) (x 1) (x 2) (x 3)) 2 0 =
      let v := fourPotential k b r t x
      fourRows t (v 0) (v 1) (v 2) (v 3) 2 0 := by
  simp [fourRows,fourPotential,rowCoefficient,gammaRows,potentialRows,potentialRow0,potentialRow1,potentialRow2,potentialRow3,potentialRow4,potentialRow5,potentialRow6,potentialRow7,genRows,spin,dir0,dir1,dir2,Complex.real_smul,Complex.ofReal_add,Complex.ofReal_inv]
  field_simp [hb,hr]
  ring_nf
  simp only [Complex.I_sq,ht,fifth hr₂,fourth hr₂,third hr₂,hr₂]
  ring

private theorem four_entry21 (b r : ℝ) (k t : ℂ) (x : Four)
    (_hb : (b:ℂ) ≠ 0) (_hr : (r:ℂ) ≠ 0) (_hr₂ : (r:ℂ)^2 = 1-(b:ℂ)^2)
    (_ht : t^2 = 2) :
    rowCoefficient r b k (fourRows t (x 0) (x 1) (x 2) (x 3)) 2 1 =
      let v := fourPotential k b r t x
      fourRows t (v 0) (v 1) (v 2) (v 3) 2 1 := by
  simp [fourRows,fourPotential,rowCoefficient,gammaRows,potentialRows,potentialRow0,potentialRow1,potentialRow2,potentialRow3,potentialRow4,potentialRow5,potentialRow6,potentialRow7,genRows,spin,dir0,dir1,dir2,Complex.real_smul,Complex.ofReal_add,Complex.ofReal_inv]

private theorem four_entry22 (b r : ℝ) (k t : ℂ) (x : Four)
    (_hb : (b:ℂ) ≠ 0) (_hr : (r:ℂ) ≠ 0) (_hr₂ : (r:ℂ)^2 = 1-(b:ℂ)^2)
    (_ht : t^2 = 2) :
    rowCoefficient r b k (fourRows t (x 0) (x 1) (x 2) (x 3)) 2 2 =
      let v := fourPotential k b r t x
      fourRows t (v 0) (v 1) (v 2) (v 3) 2 2 := by
  simp [fourRows,fourPotential,rowCoefficient,gammaRows,potentialRows,potentialRow0,potentialRow1,potentialRow2,potentialRow3,potentialRow4,potentialRow5,potentialRow6,potentialRow7,genRows,spin,dir0,dir1,dir2,Complex.real_smul,Complex.ofReal_add,Complex.ofReal_inv]

private theorem four_entry30 (b r : ℝ) (k t : ℂ) (x : Four)
    (hb : (b:ℂ) ≠ 0) (hr : (r:ℂ) ≠ 0) (hr₂ : (r:ℂ)^2 = 1-(b:ℂ)^2)
    (ht : t^2 = 2) :
    rowCoefficient r b k (fourRows t (x 0) (x 1) (x 2) (x 3)) 3 0 =
      let v := fourPotential k b r t x
      fourRows t (v 0) (v 1) (v 2) (v 3) 3 0 := by
  simp [fourRows,fourPotential,rowCoefficient,gammaRows,potentialRows,potentialRow0,potentialRow1,potentialRow2,potentialRow3,potentialRow4,potentialRow5,potentialRow6,potentialRow7,genRows,spin,dir0,dir1,dir2,Complex.real_smul,Complex.ofReal_add,Complex.ofReal_inv]
  field_simp [hb,hr]
  ring_nf
  simp only [Complex.I_sq,ht,fifth hr₂,fourth hr₂,third hr₂,hr₂]
  ring

private theorem four_entry31 (b r : ℝ) (k t : ℂ) (x : Four)
    (_hb : (b:ℂ) ≠ 0) (_hr : (r:ℂ) ≠ 0) (_hr₂ : (r:ℂ)^2 = 1-(b:ℂ)^2)
    (_ht : t^2 = 2) :
    rowCoefficient r b k (fourRows t (x 0) (x 1) (x 2) (x 3)) 3 1 =
      let v := fourPotential k b r t x
      fourRows t (v 0) (v 1) (v 2) (v 3) 3 1 := by
  simp [fourRows,fourPotential,rowCoefficient,gammaRows,potentialRows,potentialRow0,potentialRow1,potentialRow2,potentialRow3,potentialRow4,potentialRow5,potentialRow6,potentialRow7,genRows,spin,dir0,dir1,dir2,Complex.real_smul,Complex.ofReal_add,Complex.ofReal_inv]

private theorem four_entry32 (b r : ℝ) (k t : ℂ) (x : Four)
    (_hb : (b:ℂ) ≠ 0) (_hr : (r:ℂ) ≠ 0) (_hr₂ : (r:ℂ)^2 = 1-(b:ℂ)^2)
    (_ht : t^2 = 2) :
    rowCoefficient r b k (fourRows t (x 0) (x 1) (x 2) (x 3)) 3 2 =
      let v := fourPotential k b r t x
      fourRows t (v 0) (v 1) (v 2) (v 3) 3 2 := by
  simp [fourRows,fourPotential,rowCoefficient,gammaRows,potentialRows,potentialRow0,potentialRow1,potentialRow2,potentialRow3,potentialRow4,potentialRow5,potentialRow6,potentialRow7,genRows,spin,dir0,dir1,dir2,Complex.real_smul,Complex.ofReal_add,Complex.ofReal_inv]

private theorem four_entry40 (b r : ℝ) (k t : ℂ) (x : Four)
    (hb : (b:ℂ) ≠ 0) (hr : (r:ℂ) ≠ 0) (hr₂ : (r:ℂ)^2 = 1-(b:ℂ)^2)
    (ht : t^2 = 2) :
    rowCoefficient r b k (fourRows t (x 0) (x 1) (x 2) (x 3)) 4 0 =
      let v := fourPotential k b r t x
      fourRows t (v 0) (v 1) (v 2) (v 3) 4 0 := by
  simp [fourRows,fourPotential,rowCoefficient,gammaRows,potentialRows,potentialRow0,potentialRow1,potentialRow2,potentialRow3,potentialRow4,potentialRow5,potentialRow6,potentialRow7,genRows,spin,dir0,dir1,dir2,Complex.real_smul,Complex.ofReal_add,Complex.ofReal_inv]
  field_simp [hb,hr]
  ring_nf
  simp only [Complex.I_sq,ht,fifth hr₂,fourth hr₂,third hr₂,hr₂]
  ring

private theorem four_entry41 (b r : ℝ) (k t : ℂ) (x : Four)
    (_hb : (b:ℂ) ≠ 0) (_hr : (r:ℂ) ≠ 0) (_hr₂ : (r:ℂ)^2 = 1-(b:ℂ)^2)
    (_ht : t^2 = 2) :
    rowCoefficient r b k (fourRows t (x 0) (x 1) (x 2) (x 3)) 4 1 =
      let v := fourPotential k b r t x
      fourRows t (v 0) (v 1) (v 2) (v 3) 4 1 := by
  simp [fourRows,fourPotential,rowCoefficient,gammaRows,potentialRows,potentialRow0,potentialRow1,potentialRow2,potentialRow3,potentialRow4,potentialRow5,potentialRow6,potentialRow7,genRows,spin,dir0,dir1,dir2,Complex.real_smul,Complex.ofReal_add,Complex.ofReal_inv]

private theorem four_entry42 (b r : ℝ) (k t : ℂ) (x : Four)
    (_hb : (b:ℂ) ≠ 0) (_hr : (r:ℂ) ≠ 0) (_hr₂ : (r:ℂ)^2 = 1-(b:ℂ)^2)
    (_ht : t^2 = 2) :
    rowCoefficient r b k (fourRows t (x 0) (x 1) (x 2) (x 3)) 4 2 =
      let v := fourPotential k b r t x
      fourRows t (v 0) (v 1) (v 2) (v 3) 4 2 := by
  simp [fourRows,fourPotential,rowCoefficient,gammaRows,potentialRows,potentialRow0,potentialRow1,potentialRow2,potentialRow3,potentialRow4,potentialRow5,potentialRow6,potentialRow7,genRows,spin,dir0,dir1,dir2,Complex.real_smul,Complex.ofReal_add,Complex.ofReal_inv]

private theorem four_entry50 (b r : ℝ) (k t : ℂ) (x : Four)
    (_hb : (b:ℂ) ≠ 0) (_hr : (r:ℂ) ≠ 0) (_hr₂ : (r:ℂ)^2 = 1-(b:ℂ)^2)
    (_ht : t^2 = 2) :
    rowCoefficient r b k (fourRows t (x 0) (x 1) (x 2) (x 3)) 5 0 =
      let v := fourPotential k b r t x
      fourRows t (v 0) (v 1) (v 2) (v 3) 5 0 := by
  simp [fourRows,fourPotential,rowCoefficient,gammaRows,potentialRows,potentialRow0,potentialRow1,potentialRow2,potentialRow3,potentialRow4,potentialRow5,potentialRow6,potentialRow7,genRows,spin,dir0,dir1,dir2,Complex.real_smul,Complex.ofReal_add,Complex.ofReal_inv]

private theorem four_entry51 (b r : ℝ) (k t : ℂ) (x : Four)
    (hb : (b:ℂ) ≠ 0) (hr : (r:ℂ) ≠ 0) (hr₂ : (r:ℂ)^2 = 1-(b:ℂ)^2)
    (_ht : t^2 = 2) :
    rowCoefficient r b k (fourRows t (x 0) (x 1) (x 2) (x 3)) 5 1 =
      let v := fourPotential k b r t x
      fourRows t (v 0) (v 1) (v 2) (v 3) 5 1 := by
  simp [fourRows,fourPotential,rowCoefficient,gammaRows,potentialRows,potentialRow0,potentialRow1,potentialRow2,potentialRow3,potentialRow4,potentialRow5,potentialRow6,potentialRow7,genRows,spin,dir0,dir1,dir2,Complex.real_smul,Complex.ofReal_add,Complex.ofReal_inv]
  field_simp [hb,hr]
  ring_nf
  simp only [Complex.I_sq,fifth hr₂,fourth hr₂,third hr₂,hr₂]
  ring

private theorem four_entry52 (b r : ℝ) (k t : ℂ) (x : Four)
    (hb : (b:ℂ) ≠ 0) (hr : (r:ℂ) ≠ 0) (hr₂ : (r:ℂ)^2 = 1-(b:ℂ)^2)
    (_ht : t^2 = 2) :
    rowCoefficient r b k (fourRows t (x 0) (x 1) (x 2) (x 3)) 5 2 =
      let v := fourPotential k b r t x
      fourRows t (v 0) (v 1) (v 2) (v 3) 5 2 := by
  simp [fourRows,fourPotential,rowCoefficient,gammaRows,potentialRows,potentialRow0,potentialRow1,potentialRow2,potentialRow3,potentialRow4,potentialRow5,potentialRow6,potentialRow7,genRows,spin,dir0,dir1,dir2,Complex.real_smul,Complex.ofReal_add,Complex.ofReal_inv]
  field_simp [hb,hr]
  ring_nf
  simp only [Complex.I_sq,fifth hr₂,fourth hr₂,third hr₂,hr₂]
  ring

private theorem four_entry60 (b r : ℝ) (k t : ℂ) (x : Four)
    (_hb : (b:ℂ) ≠ 0) (_hr : (r:ℂ) ≠ 0) (_hr₂ : (r:ℂ)^2 = 1-(b:ℂ)^2)
    (_ht : t^2 = 2) :
    rowCoefficient r b k (fourRows t (x 0) (x 1) (x 2) (x 3)) 6 0 =
      let v := fourPotential k b r t x
      fourRows t (v 0) (v 1) (v 2) (v 3) 6 0 := by
  simp [fourRows,fourPotential,rowCoefficient,gammaRows,potentialRows,potentialRow0,potentialRow1,potentialRow2,potentialRow3,potentialRow4,potentialRow5,potentialRow6,potentialRow7,genRows,spin,dir0,dir1,dir2,Complex.real_smul,Complex.ofReal_add,Complex.ofReal_inv]

private theorem four_entry61 (b r : ℝ) (k t : ℂ) (x : Four)
    (hb : (b:ℂ) ≠ 0) (hr : (r:ℂ) ≠ 0) (hr₂ : (r:ℂ)^2 = 1-(b:ℂ)^2)
    (_ht : t^2 = 2) :
    rowCoefficient r b k (fourRows t (x 0) (x 1) (x 2) (x 3)) 6 1 =
      let v := fourPotential k b r t x
      fourRows t (v 0) (v 1) (v 2) (v 3) 6 1 := by
  simp [fourRows,fourPotential,rowCoefficient,gammaRows,potentialRows,potentialRow0,potentialRow1,potentialRow2,potentialRow3,potentialRow4,potentialRow5,potentialRow6,potentialRow7,genRows,spin,dir0,dir1,dir2,Complex.real_smul,Complex.ofReal_add,Complex.ofReal_inv]
  field_simp [hb,hr]
  ring_nf
  simp only [Complex.I_sq,fifth hr₂,fourth hr₂,third hr₂,hr₂]
  ring

private theorem four_entry62 (b r : ℝ) (k t : ℂ) (x : Four)
    (hb : (b:ℂ) ≠ 0) (hr : (r:ℂ) ≠ 0) (hr₂ : (r:ℂ)^2 = 1-(b:ℂ)^2)
    (_ht : t^2 = 2) :
    rowCoefficient r b k (fourRows t (x 0) (x 1) (x 2) (x 3)) 6 2 =
      let v := fourPotential k b r t x
      fourRows t (v 0) (v 1) (v 2) (v 3) 6 2 := by
  simp [fourRows,fourPotential,rowCoefficient,gammaRows,potentialRows,potentialRow0,potentialRow1,potentialRow2,potentialRow3,potentialRow4,potentialRow5,potentialRow6,potentialRow7,genRows,spin,dir0,dir1,dir2,Complex.real_smul,Complex.ofReal_add,Complex.ofReal_inv]
  field_simp [hb,hr]
  ring_nf
  simp only [Complex.I_sq,fifth hr₂,fourth hr₂,third hr₂,hr₂]
  ring

private theorem four_entry70 (b r : ℝ) (k t : ℂ) (x : Four)
    (_hb : (b:ℂ) ≠ 0) (_hr : (r:ℂ) ≠ 0) (_hr₂ : (r:ℂ)^2 = 1-(b:ℂ)^2)
    (_ht : t^2 = 2) :
    rowCoefficient r b k (fourRows t (x 0) (x 1) (x 2) (x 3)) 7 0 =
      let v := fourPotential k b r t x
      fourRows t (v 0) (v 1) (v 2) (v 3) 7 0 := by
  simp [fourRows,fourPotential,rowCoefficient,gammaRows,potentialRows,potentialRow0,potentialRow1,potentialRow2,potentialRow3,potentialRow4,potentialRow5,potentialRow6,potentialRow7,genRows,spin,dir0,dir1,dir2,Complex.real_smul,Complex.ofReal_add,Complex.ofReal_inv]

private theorem four_entry71 (b r : ℝ) (k t : ℂ) (x : Four)
    (hb : (b:ℂ) ≠ 0) (hr : (r:ℂ) ≠ 0) (hr₂ : (r:ℂ)^2 = 1-(b:ℂ)^2)
    (_ht : t^2 = 2) :
    rowCoefficient r b k (fourRows t (x 0) (x 1) (x 2) (x 3)) 7 1 =
      let v := fourPotential k b r t x
      fourRows t (v 0) (v 1) (v 2) (v 3) 7 1 := by
  simp [fourRows,fourPotential,rowCoefficient,gammaRows,potentialRows,potentialRow0,potentialRow1,potentialRow2,potentialRow3,potentialRow4,potentialRow5,potentialRow6,potentialRow7,genRows,spin,dir0,dir1,dir2,Complex.real_smul,Complex.ofReal_add,Complex.ofReal_inv]
  field_simp [hb,hr]
  ring_nf
  simp only [Complex.I_sq,fifth hr₂,fourth hr₂,third hr₂,hr₂]
  ring

private theorem four_entry72 (b r : ℝ) (k t : ℂ) (x : Four)
    (hb : (b:ℂ) ≠ 0) (hr : (r:ℂ) ≠ 0) (hr₂ : (r:ℂ)^2 = 1-(b:ℂ)^2)
    (_ht : t^2 = 2) :
    rowCoefficient r b k (fourRows t (x 0) (x 1) (x 2) (x 3)) 7 2 =
      let v := fourPotential k b r t x
      fourRows t (v 0) (v 1) (v 2) (v 3) 7 2 := by
  simp [fourRows,fourPotential,rowCoefficient,gammaRows,potentialRows,potentialRow0,potentialRow1,potentialRow2,potentialRow3,potentialRow4,potentialRow5,potentialRow6,potentialRow7,genRows,spin,dir0,dir1,dir2,Complex.real_smul,Complex.ofReal_add,Complex.ofReal_inv]
  field_simp [hb,hr]
  ring_nf
  simp only [Complex.I_sq,fifth hr₂,fourth hr₂,third hr₂,hr₂]
  ring

theorem coefficient_four (k : ℤ) (b : ℝ) (hb : b ∈ Set.Ioo (0:ℝ) 1) (x : Four) :
    Input2CoeffExist569.coeffFormula generator (-k) b (fourEmbed x) =
      fourEmbed (fourPotential k b (rho b) (Real.sqrt 2) x) := by
  have h0 : (b:ℂ) ≠ 0 := by exact_mod_cast hb.1.ne'
  have h1 : (rho b:ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (show 0 < 1-b^2 by nlinarith [hb.1,hb.2])).ne'
  have hrs : (rho b:ℂ)^2 = 1-(b:ℂ)^2 := by
    exact_mod_cast Real.sq_sqrt (show 0 ≤ 1-b^2 by nlinarith [hb.1,hb.2])
  have ht : ((Real.sqrt 2:ℝ):ℂ)^2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ))
  unfold fourEmbed
  rw [raw_coefficient]
  apply PiLp.ext
  rintro ⟨i,j⟩
  fin_cases i <;> fin_cases j
  · exact four_entry00 b (rho b) k (Real.sqrt 2) x h0 h1 hrs ht
  · exact four_entry01 b (rho b) k (Real.sqrt 2) x h0 h1 hrs ht
  · exact four_entry02 b (rho b) k (Real.sqrt 2) x h0 h1 hrs ht
  · exact four_entry10 b (rho b) k (Real.sqrt 2) x h0 h1 hrs ht
  · exact four_entry11 b (rho b) k (Real.sqrt 2) x h0 h1 hrs ht
  · exact four_entry12 b (rho b) k (Real.sqrt 2) x h0 h1 hrs ht
  · exact four_entry20 b (rho b) k (Real.sqrt 2) x h0 h1 hrs ht
  · exact four_entry21 b (rho b) k (Real.sqrt 2) x h0 h1 hrs ht
  · exact four_entry22 b (rho b) k (Real.sqrt 2) x h0 h1 hrs ht
  · exact four_entry30 b (rho b) k (Real.sqrt 2) x h0 h1 hrs ht
  · exact four_entry31 b (rho b) k (Real.sqrt 2) x h0 h1 hrs ht
  · exact four_entry32 b (rho b) k (Real.sqrt 2) x h0 h1 hrs ht
  · exact four_entry40 b (rho b) k (Real.sqrt 2) x h0 h1 hrs ht
  · exact four_entry41 b (rho b) k (Real.sqrt 2) x h0 h1 hrs ht
  · exact four_entry42 b (rho b) k (Real.sqrt 2) x h0 h1 hrs ht
  · exact four_entry50 b (rho b) k (Real.sqrt 2) x h0 h1 hrs ht
  · exact four_entry51 b (rho b) k (Real.sqrt 2) x h0 h1 hrs ht
  · exact four_entry52 b (rho b) k (Real.sqrt 2) x h0 h1 hrs ht
  · exact four_entry60 b (rho b) k (Real.sqrt 2) x h0 h1 hrs ht
  · exact four_entry61 b (rho b) k (Real.sqrt 2) x h0 h1 hrs ht
  · exact four_entry62 b (rho b) k (Real.sqrt 2) x h0 h1 hrs ht
  · exact four_entry70 b (rho b) k (Real.sqrt 2) x h0 h1 hrs ht
  · exact four_entry71 b (rho b) k (Real.sqrt 2) x h0 h1 hrs ht
  · exact four_entry72 b (rho b) k (Real.sqrt 2) x h0 h1 hrs ht
end Input2ConeComparison
#print axioms Input2ConeComparison.coefficient_four
