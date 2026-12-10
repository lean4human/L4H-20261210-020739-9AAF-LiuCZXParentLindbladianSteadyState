import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Data.Finset.Update

open Matrix Filter
open scoped Topology ComplexConjugate

/-- The two-site change of basis in Appendix F. -/
def CZXSteadyStateTarget.czxU : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0, 0, 0; 0, 0, 0, 1; 0, 1, 0, 0; 0, 0, 1, 0]
/-- The signed permutation in Appendix F, with source indices shifted by one. -/
def CZXSteadyStateTarget.czxV : Matrix (Fin 16) (Fin 16) ℂ := fun r c =>
  if (r, c) ∈ ({(0, 0), (1, 15), (2, 2), (3, 13), (4, 4), (5, 11),
      (6, 6), (8, 1), (9, 14), (10, 3), (12, 5), (13, 10), (14, 7),
      (15, 8)} : Finset (Fin 16 × Fin 16)) then 1
  else if (r, c) = (7, 9) ∨ (r, c) = (11, 12) then -1 else 0
/-- The common two-site block weight. -/
noncomputable def CZXSteadyStateTarget.mu : ℝ := Real.sqrt 3 / 4
/-- The scalar multiplying the four-dimensional multiplicity identity. -/
noncomputable def CZXSteadyStateTarget.nu : ℝ := Real.sqrt 3 / 16
private def CZXSteadyStateTarget.block4 (l z : Fin 2) : Fin 4 := ⟨2 * l.val + z.val, by omega⟩
private def CZXSteadyStateTarget.block16 (l : Fin 2) (m : Fin 4) (z : Fin 2) : Fin 16 :=
  ⟨8 * l.val + 2 * m.val + z.val, by omega⟩
/-- Block pinching and partial trace, conjugated by the two source unitaries. -/
noncomputable def CZXSteadyStateTarget.renormS (x : Matrix (Fin 16) (Fin 16) ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  CZXSteadyStateTarget.czxUᴴ * Matrix.of (fun r s => if @Fin.divNat 2 2 r = @Fin.divNat 2 2 s then
    ∑ m : Fin 4, (CZXSteadyStateTarget.czxV * x * CZXSteadyStateTarget.czxVᴴ)
      (CZXSteadyStateTarget.block16 (@Fin.divNat 2 2 r) m (@Fin.modNat 2 2 r))
      (CZXSteadyStateTarget.block16 (@Fin.divNat 2 2 s) m (@Fin.modNat 2 2 s))
    else 0) * CZXSteadyStateTarget.czxU
/-- Insertion of the normalized multiplicity state, with the source tensor order. -/
noncomputable def CZXSteadyStateTarget.renormT (y : Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix (Fin 16) (Fin 16) ℂ :=
  CZXSteadyStateTarget.czxVᴴ * Matrix.of (fun r s => if @Fin.divNat 2 8 r = @Fin.divNat 2 8 s then
    ((CZXSteadyStateTarget.nu / CZXSteadyStateTarget.mu : ℝ) : ℂ) * (1 : Matrix (Fin 4) (Fin 4) ℂ)
      ((@Fin.divNat 4 2 ∘ @Fin.modNat 2 8) r) ((@Fin.divNat 4 2 ∘ @Fin.modNat 2 8) s) *
      (CZXSteadyStateTarget.czxU * y * CZXSteadyStateTarget.czxUᴴ) (CZXSteadyStateTarget.block4 (@Fin.divNat 2 8 r) (@Fin.modNat 8 2 r))
        (CZXSteadyStateTarget.block4 (@Fin.divNat 2 8 s) (@Fin.modNat 8 2 s)) else 0) * CZXSteadyStateTarget.czxV
/-- The source four-site channel, T composed with S. -/
noncomputable def CZXSteadyStateTarget.localChannel (x : Matrix (Fin 16) (Fin 16) ℂ) :
    Matrix (Fin 16) (Fin 16) ℂ := CZXSteadyStateTarget.renormT (CZXSteadyStateTarget.renormS x)
/-- Cyclic displacement of a site. -/
def CZXSteadyStateTarget.site {n : ℕ} (i : Fin n) (k : ℕ) : Fin n :=
  ⟨(i.val + k) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
/-- The four bits of a cyclic window, first site most significant. -/
def CZXSteadyStateTarget.windowCode {n : ℕ} (i : Fin n) (x : Fin n → Fin 2) : Fin 16 :=
  ⟨8 * (x (CZXSteadyStateTarget.site i 0)).val + 4 * (x (CZXSteadyStateTarget.site i 1)).val +
      2 * (x (CZXSteadyStateTarget.site i 2)).val + (x (CZXSteadyStateTarget.site i 3)).val, by
    have := (x (CZXSteadyStateTarget.site i 0)).isLt
    have := (x (CZXSteadyStateTarget.site i 1)).isLt
    have := (x (CZXSteadyStateTarget.site i 2)).isLt
    have := (x (CZXSteadyStateTarget.site i 3)).isLt
    omega⟩
private def CZXSteadyStateTarget.digit (p : Fin 16) (k : ℕ) : Fin 2 :=
  ⟨p.val / 2 ^ k % 2, Nat.mod_lt _ (by decide)⟩
/-- Write a four-bit word into a cyclic window. -/
def CZXSteadyStateTarget.windowUpdate {n : ℕ} (i : Fin n) (x : Fin n → Fin 2) (p : Fin 16) :
    Fin n → Fin 2 :=
  Function.update (Function.update (Function.update (Function.update x
    (CZXSteadyStateTarget.site i 0) (CZXSteadyStateTarget.digit p 3)) (CZXSteadyStateTarget.site i 1) (CZXSteadyStateTarget.digit p 2))
    (CZXSteadyStateTarget.site i 2) (CZXSteadyStateTarget.digit p 1)) (CZXSteadyStateTarget.site i 3) (CZXSteadyStateTarget.digit p 0)
/-- E tensored with the identity on the complement of a cyclic window. -/
noncomputable def CZXSteadyStateTarget.windowChannel (n : ℕ) (i : Fin n)
    (a : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ := fun x y =>
  ∑ p : Fin 16, ∑ q : Fin 16,
    CZXSteadyStateTarget.localChannel (Matrix.single p q 1) (CZXSteadyStateTarget.windowCode i x) (CZXSteadyStateTarget.windowCode i y) *
      a (CZXSteadyStateTarget.windowUpdate i x p) (CZXSteadyStateTarget.windowUpdate i y q)
/-- Matrix of a window channel in the matrix-unit basis. -/
noncomputable def CZXSteadyStateTarget.windowSuperoperator (n : ℕ) (i : Fin n) :
    Matrix ((Fin n → Fin 2) × (Fin n → Fin 2))
      ((Fin n → Fin 2) × (Fin n → Fin 2)) ℂ := fun x y =>
  CZXSteadyStateTarget.windowChannel n i (Matrix.single y.1 y.2 1) x.1 x.2
/-- The parent generator, summed over zero-based even starting sites. -/
noncomputable def CZXSteadyStateTarget.parentLindbladian (n : ℕ) :
    Matrix ((Fin n → Fin 2) × (Fin n → Fin 2))
      ((Fin n → Fin 2) × (Fin n → Fin 2)) ℂ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val % 2 = 0),
    (CZXSteadyStateTarget.windowSuperoperator n i - 1)
/-- The tensor power of sigma-x, which flips every bit. -/
def CZXSteadyStateTarget.tensorX (n : ℕ) : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  fun x y => if x = (fun j => y j + 1) then 1 else 0
/-- Product of the controlled-z gates on every edge of the ring. -/
def CZXSteadyStateTarget.cz (n : ℕ) : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  Matrix.diagonal fun x => (-1 : ℂ) ^ ∑ j : Fin n, (x j).val * (x (CZXSteadyStateTarget.site j 1)).val
/-- The CZX symmetry operator, in the source order CZ times X. -/
def CZXSteadyStateTarget.czxUnitary (n : ℕ) : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  CZXSteadyStateTarget.cz n * CZXSteadyStateTarget.tensorX n
/-- The matrix exponential of the source parent generator acting on an operator. -/
noncomputable def CZXSteadyStateTarget.evolution (n : ℕ) (t : ℝ)
    (a : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ := fun x y =>
  (NormedSpace.exp ((t : ℂ) • CZXSteadyStateTarget.parentLindbladian n)).mulVec
    (fun p => a p.1 p.2) (x, y)

/-- The limit in (F19) for every even ring with four distinct sites per window. -/
def wishpool_target_prop : Prop := ∀ n : ℕ, Even n → 4 ≤ n →
  Tendsto (fun t : ℝ => CZXSteadyStateTarget.evolution n t (((2 : ℂ) ^ n)⁻¹ • (1 + CZXSteadyStateTarget.tensorX n))) atTop
    (𝓝 (((2 : ℂ) ^ n)⁻¹ •
      (1 + (2 : ℂ) ^ (1 - (n / 2 : ℕ) : ℤ) • CZXSteadyStateTarget.czxUnitary n)))
