/-
Drawings given by number literals: the adjacency matrix of the base graph as one number, and the two-colouring of
the points that says which pairs are thinned.  (The lift and its double use are due to J. A. Liu.)
-/
module

public import Row9.Defs
public import Mathlib.Data.Nat.Bitwise

@[expose] public section
namespace Row9

/-- The row of the point `x` in the matrix `A`: bit `y` is set iff `x` and `y` are joined. -/
def bitRow (n A x : ℕ) : ℕ := (A >>> (n * x)) % 2 ^ n

theorem bitRow_lt (n A x : ℕ) : bitRow n A x < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos n)

theorem bitRow_testBit {n A x y : ℕ} (hy : y < n) : (bitRow n A x).testBit y = A.testBit (n * x + y) := by
  rw [bitRow, Nat.testBit_mod_two_pow, decide_eq_true hy, Bool.true_and, Nat.testBit_shiftRight]

/-- The drawing with the matrix `A` (bit `n * x + y`: the points `x` and `y` are joined) and the colouring `C`
(bit `x`: the colour of `x`).  The lift is thinned over all pairs with two different colours. -/
def ofBits (n A C : ℕ) (hs : ∀ x y : Fin n, A.testBit (n * x + y) = A.testBit (n * y + x))
    (hi : ∀ x : Fin n, A.testBit (n * x + x) = false) : Drawing n where
  adj x y := A.testBit (n * x + y)
  adj_symm := hs
  adj_irrefl := hi
  thin x y := C.testBit x != C.testBit y
  thin_symm x y := bne_comm

section
variable {n A C : ℕ} {hs : ∀ x y : Fin n, A.testBit (n * x + y) = A.testBit (n * y + x)}
  {hi : ∀ x : Fin n, A.testBit (n * x + x) = false}

theorem ofBits_adj (x y : Fin n) : (ofBits n A C hs hi).adj x y = (bitRow n A x).testBit y :=
  (bitRow_testBit y.isLt).symm

theorem ofBits_thin (x y : Fin n) : (ofBits n A C hs hi).thin x y = (C.testBit x != C.testBit y) := rfl

/-- Two colours: no triangle of thinned pairs. -/
theorem ofBits_thinFree : (ofBits n A C hs hi).ThinFree := by
  intro x y z
  simp only [ofBits_thin]
  cases C.testBit x <;> cases C.testBit y <;> cases C.testBit z <;> decide

/-- No triangle in the base graph, if the rows of joined points have no common bit. -/
theorem ofBits_triFree (h : ∀ x y : Fin n, A.testBit (n * x + y) = true → bitRow n A x &&& bitRow n A y = 0) :
    (ofBits n A C hs hi).TriFree := by
  intro x y z h1 h2 h3
  have := congrArg (fun b => b.testBit z) (h x y h1)
  simp only [Nat.testBit_and, ← ofBits_adj (C := C) (hs := hs) (hi := hi), h2, h3, Nat.zero_testBit,
    Bool.and_self, Bool.true_eq_false] at this

end
end Row9
