/-
Drawings given by two number literals: the adjacency matrix of the base graph and the matrix of the thinned pairs
(any graph without triangles in place of a two-colouring).
-/
module

public import Row9.Bits

@[expose] public section
namespace Row9

/-- The drawing with the matrix `A` of the base graph and the matrix `T` of the thinned pairs
(bit `n * x + y` belongs to the pair `x`, `y`). -/
def ofBits2 (n A T : ℕ) (hs : ∀ x y : Fin n, A.testBit (n * x + y) = A.testBit (n * y + x))
    (hi : ∀ x : Fin n, A.testBit (n * x + x) = false)
    (ht : ∀ x y : Fin n, T.testBit (n * x + y) = T.testBit (n * y + x)) : Drawing n where
  adj x y := A.testBit (n * x + y)
  adj_symm := hs
  adj_irrefl := hi
  thin x y := T.testBit (n * x + y)
  thin_symm := ht

section
variable {n A T : ℕ} {hs : ∀ x y : Fin n, A.testBit (n * x + y) = A.testBit (n * y + x)}
  {hi : ∀ x : Fin n, A.testBit (n * x + x) = false}
  {ht : ∀ x y : Fin n, T.testBit (n * x + y) = T.testBit (n * y + x)}

theorem ofBits2_adj (x y : Fin n) : (ofBits2 n A T hs hi ht).adj x y = (bitRow n A x).testBit y :=
  (bitRow_testBit y.isLt).symm

theorem ofBits2_thin (x y : Fin n) : (ofBits2 n A T hs hi ht).thin x y = (bitRow n T x).testBit y :=
  (bitRow_testBit y.isLt).symm

/-- No triangle of thinned pairs, if the rows of two points of a thinned pair have no common bit. -/
theorem ofBits2_thinFree (h : ∀ x y : Fin n, T.testBit (n * x + y) = true → bitRow n T x &&& bitRow n T y = 0) :
    (ofBits2 n A T hs hi ht).ThinFree := by
  intro x y z h1 h2 h3
  have := congrArg (fun b => b.testBit z) (h x y h1)
  simp only [Nat.testBit_and, ← ofBits2_thin (A := A) (hs := hs) (hi := hi) (ht := ht), h2, h3, Nat.zero_testBit,
    Bool.and_self, Bool.true_eq_false] at this

/-- No triangle in the base graph, if the rows of joined points have no common bit. -/
theorem ofBits2_triFree (h : ∀ x y : Fin n, A.testBit (n * x + y) = true → bitRow n A x &&& bitRow n A y = 0) :
    (ofBits2 n A T hs hi ht).TriFree := by
  intro x y z h1 h2 h3
  have := congrArg (fun b => b.testBit z) (h x y h1)
  simp only [Nat.testBit_and, ← ofBits2_adj (T := T) (hs := hs) (hi := hi) (ht := ht), h2, h3, Nat.zero_testBit,
    Bool.and_self, Bool.true_eq_false] at this

end
end Row9
