/-
Searches in an induced subgraph.
-/
module

public import RamseyBlocks.Search

@[expose] public section

/-!
# Searches in an induced subgraph

`amb` is a graph on the natural numbers, given as a Boolean function.  `Induced` holds the tables
for a search in the subgraph on the numbers `hood 0, …, hood (m - 1)`, and `Induced.Checks.card_le`
turns the result into a bound for the cliques of `amb` among these numbers.
-/

namespace RamseyBlocks

open Search

/-- A set of numbers, and the tables for the search in the subgraph on it. -/
structure Induced where
  /-- The number of vertices. -/
  m : ℕ
  /-- The vertices, 11 bits each. -/
  hoodT : ℕ
  /-- The modulus of the codes. -/
  p : ℕ
  /-- Neighbours, by code. -/
  rowT : ℕ
  /-- Vertices that are not neighbours, by code. -/
  nonT : ℕ
  /-- Single vertices, by code. -/
  bitT : ℕ

namespace Induced

variable (I : Induced)

/-- The vertex with position `i`. -/
def hood (i : ℕ) : ℕ := (I.hoodT >>> (11 * i)) &&& 2047

/-- Neighbours, by code. -/
def row : ℕ → ℕ := entry (I.m + 52) I.rowT

/-- Vertices that are not neighbours, by code. -/
def non : ℕ → ℕ := entry (I.m + 52) I.nonT

/-- Single vertices, by code. -/
def bit : ℕ → ℕ := entry (I.m + 52) I.bitT

/-- The part of the search for a clique with first vertex `i` and `t + 2` vertices in which the
first vertex to branch on is in `[x, y)`. -/
def rowTest (t x y i : ℕ) : Bool := rowPiece I.p I.row I.non I.bit I.m t x y i

variable (amb : ℕ → ℕ → Bool)

/-- The graph on the positions. -/
def adj (i j : ℕ) : Prop := amb (I.hood i) (I.hood j) = true

/-- Cliques with first vertex in `[x, y)` have at most `t + 1` vertices. -/
def RowsDone (t x y : ℕ) : Prop := Done I.p I.row I.non I.bit I.m (I.adj amb) t x y

/-- What the kernel checks about the tables. -/
structure Checks : Prop where
  row_spec : ∀ i < I.m, ∀ j < i,
    mem (I.row (code I.p i)) j = amb (I.hood i) (I.hood j) ∧
      mem (I.row (code I.p j)) i = amb (I.hood i) (I.hood j)
  row_self : ∀ i < I.m, mem (I.row (code I.p i)) i = false
  non_row : ∀ i < I.m, I.non (code I.p i) >>> 52 =
    (I.row (code I.p i) >>> 52) ^^^ (2 ^ I.m - 1) ^^^ 2 ^ i
  bit_row : ∀ i < I.m, I.bit (code I.p i) >>> 52 = 2 ^ i

variable {I amb}

theorem row_lt (r : ℕ) : I.row r < 2 ^ (I.m + 52) := entry_lt _ _ r

namespace Checks

variable (C : I.Checks amb) (irrefl : ∀ x, amb x x = false)
  (symm : ∀ i < I.m, ∀ j < I.m, amb (I.hood i) (I.hood j) = amb (I.hood j) (I.hood i))

include C irrefl symm

theorem row_mem {i j : ℕ} (hi : i < I.m) (hj : j < I.m) :
    mem (I.row (code I.p i)) j = amb (I.hood i) (I.hood j) := by
  rcases Nat.lt_trichotomy i j with h | h | h
  · rw [(C.row_spec j hj i h).2, symm j hj i hi]
  · rw [← h, C.row_self i hi, irrefl]
  · exact (C.row_spec i hi j h).1

theorem good : Good I.p I.row I.non I.bit I.m (I.adj amb) where
  mem_row i hi j hj e := (C.row_mem irrefl symm hi hj).trans e
  mem_non i hi j hj e := by
    have hm : (2 ^ I.m - 1).testBit j = true := by
      rw [Nat.testBit_two_pow_sub_one]
      exact decide_eq_true hj
    rw [mem_eq, C.non_row i hi, Nat.testBit_xor, Nat.testBit_xor, ← mem_eq,
      C.row_mem irrefl symm hi hj, hm, Nat.testBit_two_pow] at e
    by_cases hij : i = j
    · subst hij
      simp [irrefl] at e
    · refine ⟨hij, fun e' ↦ ?_⟩
      rw [adj] at e'
      simp [hij, e'] at e
  mem_bit i hi j _ := by
    rw [mem_eq, C.bit_row i hi, Nat.testBit_two_pow]
    exact decide_eq_decide.2 eq_comm
  bit_lt r := entry_lt _ _ r

/-- **A clique of `amb` among the numbers `hood i` has at most `t + 1` vertices.** -/
theorem card_le {t : ℕ} (rows : I.RowsDone amb t 0 I.m) {K : Finset ℕ}
    (hK : ∀ x ∈ K, ∃ i < I.m, I.hood i = x)
    (hadj : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → amb x y = true) : K.card ≤ t + 1 := by
  classical
  choose! pos hpos using hK
  have hinj : Set.InjOn pos (K : Set ℕ) := fun x hx y hy e ↦ by
    rw [← (hpos x hx).2, ← (hpos y hy).2, e]
  have hclique : Clique I.m (I.adj amb) (K.image pos) := by
    refine ⟨fun i hi ↦ ?_, fun i hi j hj hij ↦ ?_⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hi
      exact (hpos x hx).1
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hi
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hj
      rw [adj, (hpos x hx).2, (hpos y hy).2]
      exact hadj x hx y hy fun e ↦ hij (by rw [e])
  rw [← Finset.card_image_of_injOn hinj]
  rcases (K.image pos).eq_empty_or_nonempty with h0 | ⟨i, hi⟩
  · simp [h0]
  · exact rows.card_le (C.good irrefl symm) row_lt hclique ⟨i, hi, hclique.lt i hi⟩

end Checks
end Induced
end RamseyBlocks
