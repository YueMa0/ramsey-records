/-
A colouring made of a core and the vertices of `M(797)` outside it.
-/
module

public import RamseyBlocks.Mathon

@[expose] public section

/-!
# The graph

A colouring is given by `Data`.  Its first `out` vertices are vertices of the Mathon graph `M(797)`,
in increasing order; the others are the `n` vertices of the core.  Every core vertex has a *type*:

* a number below `1596`: the vertex is a *copy* of the vertex of `M(797)` with this number, which is
  not among the first `out` vertices, and has its colours towards all of them;
* `1596`: the vertex is red to all of the first `out` vertices;
* `1597`: the vertex is blue to all of them.

The colours inside the core are given by a table.  The core vertices are stored in another order
than in the graph: first the constant red ones (positions below `a`), then the copies (positions
below `b`), then the constant blue ones.  `posT` gives the position of each core vertex.

`Data.red` is the whole graph as a program on natural numbers.
-/

namespace RamseyBlocks

open Search

/-- The data of a colouring. -/
structure Data where
  /-- The number of vertices outside the core. -/
  out : ℕ
  /-- Their numbers in `M(797)`, 11 bits each. -/
  outT : ℕ
  /-- The set of the numbers that do not occur among them. -/
  sigma : ℕ
  /-- The number of core vertices. -/
  n : ℕ
  /-- The number of constant red core vertices. -/
  a : ℕ
  /-- The number of core vertices that are not constant blue. -/
  b : ℕ
  /-- The position of each core vertex, 9 bits each. -/
  posT : ℕ
  /-- The types by position, 11 bits each. -/
  typT : ℕ
  /-- The red neighbours in the core by position, `n` bits each. -/
  rowT : ℕ

namespace Data

variable (D : Data)

/-- The number in `M(797)` of the vertex `v < out`. -/
def num (v : ℕ) : ℕ := (D.outT >>> (11 * v)) &&& 2047

/-- The position of the vertex `out + f`. -/
def pos (f : ℕ) : ℕ := (D.posT >>> (9 * f)) &&& 511

/-- The type of the core vertex with position `i`. -/
def typ (i : ℕ) : ℕ := (D.typT >>> (11 * i)) &&& 2047

/-- Bit `j` of `row i` says whether the edge between the positions `i` and `j` is red. -/
def row (i : ℕ) : ℕ := (D.rowT >>> (D.n * i)) &&& (2 ^ D.n - 1)

/-- The colour between a core vertex of type `t` and the vertex `k` of `M(797)`. -/
def typeB (t k : ℕ) : Bool := if t < 1596 then mathonB t k else t == 1596

/-- The red edges. -/
def red (i j : ℕ) : Bool :=
  if i < D.out then
    if j < D.out then mathonB (D.num i) (D.num j) else typeB (D.typ (D.pos (j - D.out))) (D.num i)
  else if j < D.out then typeB (D.typ (D.pos (i - D.out))) (D.num j)
  else i != j && (D.row (D.pos (i - D.out))).testBit (D.pos (j - D.out))

/-- The table is symmetric, for row `i` and the columns before `i`. -/
def symmRow (i : ℕ) : Bool := decide (∀ j < i, (D.row i).testBit j = (D.row j).testBit i)

/-- The type of a constant vertex of colour `c`. -/
def const : Bool → ℕ
  | true => 1596
  | false => 1597

/-- What the kernel checks about the data. -/
structure Valid : Prop where
  num_lt : ∀ v < D.out, D.num v < 1596 ∧ D.sigma.testBit (D.num v) = false
  num_step : ∀ v < D.out - 1, D.num v < D.num (v + 1)
  pos_lt : ∀ f < D.n, D.pos f < D.n
  pos_inv : ∃ T, ∀ f < D.n, (T >>> (9 * D.pos f)) &&& 511 = f
  typ_red : ∀ i < D.a, D.typ i = 1596
  typ_copy : ∀ i < D.b, D.a ≤ i → D.typ i < 1596 ∧ D.sigma.testBit (D.typ i) = true
  typ_blue : ∀ i < D.n, D.b ≤ i → D.typ i = 1597
  row_symm : Rows D.symmRow 0 D.n
  row_irrefl : ∀ i < D.n, (D.row i).testBit i = false
  a_le : D.a ≤ D.b
  b_le : D.b ≤ D.n

variable {D}

namespace Valid

variable (h : D.Valid)
include h

theorem num_mono {v w : ℕ} (hw : w < D.out) (hvw : v < w) : D.num v < D.num w := by
  induction w with
  | zero => omega
  | succ w ih =>
    have h1 := h.num_step w (by omega)
    by_cases hv : v = w
    · rw [hv]
      exact h1
    · exact (ih (by omega) (by omega)).trans h1

theorem num_inj {v w : ℕ} (hv : v < D.out) (hw : w < D.out) (e : D.num v = D.num w) : v = w := by
  rcases Nat.lt_trichotomy v w with hvw | hvw | hvw
  · exact absurd e (h.num_mono hw hvw).ne
  · exact hvw
  · exact absurd e.symm (h.num_mono hv hvw).ne

theorem num_ne {v i : ℕ} (hv : v < D.out) (hi : i < D.b) (ha : D.a ≤ i) : D.typ i ≠ D.num v := by
  intro e
  have h1 := (h.typ_copy i hi ha).2
  rw [e, (h.num_lt v hv).2] at h1
  exact Bool.false_ne_true h1

theorem pos_inj {f g : ℕ} (hf : f < D.n) (hg : g < D.n) (e : D.pos f = D.pos g) : f = g := by
  obtain ⟨T, hT⟩ := h.pos_inv
  rw [← hT f hf, ← hT g hg, e]

theorem row_comm {i j : ℕ} (hi : i < D.n) (hj : j < D.n) :
    (D.row i).testBit j = (D.row j).testBit i := by
  rcases Nat.lt_trichotomy i j with hij | hij | hij
  · exact (of_decide_eq_true (h.row_symm j hj (Nat.zero_le j)) i hij).symm
  · rw [hij]
  · exact of_decide_eq_true (h.row_symm i hi (Nat.zero_le i)) j hij

theorem typ_const {c : Bool} {i : ℕ} (hi : i < D.n) :
    D.typ i = const c ↔ bif c then i < D.a else D.b ≤ i := by
  have h1 := h.a_le
  by_cases ha : i < D.a
  · rw [h.typ_red i ha]
    cases c
    · exact iff_of_false (by decide) (Nat.not_le.2 (by omega))
    · exact iff_of_true rfl ha
  by_cases hb : i < D.b
  · have h2 := (h.typ_copy i hb (by omega)).1
    cases c
    · exact iff_of_false (fun e ↦ by rw [e] at h2; exact absurd h2 (by decide)) (Nat.not_le.2 hb)
    · exact iff_of_false (fun e ↦ by rw [e] at h2; exact absurd h2 (by decide)) ha
  · rw [h.typ_blue i hi (by omega)]
    cases c
    · exact iff_of_true rfl (Nat.not_lt.1 hb)
    · exact iff_of_false (by decide) ha

/-! ## The graph -/

theorem red_symm {i j : ℕ} (hi : i < D.out + D.n) (hj : j < D.out + D.n) :
    D.red i j = D.red j i := by
  by_cases h1 : i < D.out <;> by_cases h2 : j < D.out <;> simp only [red, h1, h2, ↓reduceIte]
  · exact mathonB_symm (h.num_lt i h1).1 (h.num_lt j h2).1
  · rw [bne_comm, h.row_comm (h.pos_lt _ (by omega)) (h.pos_lt _ (by omega))]

theorem red_irrefl (i : ℕ) : D.red i i = false := by
  by_cases h1 : i < D.out
  · simp only [red, h1, ↓reduceIte]
    exact mathonB_irrefl (h.num_lt i h1).1
  · simp [red, h1]

end Valid

/-- The graph; red edges are graph edges. -/
def graph (h : D.Valid) : SimpleGraph (Fin (D.out + D.n)) where
  Adj i j := D.red i.val j.val = true
  symm := ⟨fun i j e ↦ (h.red_symm j.isLt i.isLt).trans e⟩
  loopless := ⟨fun i e ↦ Bool.false_ne_true ((h.red_irrefl i.val).symm.trans e)⟩

/-! ## The definition, read back -/

variable (h : D.Valid) {x y : Fin (D.out + D.n)}

theorem graph_adj : (graph h).Adj x y ↔ D.red x.val y.val = true := Iff.rfl

/-- The position of a core vertex. -/
def cpos (x : Fin (D.out + D.n)) : ℕ := D.pos (x.val - D.out)

include h in
theorem cpos_lt (hx : ¬x.val < D.out) : cpos x < D.n := h.pos_lt _ (by have := x.isLt; omega)

include h in
theorem cpos_inj (hx : ¬x.val < D.out) (hy : ¬y.val < D.out) (e : cpos x = cpos y) : x = y := by
  have hx' := x.isLt
  have hy' := y.isLt
  have := h.pos_inj (f := x.val - D.out) (g := y.val - D.out) (by omega) (by omega) e
  exact Fin.ext (by omega)

/-- Outside the core, the graph is `M(797)`. -/
theorem adj_out (hx : x.val < D.out) (hy : y.val < D.out) :
    (graph h).Adj x y ↔ mathonB (D.num x) (D.num y) = true := by
  rw [graph_adj, red]
  simp only [hx, hy, ↓reduceIte]

/-- Inside the core, the graph is the table. -/
theorem adj_core (hx : ¬x.val < D.out) (hy : ¬y.val < D.out) (hxy : x ≠ y) :
    (graph h).Adj x y ↔ (D.row (cpos x)).testBit (cpos y) = true := by
  have e : D.red x.val y.val = (D.row (cpos x)).testBit (cpos y) := by
    rw [red, ite_eq_right hx, ite_eq_right hy, bne_iff_ne.2 fun e ↦ hxy (Fin.ext e)]
    exact Bool.true_and _
  rw [graph_adj, e]

/-- Between the core and the other vertices, the colour is given by the type. -/
theorem adj_type (hx : ¬x.val < D.out) (hy : y.val < D.out) :
    (graph h).Adj x y ↔ typeB (D.typ (cpos x)) (D.num y) = true := by
  have e : D.red x.val y.val = typeB (D.typ (cpos x)) (D.num y) := by
    rw [red, ite_eq_right hx, ite_eq_left hy]
    rfl
  rw [graph_adj, e]

end Data
end RamseyBlocks
