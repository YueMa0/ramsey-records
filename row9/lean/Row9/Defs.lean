/-
The thinned double lift of an ordered triangle-free graph (row 9).

A drawing is a graph on `Fin n`; the order of `Fin n` matters.  Every base point `x` is replaced by 36 points
`(x, (s, i), (t, c))` with sides `s, t : Bool` and indices `i, c : Fin 3`.  The ordered six-fold lift and its use
twice in a row are due to J. A. Liu; only the thinning (`thin`) is added here.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.Prod

@[expose] public section
namespace Row9

/-- A label on one level: a side and an index modulo three. -/
abbrev Lab := Bool × Fin 3

/-- Both labels `((s, i), (t, c))` of a point over one base point. -/
abbrev Two := Lab × Lab

/-- The points of the double lift. -/
abbrev Pt (n : ℕ) := Fin n × Two

/-- Same side, and the index goes up by one (modulo three). -/
def Up (p q : Lab) : Prop := p.1 = q.1 ∧ q.2 = p.2 + 1

instance (p q : Lab) : Decidable (Up p q) := inferInstanceAs (Decidable (_ ∧ _))

/-- A drawing: a graph on `Fin n` and the pairs of base points over which the lift is thinned. -/
structure Drawing (n : ℕ) where
  adj : Fin n → Fin n → Bool
  adj_symm : ∀ x y, adj x y = adj y x
  adj_irrefl : ∀ x, adj x x = false
  thin : Fin n → Fin n → Bool
  thin_symm : ∀ x y, thin x y = thin y x

/-- Blue pairs over two base points `x < y`: every pair over a base edge; otherwise exactly one of the two
levels goes up, or both go up and the pair `x y` is not thinned. -/
def BlueLt {n : ℕ} (D : Drawing n) (x y : Fin n) (p q : Two) : Prop :=
  D.adj x y = true ∨ (Up p.1 q.1 ∧ ¬ Up p.2 q.2) ∨ (¬ Up p.1 q.1 ∧ Up p.2 q.2) ∨
    (Up p.1 q.1 ∧ Up p.2 q.2 ∧ D.thin x y = false)

/-- Blue pairs over one base point. -/
def BlueEq (p q : Two) : Prop :=
  p.1.1 ≠ q.1.1 ∨ (p.1.2 = q.1.2 ∧ p.2.1 ≠ q.2.1) ∨ (p.1.2 < q.1.2 ∧ Up p.2 q.2) ∨
    (q.1.2 < p.1.2 ∧ Up q.2 p.2)

instance {n : ℕ} (D : Drawing n) (x y : Fin n) (p q : Two) : Decidable (BlueLt D x y p q) :=
  inferInstanceAs (Decidable (_ ∨ _))

instance (p q : Two) : Decidable (BlueEq p q) := inferInstanceAs (Decidable (_ ∨ _))

/-- The blue graph of the thinned double lift. -/
def lift {n : ℕ} (D : Drawing n) : SimpleGraph (Pt n) where
  Adj a b := (a.1 < b.1 ∧ BlueLt D a.1 b.1 a.2 b.2) ∨ (b.1 < a.1 ∧ BlueLt D b.1 a.1 b.2 a.2) ∨
    (a.1 = b.1 ∧ BlueEq a.2 b.2)
  symm := by
    constructor
    rintro a b (h | h | ⟨h, h'⟩)
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · refine Or.inr (Or.inr ⟨h.symm, ?_⟩)
      rcases h' with h' | ⟨h1, h2⟩ | h' | h'
      · exact Or.inl (Ne.symm h')
      · exact Or.inr (Or.inl ⟨h1.symm, Ne.symm h2⟩)
      · exact Or.inr (Or.inr (Or.inr h'))
      · exact Or.inr (Or.inr (Or.inl h'))
  loopless := by
    refine ⟨fun a h => ?_⟩
    rcases h with h | h | ⟨_, h⟩
    · exact lt_irrefl _ h.1
    · exact lt_irrefl _ h.1
    · rcases h with h | h | h | h
      · exact h rfl
      · exact h.2 rfl
      · exact lt_irrefl _ h.1
      · exact lt_irrefl _ h.1

/-- No triangle in the base graph. -/
def Drawing.TriFree {n : ℕ} (D : Drawing n) : Prop :=
  ∀ x y z, D.adj x y = true → D.adj y z = true → D.adj x z = true → False

/-- No triangle in the graph of the thinned pairs. -/
def Drawing.ThinFree {n : ℕ} (D : Drawing n) : Prop :=
  ∀ x y z, D.thin x y = true → D.thin y z = true → D.thin x z = true → False

/-- Every independent set of the base graph has at most `a` points. -/
def Drawing.IndepLe {n : ℕ} (D : Drawing n) (a : ℕ) : Prop :=
  ∀ X : Finset (Fin n), (∀ x ∈ X, ∀ y ∈ X, D.adj x y = false) → X.card ≤ a

end Row9
