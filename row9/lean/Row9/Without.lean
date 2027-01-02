/- The same drawing, one pair of points not thinned (for controls: which pairs are needed). -/
module

public import Row9.Defs

@[expose] public section
namespace Row9.Blue

/-- the drawing `D` with the pair `a`, `b` not thinned -/
def _root_.Row9.Drawing.without {n : ℕ} (D : Drawing n) (a b : Fin n) : Drawing n :=
  { D with
    thin := fun x y => D.thin x y && !(x == a && y == b || x == b && y == a)
    thin_symm := fun x y => by
      rw [D.thin_symm x y, Bool.or_comm (x == a && y == b), Bool.and_comm (x == a), Bool.and_comm (x == b)] }

instance decLift {n : ℕ} (D : Drawing n) : DecidableRel (lift D).Adj := fun a b =>
  inferInstanceAs (Decidable ((a.1 < b.1 ∧ BlueLt D a.1 b.1 a.2 b.2) ∨ (b.1 < a.1 ∧ BlueLt D b.1 a.1 b.2 a.2) ∨
    (a.1 = b.1 ∧ BlueEq a.2 b.2)))

/-- nine different points with blue pairs only -/
theorem not_cliqueFree_of {n : ℕ} {D : Drawing n} (K : Finset (Pt n)) (c : K.card = 9)
    (h : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (lift D).Adj a b) : ¬ (lift D).CliqueFree 9 := fun f =>
  f K ((SimpleGraph.isNClique_iff _).mpr ⟨fun a ha b hb ne => h a ha b hb ne, c⟩)

end Row9.Blue
