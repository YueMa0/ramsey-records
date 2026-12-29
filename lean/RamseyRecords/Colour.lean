/- Red/blue colourings as Bool-valued functions, cliques, and the parts of a set of pairs (old vertex, position). -/
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
namespace RamseyRecords
open Finset

/-- A colouring of the pairs of V: true = red, false = blue.  The diagonal has no meaning. -/
abbrev Paint (V : Type) := V → V → Bool

def Symmetric {V : Type} (G : Paint V) := ∀ x y, G x y = G y x

/-- Q is a clique of colour c. -/
def Clique {V : Type} (G : Paint V) (c : Bool) (Q : Finset V) :=
  ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → G x y = c

/-- Every clique of colour c has fewer than k c vertices. -/
def Free {V : Type} (G : Paint V) (k : Bool → ℕ) :=
  ∀ c Q, Clique G c Q → Q.card < k c

/-- k for red, l for blue. -/
def orders (k l : ℕ) (c : Bool) : ℕ := if c then k else l

variable {V P : Type} [DecidableEq V] [DecidableEq P]

/-- The old vertices that occur in B. -/
def labels (B : Finset (V × P)) : Finset V := B.image Prod.fst
/-- The positions that occur in B over the old vertex d. -/
def bunch (B : Finset (V × P)) (d : V) : Finset P :=
  (B.filter (fun z => z.1 = d)).image Prod.snd

@[simp] theorem mem_bunch {B : Finset (V × P)} {d : V} {i : P} :
    i ∈ bunch B d ↔ (d,i) ∈ B := by
  constructor
  · intro h
    obtain ⟨⟨y,j⟩,hy,rfl⟩ := mem_image.mp h
    obtain ⟨hz,e⟩ := mem_filter.mp hy
    change y=d at e
    subst y
    exact hz
  · intro h
    exact mem_image.mpr ⟨(d,i),mem_filter.mpr ⟨h,rfl⟩,rfl⟩

theorem count_bunch (B : Finset (V × P)) :
    ∑ d ∈ labels B, (bunch B d).card = B.card := by
  have eq (x : V) : (bunch B x).card = (B.filter (fun z => z.1 = x)).card := by
    apply card_image_iff.mpr
    intro a ha b hb e
    exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) e
  simp_rw [eq]
  rw [sum_card_fiberwise_eq_card_filter B (labels B) Prod.fst]
  exact congrArg Finset.card (filter_eq_self.mpr (fun z hz => mem_image_of_mem Prod.fst hz))

end RamseyRecords
