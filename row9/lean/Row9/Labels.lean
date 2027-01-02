/-
Finite statements about the labels of points that are pairwise red, used by `Row9.Red`.  All are checked by `decide`.

`Rel o p q` is what redness says about the labels `p`, `q` of two points whose base points are in the relation `o`,
if nothing is known about the thinned pairs: both levels go up or none does.
-/
module

public import Row9.Defs
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.Basic

@[expose] public section
namespace Row9.Red

def Rel (o : Ordering) (p q : Two) : Prop :=
  match o with
  | .lt => Up p.1 q.1 ↔ Up p.2 q.2
  | .eq => ¬ BlueEq p q
  | .gt => Up q.1 p.1 ↔ Up q.2 p.2

instance (o : Ordering) (p q : Two) : Decidable (Rel o p q) := by
  cases o <;> unfold Rel <;> infer_instance

/-- the next label: same side, index one higher -/
def nx (p : Lab) : Lab := (p.1, p.2 + 1)

theorem up_iff (p q : Lab) : Up p q ↔ q = nx p :=
  ⟨fun h => Prod.ext h.1.symm h.2, fun h => by rw [h]; exact ⟨rfl, rfl⟩⟩

/-- where a base point can lie with respect to two base points `x < y` -/
def places : List (Ordering × Ordering) := [(.lt, .lt), (.eq, .lt), (.gt, .lt), (.gt, .eq), (.gt, .gt)]

/-- Step 1, first half: beside a used pair `p → nx p` every first-level point with the same side `t` has one `c`. -/
theorem lab_one : ∀ o ∈ places, ∀ (p z : Two) (c : Fin 3), z.2.1 = p.2.1 →
    Rel o.1 z p → Rel o.2 z (nx p.1, nx p.2) →
    Rel o.1 (z.1, (z.2.1, c)) p → Rel o.2 (z.1, (z.2.1, c)) (nx p.1, nx p.2) → z.2.2 = c := by
  decide +kernel

/-- What `Rel` says for two points with different first sides: the second labels do not go up. -/
def Sep (o : Ordering) (q l : Lab) : Prop :=
  match o with
  | .lt => ¬ Up q l
  | .eq => False
  | .gt => ¬ Up l q

instance (o : Ordering) (q l : Lab) : Decidable (Sep o q l) := by
  cases o <;> unfold Sep <;> infer_instance

theorem sep_of {o : Ordering} {s : Bool} {i j : Fin 3} {q l : Lab} (h : Rel o ((!s, i), q) ((s, j), l)) :
    Sep o q l := by
  have ne : (!s) ≠ s := by cases s <;> decide
  cases o with
  | lt => exact fun h2 => ne (h.mpr h2).1
  | eq => exact h (Or.inl ne)
  | gt => exact fun h2 => ne (h.mpr h2).1.symm

/-- Two used pairs over the same two base points with the same sides have different `c`. -/
theorem lab_ne {s t : Bool} {i k c d : Fin 3} (ne : i ≠ k) (h : Rel .lt ((s, i), (t, c)) (nx (s, k), nx (t, d))) :
    c ≠ d := by
  have cancel : ∀ i k : Fin 3, k + 1 = i + 1 → i = k := by decide
  rintro rfl
  exact ne (cancel _ _ (h.mpr ⟨rfl, rfl⟩).2)

/-- Step 3: two used pairs over the same two base points, with the same sides, exclude every point whose first side is
the other one and whose second side is the same. -/
theorem lab_two : ∀ (t : Bool) (c d e : Fin 3), c ≠ d → ∀ o ∈ places,
    Sep o.1 (t, e) (t, c) → Sep o.2 (t, e) (nx (t, c)) → Sep o.1 (t, e) (t, d) → Sep o.2 (t, e) (nx (t, d)) →
    False := by
  decide +kernel

/-- Step 4: two full fibres on one sheet: their three used pairs are not all on one side `t`. -/
theorem lab_three : ∀ (s t : Bool) (c : Fin 3 → Fin 3),
    (∀ i j, Rel .eq ((s, i), (t, c i)) ((s, j), (t, c j))) →
    (∀ i j, Rel .lt ((s, i), (t, c i)) (nx (s, j), nx (t, c j))) → False := by
  decide +kernel

/-- Step 4: beside two full fibres on one sheet, the points of the other sheet over one base point have the same second
label. -/
theorem lab_four : ∀ (s : Bool) (l : Fin 3 → Lab),
    (∀ i j, Rel .eq ((s, i), l i) ((s, j), l j)) → (∀ i j, Rel .lt ((s, i), l i) (nx (s, j), nx (l j))) →
    ∀ o ∈ places, ∀ q : Lab, (∀ j, Sep o.1 q (l j) ∧ Sep o.2 q (nx (l j))) →
    ∀ q' : Lab, (∀ j, Sep o.1 q' (l j) ∧ Sep o.2 q' (nx (l j))) → q = q' := by
  decide +kernel

/-- Two fibres with at least two members each fit together once ... -/
theorem fit_one : ∀ A B : Finset (Fin 3), 2 ≤ A.card → 2 ≤ B.card → ∃ i, i ∈ A ∧ i + 1 ∈ B := by decide +kernel

/-- ... and twice, if they have at least five members together. -/
theorem fit_two : ∀ A B : Finset (Fin 3), 5 ≤ A.card + B.card →
    ∃ i k, i ≠ k ∧ i ∈ A ∧ i + 1 ∈ B ∧ k ∈ A ∧ k + 1 ∈ B := by decide +kernel

theorem fit_three : ∀ A B : Finset (Fin 3), 6 ≤ A.card + B.card → ∀ i, i ∈ A ∧ i ∈ B := by decide +kernel

end Row9.Red
