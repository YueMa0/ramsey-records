/- The parts of the search tree are correct (for every leaf, what is asked for follows from the forced graph of its word)
and have a leaf for every word of the table.  This is checked once, without any drawing. -/
module

public import Row9.Static
public import Row9.Plan
public import Row9.WordTable

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 4000

@[expose] public section
namespace Row9.Blue

noncomputable def memb (w : ℕ) (L : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun v _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq w v)) L

theorem memb_eq {w : ℕ} : ∀ {L : List ℕ}, memb w L = true → w ∈ L := by
  intro L
  induction L with
  | nil => intro h; exact absurd h (by simp [memb])
  | cons v L ih =>
    intro h
    change Bool.rec (motive := fun _ => Bool) (memb w L) true (Nat.beq w v) = true at h
    cases h1 : Nat.beq w v with
    | true => rw [Nat.eq_of_beq_eq_true h1]; exact List.mem_cons_self
    | false => rw [h1] at h; exact List.mem_cons_of_mem _ (ih h)

noncomputable def allL {α : Type} (P : α → Bool) (l : List α) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun c _ ih => Bool.rec (motive := fun _ => Bool) false ih (P c)) l

theorem allL_eq {α : Type} {P : α → Bool} : ∀ {l : List α}, allL P l = true → ∀ c ∈ l, P c = true := by
  intro l
  induction l with
  | nil => intro _ j h; simp at h
  | cons i l ih =>
    intro h j hj
    obtain ⟨h1, h2⟩ := and_true_of (a := P i) (b := allL P l) h
    rcases List.mem_cons.mp hj with e | e
    · rw [e]; exact h1
    · exact ih h2 j e

/-- the words of the leaves of several trees -/
noncomputable def wordsOf (l : List Tree) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) [] (fun T _ ih => leafWords T ih) l

theorem wordsOf_mem {w : ℕ} : ∀ {l : List Tree}, w ∈ wordsOf l → ∃ T ∈ l, ∃ t r, Mem w t r T := by
  intro l
  induction l with
  | nil => intro h; exact absurd h (by simp [wordsOf])
  | cons T l ih =>
    intro h
    rcases leafWords_mem w T (wordsOf l) h with h | h
    · obtain ⟨T', h1, h2⟩ := ih h
      exact ⟨T', List.mem_cons_of_mem _ h1, h2⟩
    · exact ⟨T, List.mem_cons_self, h⟩

theorem parts_stat_all : allL (fun T => stat T [] 0) parts = true := by decide +kernel

theorem parts_stat : ∀ T ∈ parts, stat T [] 0 = true := allL_eq parts_stat_all

theorem parts_all : allT (fun w => memb w (wordsOf parts)) wordTree = true := by decide +kernel

theorem parts_words {w : ℕ} (h : InT w wordTree) : ∃ T ∈ parts, ∃ t r, Mem w t r T := wordsOf_mem (memb_eq (allT_eq parts_all h))

end Row9.Blue
