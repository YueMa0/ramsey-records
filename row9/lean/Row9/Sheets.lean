/-
Counting over fibres.  `fibres` is J. A. Liu's "+3" step for one sheet: if the fibres over two different points never
fit together (`v ≠ u + ρ`), then at most one fibre has two members, or one fibre is full and there is no other point.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fin.Basic
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Abel

@[expose] public section
namespace Row9.Count

open Finset

theorem sum_small {α : Type*} [DecidableEq α] (A : Finset α) (f : α → ℕ)
    (h1 : ∀ a ∈ A, 1 ≤ f a) (h3 : ∀ a ∈ A, f a ≤ 3)
    (h : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → f a + f b ≤ 3) :
    ∑ a ∈ A, f a ≤ A.card + 1 ∨ (A.card = 1 ∧ ∑ a ∈ A, f a = 3) := by
  by_cases hA : ∃ a ∈ A, 2 ≤ f a
  · obtain ⟨a, ha, h2⟩ := hA
    have e : ∑ b ∈ A, f b = f a + ∑ b ∈ A.erase a, f b := (add_sum_erase A f ha).symm
    have le : ∑ b ∈ A.erase a, f b ≤ (A.erase a).card := by
      rw [card_eq_sum_ones]
      refine sum_le_sum fun b hb => ?_
      have := h a ha b (mem_of_mem_erase hb) (ne_of_mem_erase hb).symm
      omega
    have c : (A.erase a).card + 1 = A.card := card_erase_add_one ha
    have := h3 a ha
    rcases Nat.eq_zero_or_pos (A.erase a).card with h0 | h0
    · by_cases h4 : f a = 3
      · right; omega
      · left; omega
    · obtain ⟨b, hb⟩ := card_pos.mp h0
      have := h a ha b (mem_of_mem_erase hb) (ne_of_mem_erase hb).symm
      have := h1 b (mem_of_mem_erase hb)
      left; omega
  · push Not at hA
    left
    calc ∑ a ∈ A, f a ≤ ∑ a ∈ A, 1 := sum_le_sum fun a ha => by have := hA a ha; omega
      _ ≤ A.card + 1 := by rw [← card_eq_sum_ones]; omega

/-- At most two fibres with two or more members: the sum is at most `|A| + 2`, or two fibres have together at least
five members and every other fibre has one. -/
theorem sum_two {α : Type*} [DecidableEq α] (A : Finset α) (f : α → ℕ) (h3 : ∀ a ∈ A, f a ≤ 3)
    (h : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a ≠ b → a ≠ c → b ≠ c → 2 ≤ f a → 2 ≤ f b → 2 ≤ f c → False) :
    ∑ a ∈ A, f a ≤ A.card + 2 ∨
      ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ 5 ≤ f a + f b ∧ ∑ a ∈ A, f a + 2 ≤ A.card + (f a + f b) := by
  by_cases hA : ∃ a ∈ A, 2 ≤ f a
  · obtain ⟨a, ha, h2⟩ := hA
    have e : f a + ∑ b ∈ A.erase a, f b = ∑ b ∈ A, f b := add_sum_erase A f ha
    have c : (A.erase a).card + 1 = A.card := card_erase_add_one ha
    have := h3 a ha
    by_cases hB : ∃ b ∈ A.erase a, 2 ≤ f b
    · obtain ⟨b, hb, h4⟩ := hB
      have e' : f b + ∑ c ∈ (A.erase a).erase b, f c = ∑ c ∈ A.erase a, f c := add_sum_erase _ f hb
      have c' : ((A.erase a).erase b).card + 1 = (A.erase a).card := card_erase_add_one hb
      have le : ∑ c ∈ (A.erase a).erase b, f c ≤ ((A.erase a).erase b).card := by
        rw [card_eq_sum_ones]
        refine sum_le_sum fun d hd => ?_
        by_contra h5
        have hd' := mem_of_mem_erase hd
        exact h a ha b (mem_of_mem_erase hb) d (mem_of_mem_erase hd') (ne_of_mem_erase hb).symm
          (ne_of_mem_erase hd').symm (ne_of_mem_erase hd).symm h2 h4 (by omega)
      by_cases h6 : 5 ≤ f a + f b
      · exact Or.inr ⟨a, ha, b, mem_of_mem_erase hb, (ne_of_mem_erase hb).symm, h6, by omega⟩
      · left; omega
    · push Not at hB
      have le : ∑ b ∈ A.erase a, f b ≤ (A.erase a).card := by
        rw [card_eq_sum_ones]
        exact sum_le_sum fun b hb => by have := hB b hb; omega
      left; omega
  · push Not at hA
    left
    calc ∑ a ∈ A, f a ≤ ∑ a ∈ A, 1 := sum_le_sum fun a ha => by have := hA a ha; omega
      _ ≤ A.card + 2 := by rw [← card_eq_sum_ones]; omega

theorem add_cancel3 : ∀ a b c : Fin 3, a + c = b + c → a = b := by decide

/-- the members of the fibre over `a` -/
def fib {α : Type*} [DecidableEq α] (S : Finset (α × Fin 3)) (a : α) : Finset (Fin 3) :=
  univ.filter fun c => (a, c) ∈ S

section
variable {α : Type*} [DecidableEq α] (S : Finset (α × Fin 3))

theorem mem_fib {S : Finset (α × Fin 3)} {a : α} {c : Fin 3} : c ∈ fib S a ↔ (a, c) ∈ S := by simp [fib]

theorem fib_le (a : α) : (fib S a).card ≤ 3 := card_le_univ _

theorem card_fib : S.card = ∑ a ∈ S.image Prod.fst, (fib S a).card := by
  rw [card_eq_sum_card_image Prod.fst S]
  refine sum_congr rfl fun a _ => ?_
  refine card_bij' (fun u _ => u.2) (fun c _ => (a, c)) ?_ ?_ ?_ ?_
  · intro u hu
    obtain ⟨hu, e⟩ := mem_filter.mp hu
    exact mem_fib.mpr (e ▸ hu)
  · intro c hc
    exact mem_filter.mpr ⟨mem_fib.mp hc, rfl⟩
  · intro u hu
    exact Prod.ext (mem_filter.mp hu).2.symm rfl
  · intro c _; rfl

theorem fib_pos {a : α} (ha : a ∈ S.image Prod.fst) : 1 ≤ (fib S a).card := by
  obtain ⟨u, hu, rfl⟩ := mem_image.mp ha
  exact card_pos.mpr ⟨u.2, mem_fib.mpr hu⟩

/-- one sheet -/
theorem fibres (ρ : α → α → Fin 3) (h : ∀ u ∈ S, ∀ v ∈ S, u.1 ≠ v.1 → v.2 ≠ u.2 + ρ u.1 v.1) :
    S.card ≤ (S.image Prod.fst).card + 1 ∨ ((S.image Prod.fst).card = 1 ∧ S.card = 3) := by
  have key := sum_small (S.image Prod.fst) (fun a => (fib S a).card) (fun a ha => fib_pos S ha)
    (fun a _ => fib_le S a) (by
      intro a _ b _ ne
      have hc : ((fib S a).image (· + ρ a b)).card = (fib S a).card :=
        card_image_of_injective _ fun c d e => add_cancel3 c d _ e
      change (fib S a).card + (fib S b).card ≤ 3
      rw [← hc, ← card_union_of_disjoint]
      · exact card_le_univ _
      · rw [disjoint_left]
        intro c hc1 hc2
        obtain ⟨d, hd, e⟩ := mem_image.mp hc1
        exact h (a, d) (mem_fib.mp hd) (b, c) (mem_fib.mp hc2) ne e.symm)
  rw [← card_fib] at key
  exact key

end
end Row9.Count
