/-
R(12,13) ≥ 1707: red cliques of the core with a constant blue vertex.
-/
module

public import R1213.Core

@[expose] public section

/-!
# Red cliques with a constant blue vertex

Such a clique has at most 11 vertices.  The search is split by the first constant blue vertex of the
clique, into ten parts of at most 80000 colouring steps each.  A `decide +kernel` keeps its cache
until it ends, so the parts need much less memory than one evaluation.
-/

namespace RamseyIncrement
namespace R1213

open Search

set_option Elab.async false

/-- The part of the search with the first constant blue vertex in `[a, b)`. -/
abbrev RedPart (a b : ℕ) : Prop :=
  chunk 149 (nb true) (nb false) bt 11 full (cst false) a b = true

theorem red_part_1 : RedPart 0 91 := by decide +kernel

theorem red_part_2 : RedPart 91 92 := by decide +kernel

theorem red_part_3 : RedPart 92 93 := by decide +kernel

theorem red_part_4 : RedPart 93 95 := by decide +kernel

theorem red_part_5 : RedPart 95 96 := by decide +kernel

theorem red_part_6 : RedPart 96 97 := by decide +kernel

theorem red_part_7 : RedPart 97 100 := by decide +kernel

theorem red_part_8 : RedPart 100 103 := by decide +kernel

theorem red_part_9 : RedPart 103 112 := by decide +kernel

theorem red_part_10 : RedPart 112 140 := by decide +kernel

/-- A red clique of the core with a constant blue vertex has at most 11 vertices. -/
theorem red_search {K : Finset ℕ} (hK : Clique 140 (adjP true) K)
    (h : ∃ j ∈ K, mem (cst false) j = true) : K.card ≤ 11 := by
  have g := core_good true
  have h₁ := chunk_sound g full_lt (cst_lt false) red_part_1
    fun K _ _ ⟨i, _, _, hi⟩ ↦ absurd hi (Nat.not_lt_zero i)
  have h₂ := chunk_sound g full_lt (cst_lt false) red_part_2 h₁
  have h₃ := chunk_sound g full_lt (cst_lt false) red_part_3 h₂
  have h₄ := chunk_sound g full_lt (cst_lt false) red_part_4 h₃
  have h₅ := chunk_sound g full_lt (cst_lt false) red_part_5 h₄
  have h₆ := chunk_sound g full_lt (cst_lt false) red_part_6 h₅
  have h₇ := chunk_sound g full_lt (cst_lt false) red_part_7 h₆
  have h₈ := chunk_sound g full_lt (cst_lt false) red_part_8 h₇
  have h₉ := chunk_sound g full_lt (cst_lt false) red_part_9 h₈
  have h₁₀ := chunk_sound g full_lt (cst_lt false) red_part_10 h₉
  obtain ⟨j, hj, hjc⟩ := h
  exact h₁₀ K hK (fun i hi ↦ mem_full (hK.lt i hi)) ⟨j, hj, hjc, hK.lt j hj⟩

end R1213
end RamseyIncrement
