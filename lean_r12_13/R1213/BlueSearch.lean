/-
R(12,13) ≥ 1707: blue cliques of the core with a constant red vertex.
-/
module

public import R1213.Core

@[expose] public section

/-!
# Blue cliques with a constant red vertex

Such a clique has at most 12 vertices.  The search is split by the first constant red vertex of the
clique.
-/

namespace RamseyIncrement
namespace R1213

open Search

set_option Elab.async false

/-- The part of the search with the first constant red vertex in `[a, b)`. -/
abbrev BluePart (a b : ℕ) : Prop :=
  chunk 149 (nb false) (nb true) bt 12 full (cst true) a b = true

theorem blue_part_1 : BluePart 0 135 := by decide +kernel

theorem blue_part_2 : BluePart 135 140 := by decide +kernel

/-- A blue clique of the core with a constant red vertex has at most 12 vertices. -/
theorem blue_search {K : Finset ℕ} (hK : Clique 140 (adjP false) K)
    (h : ∃ j ∈ K, mem (cst true) j = true) : K.card ≤ 12 := by
  have g := core_good false
  have h₁ := chunk_sound g full_lt (cst_lt true) blue_part_1
    fun K _ _ ⟨i, _, _, hi⟩ ↦ absurd hi (Nat.not_lt_zero i)
  have h₂ := chunk_sound g full_lt (cst_lt true) blue_part_2 h₁
  obtain ⟨j, hj, hjc⟩ := h
  exact h₂ K hK (fun i hi ↦ mem_full (hK.lt i hi)) ⟨j, hj, hjc, hK.lt j hj⟩

end R1213
end RamseyIncrement
