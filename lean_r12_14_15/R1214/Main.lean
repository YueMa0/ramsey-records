/-
R(12,14) ≥ 1789.
-/
module

public import R1214.Checks
public import RamseyIncrement.RamseyNumber

@[expose] public section

/-!
# `R(12,14) ≥ 1789`

A red/blue colouring of `K₁₇₈₈` without a red clique of 12 vertices and without a blue clique of
14.  It consists of 1554 vertices of the Mathon graph `M(797)` and a core of 234 vertices: 13
constant red vertices, 94 copies of 42 vertices of `M(797)`, and 127 constant blue vertices, which
form a Cayley graph (`Block.lean`).  See `RamseyBlocks/Graph.lean` for the definition, and
`RamseyBlocks/Projection.lean`, `RamseyBlocks/Core.lean` and `RamseyBlocks/Exact.lean` for the
proof; the checks by the kernel are in `Valid.lean`, `Exact.lean`, `Block.lean` and
`Checks.lean`.
-/

namespace R1214

open RamseyBlocks Data

/-- **`R(12,14) ≥ 1789`**, for the graph that `Export.lean` prints. -/
theorem graph_1788 : ∃ G : SimpleGraph (Fin 1788),
    (∀ i j, G.Adj i j ↔ data.red i j = true) ∧ G.CliqueFree 12 ∧ Gᶜ.CliqueFree 14 :=
  ⟨graph valid, fun _ _ ↦ Iff.rfl, checks.ramseyFree valid bound red_sets.exc blue_sets.exc⟩

/-- **`R(12,14) ≥ 1789`** in Mathlib's terms: a graph on 1788 vertices without a clique of 12
vertices and without an independent set of 14 vertices. -/
theorem lower_bound_1789 : ∃ G : SimpleGraph (Fin 1788), G.CliqueFree 12 ∧ Gᶜ.CliqueFree 14 :=
  let ⟨G, _, h⟩ := graph_1788
  ⟨G, h⟩

/-- **`R(12,14) ≥ 1789`.** -/
theorem ramsey_lower_bound : 1789 ≤ RamseyIncrement.ramseyNumber 12 14 :=
  RamseyIncrement.ramseyNumber_lower_bound lower_bound_1789

end R1214
