/-
R(12,15) ≥ 1885.
-/
module

public import R1215.Checks
public import RamseyIncrement.RamseyNumber

@[expose] public section

/-!
# `R(12,15) ≥ 1885`

A red/blue colouring of `K₁₈₈₄` without a red clique of 12 vertices and without a blue clique of
15.  It consists of 1556 vertices of the Mathon graph `M(797)` and a core of 328 vertices: 14
constant red vertices, 90 copies of 40 vertices of `M(797)`, and 224 constant blue vertices, which
form a Cayley graph (`Block.lean`).  See `RamseyBlocks/Graph.lean` for the definition and
`RamseyBlocks/Projection.lean` and `RamseyBlocks/Core.lean` for the proof; the checks by the kernel
are in `Valid.lean`, `Block.lean` and `Checks.lean`.
-/

namespace R1215

open RamseyBlocks Data

/-- **`R(12,15) ≥ 1885`**, for the graph that `Export.lean` prints. -/
theorem graph_1884 : ∃ G : SimpleGraph (Fin 1884),
    (∀ i j, G.Adj i j ↔ data.red i j = true) ∧ G.CliqueFree 12 ∧ Gᶜ.CliqueFree 15 :=
  ⟨graph valid, fun _ _ ↦ Iff.rfl,
    checks.ramseyFree valid bound red_sets.exc blue_sets.exc⟩

/-- **`R(12,15) ≥ 1885`** in Mathlib's terms: a graph on 1884 vertices without a clique of 12
vertices and without an independent set of 15 vertices. -/
theorem lower_bound_1885 : ∃ G : SimpleGraph (Fin 1884), G.CliqueFree 12 ∧ Gᶜ.CliqueFree 15 :=
  let ⟨G, _, h⟩ := graph_1884
  ⟨G, h⟩

/-- **`R(12,15) ≥ 1885`.** -/
theorem ramsey_lower_bound : 1885 ≤ RamseyIncrement.ramseyNumber 12 15 :=
  RamseyIncrement.ramseyNumber_lower_bound lower_bound_1885

end R1215
