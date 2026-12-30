/-
R(12,13) ≥ 1707.
-/
module

public import R1213.Projection
public import RamseyIncrement.RamseyNumber

@[expose] public section

/-!
# `R(12,13) ≥ 1707`

`graph` (`Graph.lean`) is a red/blue colouring of `K₁₇₀₆`: the Mathon graph `M(797)` without 30
vertices, and 140 core vertices, each of which copies one of the 30 or is constant towards the rest
of the graph.  `Projection.lean` shows that it has no red `K₁₂` and no blue `K₁₃`, using that
`M(797)` is an `(11,11)`-colouring and finite checks on the core that the kernel evaluates.
-/

/-- **`R(12,13) ≥ 1707`**, for the graph that `Export.lean` prints. -/
theorem R1213.graph_1706 : ∃ G : SimpleGraph (Fin 1706),
    (∀ i j, G.Adj i j ↔ RamseyIncrement.R1213.red i j = true) ∧
      G.CliqueFree 12 ∧ Gᶜ.CliqueFree 13 :=
  ⟨RamseyIncrement.R1213.graph, RamseyIncrement.R1213.graph_adj,
    RamseyIncrement.R1213.graph_isRamseyFree⟩

/-- **`R(12,13) ≥ 1707`** in Mathlib's terms: a graph on 1706 vertices without a clique of 12
vertices and without an independent set of 13 vertices. -/
theorem R1213.lower_bound_1707 :
    ∃ G : SimpleGraph (Fin 1706), G.CliqueFree 12 ∧ Gᶜ.CliqueFree 13 :=
  ⟨RamseyIncrement.R1213.graph, RamseyIncrement.R1213.graph_isRamseyFree⟩

/-- **`R(12,13) ≥ 1707`.** -/
theorem RamseyIncrement.R1213.r1213_lower_bound :
    1707 ≤ RamseyIncrement.ramseyNumber 12 13 :=
  RamseyIncrement.ramseyNumber_lower_bound
    ⟨RamseyIncrement.R1213.graph, RamseyIncrement.R1213.graph_isRamseyFree⟩
