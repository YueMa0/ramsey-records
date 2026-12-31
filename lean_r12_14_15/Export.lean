import R1214.Main
import R1215.Main

/-! Prints the graph of a proof, one line per vertex; character j of line i is 1 if i and j are
    adjacent (red) and 0 if they are not.
    usage: lake env lean --run Export.lean R1214    (or R1215) -/

-- What is printed is the adjacency relation of the graphs in the theorems.
example : ∃ G : SimpleGraph (Fin 1788), (∀ i j, G.Adj i j ↔ R1214.data.red i j = true) ∧
    G.CliqueFree 12 ∧ Gᶜ.CliqueFree 14 := R1214.graph_1788

example : ∃ G : SimpleGraph (Fin 1884), (∀ i j, G.Adj i j ↔ R1215.data.red i j = true) ∧
    G.CliqueFree 12 ∧ Gᶜ.CliqueFree 15 := R1215.graph_1884

def main (args : List String) : IO Unit := do
  let (n, data) ← match args with
    | ["R1214"] => pure (1788, R1214.data)
    | ["R1215"] => pure (1884, R1215.data)
    | _ => throw (.userError "usage: Export.lean R1214 or R1215")
  for i in [:n] do
    let mut s := ""
    for j in [:n] do s := s.push (if data.red i j then '1' else '0')
    IO.println s
