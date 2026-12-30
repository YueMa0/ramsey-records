import R1213.Main

/-! Prints the graph of the proof, one line per vertex; character j of line i is 1 if i and j are
    adjacent (red) and 0 if they are not.
    usage: lake env lean --run Export.lean -/

open RamseyIncrement.R1213

-- What is printed is the adjacency relation of the graph in the theorem.
example (i j : Fin 1706) : graph.Adj i j ↔ red i j = true := graph_adj i j

def main : IO Unit := do
  for i in [:1706] do
    let mut s := ""
    for j in [:1706] do s := s.push (if red i j then '1' else '0')
    IO.println s
