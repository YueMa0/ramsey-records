import RamseyRecords.Main

/-! Prints the colouring of a theorem, one line per vertex, 1 = red and 0 = blue.
    usage: lake env lean --run Export.lean 348      or      lake env lean --run Export.lean 1452 -/

open RamseyRecords

def lines {V : Type} [LinearOrder V] {n : ℕ} (H : Paint V) (f : V → Kind) (vertex : Fin n → V × Pos) : IO Unit := do
  let v := Array.ofFn vertex
  for x in v do
    let mut s := ""
    for y in v do
      s := s.push (if expand H f x y then '1' else '0')
    IO.println s

def main (args : List String) : IO Unit :=
  match args with
  | ["348"] => lines seed48 (fun v => kind48 v.val) vertex348
  | ["1452"] => lines seed204 (fun v => kind204 v.val) vertex1452
  | _ => throw (IO.userError "usage: Export.lean 348 | 1452")
