import RamseyRecords.Main

/-! Prints the two theorems and the axioms they use, and restates them without the names of this library. -/

#check RamseyRecords.r8_10
#check RamseyRecords.r8_19
#print axioms RamseyRecords.r8_10
#print axioms RamseyRecords.r8_19

example : ∃ G : SimpleGraph (Fin 348), G.CliqueFree 8 ∧ Gᶜ.CliqueFree 10 :=
  let ⟨G,_,h⟩ := RamseyRecords.r8_10; ⟨G,h⟩
example : ∃ G : SimpleGraph (Fin 1452), G.CliqueFree 8 ∧ Gᶜ.CliqueFree 19 :=
  let ⟨G,_,h⟩ := RamseyRecords.r8_19; ⟨G,h⟩
