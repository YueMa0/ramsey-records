import R1213.Main

/-! Prints the main theorems and the axioms they use, and restates the result in Mathlib's terms. -/

#check R1213.lower_bound_1707
#check RamseyIncrement.R1213.r1213_lower_bound
#check R1213.graph_1706

#print axioms R1213.lower_bound_1707
#print axioms RamseyIncrement.R1213.r1213_lower_bound
#print axioms R1213.graph_1706

example : ∃ G : SimpleGraph (Fin 1706), G.CliqueFree 12 ∧ Gᶜ.CliqueFree 13 :=
  R1213.lower_bound_1707
