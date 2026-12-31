import R1214.Main
import R1215.Main

/-! Prints the main theorems and the axioms they use, and restates the results in the terms of
Mathlib. -/

#check R1214.lower_bound_1789
#check R1214.ramsey_lower_bound
#check R1214.graph_1788
#check R1215.lower_bound_1885
#check R1215.ramsey_lower_bound
#check R1215.graph_1884

#print axioms R1214.lower_bound_1789
#print axioms R1214.ramsey_lower_bound
#print axioms R1214.graph_1788
#print axioms R1215.lower_bound_1885
#print axioms R1215.ramsey_lower_bound
#print axioms R1215.graph_1884

example : ∃ G : SimpleGraph (Fin 1788), G.CliqueFree 12 ∧ Gᶜ.CliqueFree 14 :=
  R1214.lower_bound_1789

example : ∃ G : SimpleGraph (Fin 1884), G.CliqueFree 12 ∧ Gᶜ.CliqueFree 15 :=
  R1215.lower_bound_1885
