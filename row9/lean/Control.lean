import Row9.Bounds

/-! Controls: the hypotheses are needed and the numbers are exact.
* Without thinning the lift of the drawing with 64 points has nine pairwise blue points.
* Without the condition on the thinned pairs the red bound is false: four base points without edges, all pairs thinned,
  have 11 = 4 + 7 pairwise red points.
* The independence numbers are attained; for a bound that is one smaller the search has the value `false`.
The controls of the blue side are the modules `Row9.Control<n>`. -/
open Row9 Finset

/-- four points without edges; the lift is thinned over every pair -/
def D4 : Drawing 4 where
  adj _ _ := false
  adj_symm _ _ := rfl
  adj_irrefl _ := rfl
  thin x y := x != y
  thin_symm _ _ := bne_comm

theorem D4_indepLe : D4.IndepLe 4 := fun X _ => (card_le_univ X).trans (by simp)

def red11 : Finset (Pt 4) := {(3, ((true, 2), (true, 2))), (3, ((true, 2), (true, 1))), (3, ((true, 2), (true, 0))), (3, ((true, 1), (false, 0))), (3, ((true, 0), (false, 0))), (2, ((false, 2), (false, 0))), (2, ((false, 0), (false, 1))), (1, ((false, 2), (false, 0))), (1, ((false, 0), (false, 1))), (0, ((false, 2), (false, 0))), (0, ((false, 0), (false, 1)))}

theorem thinFree_needed : ¬ (lift D4)ᶜ.CliqueFree (4 + 7) := fun h =>
  h red11 ((SimpleGraph.isNClique_iff _).mpr ⟨fun a ha b hb ne => (SimpleGraph.compl_adj _ a b).mpr
    ⟨ne, (by decide +kernel : ∀ a ∈ red11, ∀ b ∈ red11, ¬ (lift D4).Adj a b) a ha b hb⟩, by decide +kernel⟩)

theorem D4_not_thinFree : ¬ D4.ThinFree := fun h => h 0 1 2 rfl rfl rfl

/-- the drawing with 64 points, no pair thinned -/
def plain : Drawing 64 := { D64 with thin := fun _ _ => false, thin_symm := fun _ _ => rfl }

def blue9 : Finset (Pt 64) := {(8, ((false, 2), (false, 2))), (17, ((false, 2), (false, 1))), (19, ((false, 1), (false, 0))), (21, ((false, 0), (false, 2))), (22, ((false, 1), (false, 2))), (34, ((false, 2), (false, 0))), (36, ((false, 0), (false, 0))), (38, ((false, 0), (false, 1))), (39, ((false, 2), (false, 2)))}

/-- Without thinning the lift has nine pairwise blue points. -/
theorem thinning_needed : ¬ (lift plain).CliqueFree 9 := fun h =>
  h blue9 ((SimpleGraph.isNClique_iff _).mpr ⟨fun a ha b hb ne =>
    (by decide +kernel : ∀ a ∈ blue9, ∀ b ∈ blue9, a ≠ b → (lift plain).Adj a b) a ha b hb ne, by decide +kernel⟩)

/-! The independence numbers are attained. -/

theorem sharp35 : ¬ D35.IndepLe 7 := fun h =>
  absurd (h {0, 11, 15, 16, 20, 27, 32, 34} (by decide +kernel)) (by decide +kernel)
theorem sharp64 : ¬ D64.IndepLe 12 := fun h =>
  absurd (h {3, 10, 14, 18, 21, 22, 32, 33, 50, 55, 59, 60, 63} (by decide +kernel)) (by decide +kernel)
theorem sharp81 : ¬ D81.IndepLe 14 := fun h =>
  absurd (h {2, 6, 15, 16, 20, 26, 28, 32, 36, 48, 60, 61, 66, 70, 79} (by decide +kernel)) (by decide +kernel)
theorem sharp90 : ¬ D90.IndepLe 15 := fun h =>
  absurd (h {1, 2, 3, 16, 24, 27, 37, 40, 46, 54, 62, 69, 79, 82, 84, 85} (by decide +kernel)) (by decide +kernel)
theorem sharp99 : ¬ D99.IndepLe 16 := fun h =>
  absurd (h {2, 4, 12, 15, 23, 32, 35, 48, 49, 62, 67, 68, 76, 79, 87, 88, 98} (by decide +kernel)) (by decide +kernel)
theorem sharp108 : ¬ D108.IndepLe 17 := fun h =>
  absurd (h {3, 4, 12, 15, 23, 36, 42, 50, 54, 58, 66, 73, 79, 82, 92, 97, 101, 102} (by decide +kernel)) (by decide +kernel)
theorem sharp114 : ¬ D114.IndepLe 18 := fun h =>
  absurd (h {3, 14, 19, 22, 27, 35, 36, 46, 47, 51, 53, 63, 64, 72, 78, 79, 90, 105, 106} (by decide +kernel)) (by decide +kernel)
theorem sharp120 : ¬ D120.IndepLe 19 := fun h =>
  absurd (h {5, 8, 15, 16, 19, 20, 28, 30, 37, 55, 60, 62, 65, 79, 80, 81, 94, 104, 111, 118} (by decide +kernel)) (by decide +kernel)
theorem sharp128 : ¬ D128.IndepLe 20 := fun h =>
  absurd (h {2, 20, 21, 23, 33, 36, 41, 47, 48, 57, 58, 59, 72, 79, 88, 91, 96, 100, 112, 116, 127} (by decide +kernel)) (by decide +kernel)

/-! With a bound that is one smaller the search has the value `false`. -/

example : Plain.solve I35.ro (Plain.few 0) 36 0x7ffffffff 7 = false := by decide +kernel
example : Layer.search I64.L 12 I64.ls 0 0 = false := by decide +kernel
example : Layer.search I81.L 14 I81.ls 0 0 = false := by decide +kernel
example : Layer.search I90.L 15 I90.ls 0 0 = false := by decide +kernel
example : Layer.search I99.L 16 I99.ls 0 0 = false := by decide +kernel
example : Layer.search I108.L 17 I108.ls 0 0 = false := by decide +kernel
example : Layer.search I114.L 18 I114.ls 0 0 = false := by decide +kernel
example : Layer.search I120.L 19 I120.ls 0 0 = false := by decide +kernel
example : Layer.search I128.L 20 I128.ls 0 0 = false := by decide +kernel

#print axioms thinFree_needed
#print axioms thinning_needed
#print axioms sharp35
#print axioms sharp64
#print axioms sharp81
#print axioms sharp90
#print axioms sharp99
#print axioms sharp108
#print axioms sharp114
#print axioms sharp120
#print axioms sharp128
