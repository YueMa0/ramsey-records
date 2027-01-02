/-
Cliques of the core for which the projection bound is not enough.
-/
module

public import RamseyBlocks.Core
public import RamseyBlocks.Induced

@[expose] public section

/-!
# Exceptions

For a few cliques `K` of the core, the recursion of `Covers.lean` does not give the bound.  Each of
them contains one of a few small sets `L`, and for these sets we search the whole graph: if the
common neighbours of `L` contain no clique with `t + 2` vertices, then every clique of the graph
that contains `L` has at most `|L| + t + 1` vertices (`ExactChecks.exact`).
-/

namespace RamseyBlocks

open Search SimpleGraph

namespace Data

variable (D : Data)

/-- The red edges between the vertices of `M(797)`, with their numbers, and the core vertices; the
core vertex with position `i` has the number `1596 + i`. -/
def wholeB (x y : ℕ) : Bool :=
  if x < 1596 then
    if y < 1596 then mathonB x y else typeB (D.typ (y - 1596)) x
  else if y < 1596 then typeB (D.typ (x - 1596)) y
  else (D.row (x - 1596)).testBit (y - 1596)

/-- Joined in colour `c`. -/
def joinB (c : Bool) (x y : ℕ) : Bool := x != y && D.wholeB x y == c

/-- What the kernel checks for a list `L` of core vertices: `I` contains the common neighbours of
`L` in colour `c`, and they contain no clique with `t + 2` vertices. -/
structure ExactChecks (c : Bool) (s : ℕ) (L : List ℕ) (I : Induced) (t : ℕ) : Prop
    extends I.Checks (D.joinB c) where
  list_lt : ∀ w ∈ L, w < D.n
  hood_lt : ∀ i < I.m, I.hood i < 1596 + D.n
  hood_spec : ∀ x < 1596 + D.n, (x < 1596 → D.sigma.testBit x = false) →
    (∀ w ∈ L, D.joinB c (1596 + w) x = true) → ∃ i < I.m, I.hood i = x
  rows : Rows (I.rowTest t 0 I.m) 0 I.m
  size : L.length + t + 1 ≤ s

/-- The bound `Exact` holds for all cliques of colour `c` that contain `L`. -/
structure ExactOn (c : Bool) (s : ℕ) (L : List ℕ) : Prop where
  list_lt : ∀ w ∈ L, w < D.n
  exact : ∀ K, Clique D.n (D.adj c) K → (∀ w ∈ L, w ∈ K) → (∀ i ∈ K, D.typ i ≠ const !c) →
    D.Exact c s K

/-- The same for all lists in a list. -/
def ExactSets (c : Bool) (s : ℕ) (Ls : List (List ℕ)) : Prop := ∀ L ∈ Ls, D.ExactOn c s L

/-- The test whether `W` contains one of the lists. -/
def exceptions (Ls : List (List ℕ)) (_ W _ : ℕ) : Bool := Ls.any fun L ↦ L.all fun w ↦ mem W w

variable {D}

theorem ExactSets.nil {c : Bool} {s : ℕ} : D.ExactSets c s [] := fun _ h ↦ absurd h List.not_mem_nil

theorem ExactSets.cons {c : Bool} {s : ℕ} {L : List ℕ} {Ls : List (List ℕ)} (h : D.ExactOn c s L)
    (hs : D.ExactSets c s Ls) : D.ExactSets c s (L :: Ls) := fun L' h' ↦ by
  rcases List.mem_cons.1 h' with rfl | h'
  · exact h
  · exact hs L' h'

theorem ExactSets.exc {c : Bool} {s : ℕ} {Ls : List (List ℕ)} (h : D.ExactSets c s Ls) :
    D.Exc c s (exceptions Ls) := by
  intro U W Q hW K hK hsup hc
  obtain ⟨L, hL, hall⟩ := List.any_eq_true.1 hW
  have h1 := h L hL
  exact h1.exact K hK (fun w hw ↦ hsup w (h1.list_lt w hw) (List.all_eq_true.1 hall w hw)) hc

theorem joinB_irrefl (c : Bool) (x : ℕ) : D.joinB c x x = false := by simp [joinB]

theorem joinB_symm (V : D.Valid) (c : Bool) {x y : ℕ} (hx : x < 1596 + D.n) (hy : y < 1596 + D.n) :
    D.joinB c x y = D.joinB c y x := by
  have h1 : D.wholeB x y = D.wholeB y x := by
    by_cases h1 : x < 1596 <;> by_cases h2 : y < 1596 <;> simp only [wholeB, h1, h2, ↓reduceIte]
    · exact mathonB_symm h1 h2
    · exact V.row_comm (by omega) (by omega)
  rw [joinB, joinB, h1, bne_comm]

/-- A core vertex that is not constant in the other colour is joined to `A` like its type. -/
theorem Valid.typeB_eq (V : D.Valid) {c : Bool} {K : Finset ℕ} (hK : Clique D.n (D.adj c) K)
    (hc : ∀ i ∈ K, D.typ i ≠ const !c) {A : Finset ℕ}
    (hjoin : ∀ i ∈ K, D.typ i < 1596 → ∀ x ∈ A, mathonB (D.typ i) x = c) {i x : ℕ} (hi : i ∈ K)
    (hx : x ∈ A) : typeB (D.typ i) x = c := by
  by_cases ht : D.typ i < 1596
  · rw [typeB_copy ht]
    exact hjoin i hi ht x hx
  have hin := hK.lt i hi
  have h1 : D.typ i = 1596 ∨ D.typ i = 1597 := by
    by_cases ha : i < D.a
    · exact Or.inl (V.typ_red i ha)
    by_cases hb : i < D.b
    · exact absurd (V.typ_copy i hb (by omega)).1 ht
    · exact Or.inr (V.typ_blue i hin (by omega))
  have h2 := hc i hi
  have h3 : D.typ i = const c := by
    cases c <;> simp only [const, Bool.not_true, Bool.not_false] at h2 ⊢ <;> omega
  rw [h3, typeB_const]

/-- **The bound for all cliques that contain `L`.** -/
theorem ExactChecks.exact {c : Bool} {s : ℕ} {L : List ℕ} {I : Induced} {t : ℕ}
    (C : D.ExactChecks c s L I t) (V : D.Valid) : D.ExactOn c s L where
  list_lt := C.list_lt
  exact K hK hLK hc A hA hjoin hsigma := by
    classical
    have htype := fun {i x : ℕ} (hi : i ∈ K) (hx : x ∈ A) ↦ V.typeB_eq hK hc hjoin hi hx
    -- the colours between the vertices of `K` and `A`
    have hKK : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → D.joinB c (1596 + i) (1596 + j) = true := by
      intro i hi j hj hij
      have h1 := (adjB_iff.1 (hK.adj i hi j hj hij)).2
      rw [joinB, wholeB, ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left,
        Nat.add_sub_cancel_left, h1, beq_self_eq_true, Bool.and_true, bne_iff_ne]
      omega
    have hKA : ∀ i ∈ K, ∀ x ∈ A, D.joinB c (1596 + i) x = true := by
      intro i hi x hx
      have h1 := hA.lt x hx
      rw [joinB, wholeB, ite_eq_right (by omega), ite_eq_left h1, Nat.add_sub_cancel_left,
        htype hi hx, beq_self_eq_true, Bool.and_true, bne_iff_ne]
      omega
    have hAK : ∀ x ∈ A, ∀ i ∈ K, D.joinB c x (1596 + i) = true := by
      intro x hx i hi
      have h1 := hA.lt x hx
      have h2 := hK.lt i hi
      rw [joinB_symm V c (by omega) (by omega)]
      exact hKA i hi x hx
    have hAA : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → D.joinB c x y = true := by
      intro x hx y hy hxy
      rw [joinB, wholeB, ite_eq_left (hA.lt x hx), ite_eq_left (hA.lt y hy),
        (hA.adj x hx y hy hxy).2, beq_self_eq_true, Bool.and_true, bne_iff_ne]
      exact hxy
    -- the vertices of `K` outside `L`, and `A`, are common neighbours of `L`
    obtain ⟨M, hM⟩ : ∃ M : Finset ℕ, M = (K \ L.toFinset).image (1596 + ·) ∪ A := ⟨_, rfl⟩
    have memM : ∀ x ∈ M, (∃ i ∈ K, i ∉ L ∧ x = 1596 + i) ∨ x ∈ A := by
      intro x hx
      rw [hM, Finset.mem_union, Finset.mem_image] at hx
      rcases hx with ⟨i, hi, rfl⟩ | hx
      · rw [Finset.mem_sdiff, List.mem_toFinset] at hi
        exact Or.inl ⟨i, hi.1, hi.2, rfl⟩
      · exact Or.inr hx
    have h1 : M.card ≤ t + 1 := by
      refine C.card_le (joinB_irrefl c)
        (fun i hi j hj ↦ joinB_symm V c (C.hood_lt i hi) (C.hood_lt j hj))
        (Done.of_rows (C.good (joinB_irrefl c) fun i hi j hj ↦
          joinB_symm V c (C.hood_lt i hi) (C.hood_lt j hj)) Induced.row_lt C.rows)
        (fun x hx ↦ ?_) fun x hx y hy hxy ↦ ?_
      · rcases memM x hx with ⟨i, hi, hiL, rfl⟩ | hx
        · refine C.hood_spec _ (by have := hK.lt i hi; omega) (fun h ↦ by omega) fun w hw ↦ ?_
          exact hKK w (hLK w hw) i hi fun e ↦ hiL (e ▸ hw)
        · have h2 := hA.lt x hx
          exact C.hood_spec x (by omega) (fun _ ↦ hsigma x hx) fun w hw ↦ hKA w (hLK w hw) x hx
      · rcases memM x hx with ⟨i, hi, -, rfl⟩ | hx <;> rcases memM y hy with ⟨j, hj, -, rfl⟩ | hy
        · exact hKK i hi j hj fun e ↦ hxy (by rw [e])
        · exact hKA i hi y hy
        · exact hAK x hx j hj
        · exact hAA x hx y hy hxy
    -- the number of vertices
    have h2 : M.card = (K \ L.toFinset).card + A.card := by
      rw [hM, Finset.card_union_of_disjoint,
        Finset.card_image_of_injective _ (add_right_injective _)]
      rw [Finset.disjoint_left]
      intro x hx hxA
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      have := hA.lt _ hxA
      omega
    have h3 := Finset.card_le_card_sdiff_add_card (s := K) (t := L.toFinset)
    have h4 := List.toFinset_card_le L
    have h5 := C.size
    omega

end Data
end RamseyBlocks
