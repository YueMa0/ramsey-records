/-
The projection of cliques to `M(797)`.
-/
module

public import RamseyBlocks.Graph
public import RamseyBlocks.Covers

@[expose] public section

/-!
# From cliques of the core to cliques of the graph

Let `Q` be a clique of colour `c` in the graph, `K` its part in the core and `A` the other part, a
clique of `M(797)`.  We want `|Q| ≤ 10 + m`.

* If `K` contains a vertex that is constant in the other colour, then `A` is empty, and the bound is
  a statement about the core (`hA` in the theorem below).
* Otherwise there are two ways to bound `|A| + |K|` (`hB`).
  1. An *item* of colour `c` is a vertex that is constant in colour `c`, or a pair of copies, joined
     in colour `c`, whose types are equal or not joined in colour `c` in `M(797)`.  If `S ⊆ K`
     contains no item, then the types of the vertices of `S` are distinct, and they form a clique of
     `M(797)` together with `A`.  So `|A| + |S| ≤ 10`, and it is enough that `|K| ≤ |S| + m`.
  2. The bound `|A| + |K| ≤ 10 + m` is known for every clique `A` of `M(797)` that is joined to the
     types of the copies in `K`.
-/

namespace RamseyBlocks

open Search SimpleGraph

namespace Data

variable (D : Data)

/-- The core vertices with positions `i` and `j` are joined in colour `c`. -/
def adjB (c : Bool) (i j : ℕ) : Bool := i != j && (D.row i).testBit j == c

/-- Joined in colour `c`, as a relation. -/
def adj (c : Bool) (i j : ℕ) : Prop := D.adjB c i j = true

/-- Items of colour `c`. -/
def itemB (c : Bool) (i j : ℕ) : Bool :=
  bif i == j then D.typ i == const c
  else decide (D.typ i < 1596) && decide (D.typ j < 1596) && D.adjB c i j &&
    !(D.typ i != D.typ j && mathonB (D.typ i) (D.typ j) == c)

/-- Items of colour `c`, as a relation on the core vertices. -/
def item (c : Bool) (i j : ℕ) : Prop := i < D.n ∧ j < D.n ∧ D.itemB c i j = true

/-- Every clique `A` of `M(797)` that is joined to the types of the copies in `K` has at most
`s - |K|` vertices. -/
def Exact (c : Bool) (s : ℕ) (K : Finset ℕ) : Prop :=
  ∀ A : Finset ℕ, Clique 1596 (mAdj c) A →
    (∀ i ∈ K, D.typ i < 1596 → ∀ x ∈ A, mathonB (D.typ i) x = c) →
    (∀ x ∈ A, D.sigma.testBit x = false) → A.card + K.card ≤ s

variable {D}

theorem adjB_iff {c : Bool} {i j : ℕ} : D.adj c i j ↔ i ≠ j ∧ (D.row i).testBit j = c := by
  rw [adj, adjB, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]

theorem Valid.adj_symm (h : D.Valid) {c : Bool} {i j : ℕ} (hi : i < D.n) (hj : j < D.n)
    (e : D.adj c i j) : D.adj c j i := by
  rw [adjB_iff] at e ⊢
  exact ⟨e.1.symm, (h.row_comm hj hi).trans e.2⟩

theorem itemB_self (c : Bool) (i : ℕ) : D.itemB c i i = (D.typ i == const c) := by simp [itemB]

theorem itemB_ne (c : Bool) {i j : ℕ} (hij : i ≠ j) : D.itemB c i j =
    (decide (D.typ i < 1596) && decide (D.typ j < 1596) && D.adjB c i j &&
      !(D.typ i != D.typ j && mathonB (D.typ i) (D.typ j) == c)) := by simp [itemB, hij]

theorem Valid.item_symm (h : D.Valid) (c : Bool) (i j : ℕ) (e : D.item c i j) : D.item c j i := by
  obtain ⟨hi, hj, e⟩ := e
  refine ⟨hj, hi, ?_⟩
  by_cases hij : i = j
  · subst hij
    exact e
  rw [itemB_ne c hij] at e
  rw [itemB_ne c (Ne.symm hij)]
  simp only [Bool.and_eq_true, decide_eq_true_eq] at e ⊢
  rw [bne_comm, mathonB_symm e.1.1.2 e.1.1.1]
  exact ⟨⟨⟨e.1.1.2, e.1.1.1⟩, h.adj_symm hi hj e.1.2⟩, e.2⟩

theorem typeB_const (c : Bool) (k : ℕ) : typeB (const c) k = c := by cases c <;> rfl

theorem typeB_copy {t : ℕ} (ht : t < 1596) (k : ℕ) : typeB t k = mathonB t k := ite_eq_left ht

/-- **No clique of colour `c` with `11 + m` vertices.** -/
theorem colG_cliqueFree (h : D.Valid) (c : Bool) {m : ℕ}
    (hA : ∀ K, Clique D.n (D.adj c) K → (∃ j ∈ K, D.typ j = const !c) → K.card ≤ 10 + m)
    (hB : ∀ K, Clique D.n (D.adj c) K → (∀ j ∈ K, D.typ j ≠ const !c) →
      (∃ S ⊆ K, K.card ≤ S.card + m ∧ ∀ i ∈ S, ∀ j ∈ S, ¬D.item c i j) ∨ D.Exact c (10 + m) K) :
    (colG c (graph h)).CliqueFree (11 + m) := by
  classical
  intro Q hQ
  have hadj : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → ((graph h).Adj x y ↔ c = true) := fun x hx y hy hxy ↦
    ((colG_adj c (graph h) x y).1 (hQ.isClique hx hy hxy)).2
  -- the parts of `Q` outside the core and in the core
  obtain ⟨Qo, hQo⟩ : ∃ Qo : Finset (Fin (D.out + D.n)), Qo = Q.filter (fun x ↦ x.val < D.out) :=
    ⟨_, rfl⟩
  obtain ⟨Qc, hQc⟩ : ∃ Qc : Finset (Fin (D.out + D.n)), Qc = Q.filter (fun x ↦ ¬x.val < D.out) :=
    ⟨_, rfl⟩
  have memQo : ∀ x, x ∈ Qo ↔ x ∈ Q ∧ x.val < D.out := fun x ↦ by rw [hQo, Finset.mem_filter]
  have memQc : ∀ x, x ∈ Qc ↔ x ∈ Q ∧ ¬x.val < D.out := fun x ↦ by rw [hQc, Finset.mem_filter]
  have hsplit : Qo.card + Qc.card = 11 + m := by
    rw [hQo, hQc, Finset.card_filter_add_card_filter_not, hQ.card_eq]
  -- the numbers `A` of the vertices outside the core and the positions `K` of the others
  obtain ⟨A, hA'⟩ : ∃ A : Finset ℕ, A = Qo.image fun x ↦ D.num x.val := ⟨_, rfl⟩
  obtain ⟨K, hK'⟩ : ∃ K : Finset ℕ, K = Qc.image cpos := ⟨_, rfl⟩
  have memA : ∀ a ∈ A, ∃ y ∈ Q, y.val < D.out ∧ D.num y.val = a := fun a ha ↦ by
    rw [hA', Finset.mem_image] at ha
    obtain ⟨y, hy, hya⟩ := ha
    exact ⟨y, ((memQo y).1 hy).1, ((memQo y).1 hy).2, hya⟩
  have memK : ∀ j ∈ K, ∃ x ∈ Q, ¬x.val < D.out ∧ cpos x = j := fun j hj ↦ by
    rw [hK', Finset.mem_image] at hj
    obtain ⟨x, hx, hxj⟩ := hj
    exact ⟨x, ((memQc x).1 hx).1, ((memQc x).1 hx).2, hxj⟩
  have hAcard : A.card = Qo.card := by
    rw [hA']
    exact Finset.card_image_of_injOn fun x hx y hy e ↦
      Fin.ext (h.num_inj ((memQo x).1 hx).2 ((memQo y).1 hy).2 e)
  have hKcard : K.card = Qc.card := by
    rw [hK']
    exact Finset.card_image_of_injOn fun x hx y hy e ↦
      cpos_inj h ((memQc x).1 hx).2 ((memQc y).1 hy).2 e
  have hAclique : Clique 1596 (mAdj c) A := by
    refine ⟨fun a ha ↦ ?_, fun a ha a' ha' hne ↦ ⟨hne, ?_⟩⟩
    · obtain ⟨y, -, hy', rfl⟩ := memA a ha
      exact (h.num_lt _ hy').1
    · obtain ⟨x, hx, hx', rfl⟩ := memA a ha
      obtain ⟨y, hy, hy', rfl⟩ := memA a' ha'
      have h1 := hadj x hx y hy fun e ↦ hne (by rw [e])
      rwa [adj_out h hx' hy', ← Bool.eq_iff_iff] at h1
  have hKclique : Clique D.n (D.adj c) K := by
    refine ⟨fun j hj ↦ ?_, fun i hi j hj hij ↦ ?_⟩
    · obtain ⟨x, -, hx', rfl⟩ := memK j hj
      exact cpos_lt h hx'
    · obtain ⟨x, hx, hx', rfl⟩ := memK i hi
      obtain ⟨y, hy, hy', rfl⟩ := memK j hj
      have hxy : x ≠ y := fun e ↦ hij (by rw [e])
      have h1 := hadj x hx y hy hxy
      rw [adj_core h hx' hy' hxy, ← Bool.eq_iff_iff] at h1
      exact adjB_iff.2 ⟨hij, h1⟩
  have hjoin : ∀ j ∈ K, ∀ a ∈ A, typeB (D.typ j) a = c := by
    intro j hj a ha
    obtain ⟨x, hx, hx', rfl⟩ := memK j hj
    obtain ⟨y, hy, hy', rfl⟩ := memA a ha
    have h1 := hadj x hx y hy fun e ↦ hx' (e ▸ hy')
    rwa [adj_type h hx' hy', ← Bool.eq_iff_iff] at h1
  have hAsigma : ∀ a ∈ A, D.sigma.testBit a = false := fun a ha ↦ by
    obtain ⟨y, -, hy', rfl⟩ := memA a ha
    exact (h.num_lt _ hy').2
  by_cases hc : ∃ j ∈ K, D.typ j = const !c
  · -- a constant vertex of the other colour: `A` is empty
    have h1 := hA K hKclique hc
    have hA0 : A = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro a ha
      obtain ⟨j, hj, hjc⟩ := hc
      have h2 := hjoin j hj a ha
      rw [hjc, typeB_const] at h2
      cases c <;> simp at h2
    rw [hA0, Finset.card_empty] at hAcard
    omega
  push Not at hc
  rcases hB K hKclique hc with ⟨S, hSK, hScard, hSitem⟩ | hE
  swap
  · have := hE A hAclique (fun i hi ht x hx ↦ by
      rw [← typeB_copy ht]
      exact hjoin i hi x hx) hAsigma
    omega
  -- every vertex of `S` is a copy
  have hScopy : ∀ j ∈ S, D.typ j < 1596 := by
    intro j hj
    have hjn := hKclique.lt j (hSK hj)
    have h1 : D.typ j ≠ const c := fun e ↦ hSitem j hj j hj
      ⟨hjn, hjn, by rw [itemB_self, e, beq_self_eq_true]⟩
    have h2 := hc j (hSK hj)
    have h3 : D.typ j = 1596 ∨ D.typ j < 1596 ∨ D.typ j = 1597 := by
      by_cases ha : j < D.a
      · exact Or.inl (h.typ_red j ha)
      by_cases hb : j < D.b
      · exact Or.inr (Or.inl (h.typ_copy j hb (by omega)).1)
      · exact Or.inr (Or.inr (h.typ_blue j hjn (by omega)))
    cases c <;> simp only [const, Bool.not_true, Bool.not_false] at h1 h2 <;> omega
  -- two vertices of `S` copy distinct vertices that are joined in colour `c`
  have hSpair : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → mAdj c (D.typ i) (D.typ j) := by
    intro i hi j hj hij
    have hcl : D.adjB c i j = true := hKclique.adj i (hSK hi) j (hSK hj) hij
    have : (D.typ i != D.typ j && mathonB (D.typ i) (D.typ j) == c) = true := by
      by_contra hcon
      refine hSitem i hi j hj ⟨hKclique.lt i (hSK hi), hKclique.lt j (hSK hj), ?_⟩
      rw [itemB_ne c hij, decide_eq_true (hScopy i hi), decide_eq_true (hScopy j hj), hcl,
        Bool.eq_false_iff.2 hcon]
      rfl
    rwa [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at this
  -- so the types of `S` and `A` form a clique of `M(797)`
  obtain ⟨L, hL⟩ : ∃ L : Finset ℕ, L = S.image D.typ := ⟨_, rfl⟩
  have memL : ∀ t ∈ L, ∃ j ∈ S, D.typ j = t := fun t ht ↦ by rwa [hL, Finset.mem_image] at ht
  have hLcard : L.card = S.card := by
    rw [hL]
    apply Finset.card_image_of_injOn
    intro i hi j hj e
    by_contra hij
    exact (hSpair i hi j hj hij).1 e
  have hLA : ∀ t ∈ L, ∀ a ∈ A, mAdj c t a := by
    intro t ht a ha
    obtain ⟨j, hj, rfl⟩ := memL t ht
    refine ⟨fun e ↦ ?_, ?_⟩
    · have hb : j < D.b := by
        by_contra hb
        have h1 := hScopy j hj
        rw [h.typ_blue j (hKclique.lt j (hSK hj)) (by omega)] at h1
        omega
      have ha' : D.a ≤ j := by
        by_contra ha'
        have h1 := hScopy j hj
        rw [h.typ_red j (by omega)] at h1
        omega
      obtain ⟨y, -, hy', rfl⟩ := memA a ha
      exact h.num_ne hy' hb ha' e
    · rw [← typeB_copy (hScopy j hj)]
      exact hjoin j (hSK hj) a ha
  have hdisj : Disjoint L A := by
    rw [Finset.disjoint_left]
    exact fun t ht ha ↦ (hLA t ht t ha).1 rfl
  have hLlt : ∀ t ∈ L, t < 1596 := fun t ht ↦ by
    obtain ⟨j, hj, rfl⟩ := memL t ht
    exact hScopy j hj
  have hclique : Clique 1596 (mAdj c) (L ∪ A) := by
    refine ⟨fun t ht ↦ ?_, fun t ht t' ht' hne ↦ ?_⟩
    · rcases Finset.mem_union.1 ht with ht | ht
      · exact hLlt t ht
      · exact hAclique.lt t ht
    · rcases Finset.mem_union.1 ht with ht | ht <;> rcases Finset.mem_union.1 ht' with ht' | ht'
      · obtain ⟨i, hi, rfl⟩ := memL t ht
        obtain ⟨j, hj, rfl⟩ := memL t' ht'
        exact hSpair i hi j hj fun e ↦ hne (by rw [e])
      · exact hLA t ht t' ht'
      · exact mAdj_symm (hLlt t' ht') (hAclique.lt t ht) (hLA t' ht' t ht)
      · exact hAclique.adj t ht t' ht' hne
  have := mathon_clique c hclique
  rw [Finset.card_union_of_disjoint hdisj] at this
  omega

end Data
end RamseyBlocks
