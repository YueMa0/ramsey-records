/-
The checks on the core, and what follows from them.
-/
module

public import RamseyBlocks.Projection

@[expose] public section

/-!
# The checks on the core

`Checks` lists the finite statements about the core that the kernel evaluates.  They bound the
cliques of the core (`red_const`, `blue_const`) and the number of items in them (`few`), and with
the projection theorem they give `ramseyFree`: no red clique with `11 + q` vertices and no blue
clique with `11 + k` vertices.

* Red cliques with a constant blue vertex.  Those that have another vertex, too, are found by a
  search for each vertex that is not constant blue, as the first vertex.  The red cliques of
  constant blue vertices are a separate statement, `RedInner`: it follows from a bound for the graph
  `H` of these vertices, if there is a short proof for it (`RedBound`, see `Cayley.lean`), or from
  the same search.
* Blue cliques with a constant red vertex: a search for each such vertex, as the first vertex.
* The other cliques: the recursion of `Covers.lean`, for red with at most `q` vertices to delete,
  and for blue with `k`, where the constant blue vertices of the clique count as deleted.  For the
  cliques that need more, there is a list of exceptions (`Exc`, see `Exact.lean`).
-/

namespace RamseyBlocks

open Search SimpleGraph

/-- The tables for the searches.  Entry `2 ^ (i + 52) % p` belongs to the position `i`; position `j`
is bit `j + 52`, and the lowest 52 bits are a tag. -/
structure Tables where
  /-- The modulus of the codes. -/
  p : ℕ
  /-- Red neighbours. -/
  redT : ℕ
  /-- Blue neighbours. -/
  blueT : ℕ
  /-- Single vertices. -/
  bitT : ℕ
  /-- Red items `i j` with `i ≤ j`. -/
  upRT : ℕ
  /-- Blue items `i j` with `i ≤ j`. -/
  upBT : ℕ

/-- Cliques of the graph `hred` on the vertices `0, …, h - 1` have at most `m` vertices. -/
structure RedBound (h : ℕ) (hred : ℕ → ℕ → Bool) (m : ℕ) : Prop where
  lt : ∀ x y, hred x y = true → x < h ∧ y < h
  symm : ∀ x y, hred x y = true → hred y x = true
  irrefl : ∀ x, hred x x = false
  bound : ∀ L : Finset ℕ, (∀ x ∈ L, x < h) → (∀ x ∈ L, ∀ y ∈ L, x ≠ y → hred x y = true) →
    L.card ≤ m

namespace Data

variable (D : Data) (T : Tables)

/-- Neighbours in colour `c`, by code. -/
def nb : Bool → ℕ → ℕ
  | true => entry (D.n + 52) T.redT
  | false => entry (D.n + 52) T.blueT

/-- Single vertices, by code. -/
def bt : ℕ → ℕ := entry (D.n + 52) T.bitT

/-- Items of colour `c`, by code. -/
def up : Bool → ℕ → ℕ
  | true => entry (D.n + 52) T.upRT
  | false => entry (D.n + 52) T.upBT

/-- The constant vertices of colour `!c`, as candidates for the cliques of colour `c` in the
recursion: the constant blue vertices, if `c` is blue. -/
def side (c : Bool) : ℕ := bif c then 0 else range D.b D.n

/-- The recursion of `Covers.lean` for the cliques of colour `c` whose first vertex in an item is
`u`, with at most `m` vertices to delete. -/
def itemsRow (c : Bool) (m : ℕ) (exc : ℕ → ℕ → ℕ → Bool) (u : ℕ) : Bool :=
  itemRow T.p (D.nb T c) (D.nb T !c) (D.bt T) (D.up T c) m exc 64 D.b (D.side c) u

/-- What the kernel checks for row `i` of the graph of the constant blue vertices: it is contained
in the graph `hred`. -/
def blockRow (hred : ℕ → ℕ → Bool) (i : ℕ) : Bool :=
  decide (∀ j < i, (!(D.row (D.b + i)).testBit (D.b + j) || hred i j) = true)

/-- What the kernel checks about the tables of neighbours. -/
structure Neighbours : Prop where
  nb_row : ∀ c : Bool, ∀ i < D.n, D.nb T c (code T.p i) >>> 52 =
    bif c then D.row i else D.row i ^^^ (2 ^ D.n - 1) ^^^ 2 ^ i
  bt_row : ∀ i < D.n, D.bt T (code T.p i) >>> 52 = 2 ^ i

/-- The part of the search for a red clique with first vertex `i` and `11 + q` vertices in which the
first vertex to branch on is in `[x, y)`. -/
def redRow (q x y i : ℕ) : Bool :=
  rowPiece T.p (D.nb T true) (D.nb T false) (D.bt T) D.n (9 + q) x y i

/-- The part of the search for a blue clique with first vertex `i` and `11 + k` vertices in which
the first vertex to branch on is in `[x, y)`. -/
def blueRow (k x y i : ℕ) : Bool :=
  rowPiece T.p (D.nb T false) (D.nb T true) (D.bt T) D.n (9 + k) x y i

/-- The part of the search for a blue clique with `k + 1` constant blue vertices in which the first
vertex to branch on is in `[x, y)`. -/
def sidePiece (k x y : ℕ) : Bool :=
  piece T.p (D.nb T false) (D.nb T true) (D.bt T) k (range D.b D.n) x y

/-- Cliques of constant blue vertices that contain a vertex to branch on below `x` have at most `k`
vertices. -/
def SideDone (k x : ℕ) : Prop :=
  Below T.p (D.nb T true) (D.bt T) D.n (D.adj false) k (range D.b D.n) x

/-- Red cliques with first vertex in `[x, y)` have at most `10 + q` vertices. -/
def RedDone (q x y : ℕ) : Prop :=
  Done T.p (D.nb T true) (D.nb T false) (D.bt T) D.n (D.adj true) (9 + q) x y

/-- Blue cliques with first vertex in `[x, y)` have at most `10 + k` vertices. -/
def BlueDone (k x y : ℕ) : Prop :=
  Done T.p (D.nb T false) (D.nb T true) (D.bt T) D.n (D.adj false) (9 + k) x y

/-- What the kernel checks about the core. -/
structure Checks (q k : ℕ) (excR excB : ℕ → ℕ → ℕ → Bool) : Prop extends D.Neighbours T where
  up_row : ∀ c : Bool, ∀ i < D.b, ∀ j < D.b, i ≤ j → D.itemB c i j = true →
    mem (D.up T c (code T.p i)) j = true
  red_items : Rows (D.itemsRow T true q excR) 0 D.b
  blue_items : Rows (D.itemsRow T false k excB) D.a D.b
  side_blue : D.SideDone T k D.n
  red_row : D.RedDone T q 0 D.b
  blue_row : D.BlueDone T k 0 D.a

/-- Red cliques of constant blue vertices have at most `10 + q` vertices. -/
def RedInner (q : ℕ) : Prop :=
  ∀ K, Clique D.n (D.adj true) K → (∀ i ∈ K, D.b ≤ i) → K.card ≤ 10 + q

/-- `exc` is a correct test for the bound `Exact`: if it succeeds for `W`, then the bound holds for
all cliques that contain `W`. -/
def Exc (c : Bool) (s : ℕ) (exc : ℕ → ℕ → ℕ → Bool) : Prop :=
  ∀ U W Q, exc U W Q = true → ∀ K, Clique D.n (D.adj c) K → (∀ i < D.n, mem W i = true → i ∈ K) →
    (∀ i ∈ K, D.typ i ≠ const !c) → D.Exact c s K

variable {D T}

/-! ## The tables -/

namespace Neighbours

variable (C : D.Neighbours T) (V : D.Valid)

include C V in
theorem nb_spec (c : Bool) {i j : ℕ} (hi : i < D.n) (hj : j < D.n) :
    mem (D.nb T c (code T.p i)) j = D.adjB c i j := by
  have hmask : (2 ^ D.n - 1).testBit j = true := by
    rw [Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hj
  rw [mem_eq, C.nb_row c i hi, adjB]
  cases c
  · show (D.row i ^^^ (2 ^ D.n - 1) ^^^ 2 ^ i).testBit j = _
    rw [Nat.testBit_xor, Nat.testBit_xor, hmask, Nat.testBit_two_pow]
    by_cases hij : i = j
    · subst hij
      simp [V.row_irrefl i hi]
    · simp [hij]
  · show (D.row i).testBit j = _
    by_cases hij : i = j
    · subst hij
      simp [V.row_irrefl i hi]
    · simp [hij]

include C V in
/-- The tables serve both colours: the vertices that are not neighbours of `i` in colour `c` are its
neighbours in the other colour. -/
theorem good (c : Bool) : Good T.p (D.nb T c) (D.nb T !c) (D.bt T) D.n (D.adj c) where
  mem_row i hi j hj e := (C.nb_spec V c hi hj).trans e
  mem_non i hi j hj e := by
    rw [C.nb_spec V (!c) hi hj, adjB, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at e
    refine ⟨e.1, fun e' ↦ ?_⟩
    rw [adjB_iff, e.2] at e'
    revert e'
    cases c <;> simp
  mem_bit i hi j _ := by
    rw [mem_eq, C.bt_row i hi, Nat.testBit_two_pow]
    exact decide_eq_decide.2 eq_comm
  bit_lt r := entry_lt _ _ r

end Neighbours

theorem side_step (C : D.Neighbours T) (V : D.Valid) {k x y : ℕ} (h : D.sidePiece T k x y = true)
    (done : D.SideDone T k x) : D.SideDone T k y :=
  below_step (C.good V false) (range_lt le_rfl) h done

theorem nb_lt (c : Bool) (r : ℕ) : D.nb T c r < 2 ^ (D.n + 52) := by
  cases c <;> exact entry_lt _ _ r

/-! ## Red cliques of constant blue vertices -/

/-- A bound for a graph that contains all red pairs of constant blue vertices. -/
theorem _root_.RamseyBlocks.RedBound.inner {q h : ℕ} {hred : ℕ → ℕ → Bool}
    (H : RedBound h hred (10 + q)) (hn : D.n ≤ D.b + h) (hrow : Rows (D.blockRow hred) 0 h) :
    D.RedInner q := by
  classical
  intro K hK hKb
  have pair : ∀ i ∈ K, ∀ j ∈ K, j < i → hred (i - D.b) (j - D.b) = true := by
    intro i hi j hj hij
    have hib := hKb i hi
    have hjb := hKb j hj
    have hin := hK.lt i hi
    have h1 := of_decide_eq_true (hrow (i - D.b) (by omega) (Nat.zero_le _)) (j - D.b) (by omega)
    rwa [Nat.add_sub_cancel' hib, Nat.add_sub_cancel' hjb,
      (adjB_iff.1 (hK.adj i hi j hj (by omega))).2] at h1
  have hinj : Set.InjOn (· - D.b) (K : Set ℕ) := by
    intro i hi j hj e
    have hib := hKb i hi
    have hjb := hKb j hj
    have e' : i - D.b = j - D.b := e
    omega
  rw [← Finset.card_image_of_injOn hinj]
  refine H.bound _ (fun x hx ↦ ?_) fun x hx y hy hxy ↦ ?_
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    have hib := hKb i hi
    have hin := hK.lt i hi
    show i - D.b < h
    omega
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy
    rcases Nat.lt_trichotomy i j with hij | hij | hij
    · exact H.symm _ _ (pair j hj i hi hij)
    · exact absurd (by rw [hij]) hxy
    · exact pair i hi j hj hij

namespace Checks

variable {q k : ℕ} {excR excB : ℕ → ℕ → ℕ → Bool} (C : D.Checks T q k excR excB) (V : D.Valid)

include C V in
/-- The same bound from the search. -/
theorem inner (h : D.RedDone T q D.b D.n) : D.RedInner q := by
  intro K hK _
  rcases K.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · simp
  · have h1 := (C.red_row.trans h).card_le (C.good V true) (nb_lt true) hK ⟨i, hi, hK.lt i hi⟩
    omega

/-! ## Red cliques with a constant blue vertex -/

include C V in
theorem red_const (H : D.RedInner q) {K : Finset ℕ} (hK : Clique D.n (D.adj true) K) :
    K.card ≤ 10 + q := by
  by_cases h : ∃ j ∈ K, j < D.b
  · have h1 := C.red_row.card_le (C.good V true) (nb_lt true) hK h
    omega
  · push Not at h
    exact H K hK h

/-! ## Blue cliques with a constant red vertex -/

include C V in
theorem blue_const {K : Finset ℕ} (hK : Clique D.n (D.adj false) K)
    (hc : ∃ j ∈ K, D.typ j = const true) : K.card ≤ 10 + k := by
  obtain ⟨z, hz, hzc⟩ := hc
  have h1 := C.blue_row.card_le (C.good V false) (nb_lt false) hK
    ⟨z, hz, (V.typ_const (hK.lt z hz)).1 hzc⟩
  omega

/-! ## The other cliques -/

include C V in
/-- Cliques `K` without a vertex that is constant in the other colour. -/
theorem few (c : Bool) {m : ℕ} {exc : ℕ → ℕ → ℕ → Bool} (hexc : D.Exc c (10 + m) exc)
    (hside : ∀ S, Clique D.n (D.adj c) S → (∀ i ∈ S, mem (D.side c) i = true) → S.card ≤ m)
    (hitems : Rows (D.itemsRow T c m exc) (bif c then 0 else D.a) D.b)
    {K : Finset ℕ} (hK : Clique D.n (D.adj c) K) (hc : ∀ j ∈ K, D.typ j ≠ const !c) :
    (∃ S ⊆ K, K.card ≤ S.card + m ∧ ∀ i ∈ S, ∀ j ∈ S, ¬D.item c i j) ∨ D.Exact c (10 + m) K := by
  classical
  have h2 := V.b_le
  have hends : ∀ j ∈ K, bif c then j < D.b else D.a ≤ j := by
    intro j hj
    have h3 := hc j hj
    rw [ne_eq, V.typ_const (hK.lt j hj)] at h3
    cases c
    · exact Nat.not_lt.1 h3
    · exact Nat.not_le.1 h3
  obtain ⟨S₁, hS₁⟩ : ∃ S₁, S₁ = K.filter (· < D.b) := ⟨_, rfl⟩
  obtain ⟨S₂, hS₂⟩ : ∃ S₂, S₂ = K.filter fun i ↦ ¬i < D.b := ⟨_, rfl⟩
  have mem₁ : ∀ i, i ∈ S₁ ↔ i ∈ K ∧ i < D.b := fun i ↦ by rw [hS₁, Finset.mem_filter]
  have mem₂ : ∀ i, i ∈ S₂ ↔ i ∈ K ∧ ¬i < D.b := fun i ↦ by rw [hS₂, Finset.mem_filter]
  have hcard : S₁.card + S₂.card = K.card := by
    rw [hS₁, hS₂, Finset.card_filter_add_card_filter_not]
  have hunion : S₁ ∪ S₂ = K := by rw [hS₁, hS₂, Finset.filter_union_filter_not_eq]
  have hsub₁ : S₁ ⊆ K := fun i hi ↦ ((mem₁ i).1 hi).1
  have hsub₂ : S₂ ⊆ K := fun i hi ↦ ((mem₂ i).1 hi).1
  have hQ : ∀ i ∈ S₂, mem (D.side c) i = true := by
    intro i hi
    rw [mem₂] at hi
    have h3 := hends i hi.1
    cases c
    · exact mem_range (Nat.not_lt.1 hi.2) (hK.lt i hi.1)
    · exact absurd h3 hi.2
  have hQlt : D.side c < 2 ^ (D.n + 52) := by
    cases c
    · exact range_lt le_rfl
    · exact Nat.two_pow_pos _
  -- only items below `b` matter
  have hsound := rows_sound (C.good V c) (item := fun i j ↦ D.item c i j ∧ i < D.b ∧ j < D.b)
    (fun i j e ↦ ⟨V.item_symm c i j e.1, e.2.2, e.2.1⟩)
    (fun i _ j _ hij e ↦ C.up_row c i e.2.1 j e.2.2 hij e.1.2.2)
    (E := fun S₁ S₂ ↦ S₁ ∪ S₂ = K → D.Exact c (10 + m) K)
    (fun U W Q _ _ h S₁ S₂ J e ↦ hexc U W Q h K hK
      (fun i hi hW ↦ e ▸ Finset.mem_union_left _ (J.sup i hi hW)) hc)
    h2 hQlt hitems (hK.subset hsub₁) (hK.subset hsub₂)
    (fun i hi j hj ↦ by
      rw [mem₁] at hi
      rw [mem₂] at hj
      exact hK.adj i hi.1 j hj.1 (by omega))
    (fun i hi _ _ e ↦ ⟨by
      have h3 := hends i (hsub₁ hi)
      cases c
      · exact h3
      · exact Nat.zero_le _, e.2.1⟩)
    hQ (hside S₂ (hK.subset hsub₂) hQ)
  rcases hsound with ⟨S, hSS, hScard, hSitem⟩ | hE
  · refine Or.inl ⟨S, hSS.trans hsub₁, by omega, fun i hi j hj e ↦ hSitem i hi j hj ⟨e, ?_, ?_⟩⟩
    · exact ((mem₁ i).1 (hSS hi)).2
    · exact ((mem₁ j).1 (hSS hj)).2
  · exact Or.inr (hE hunion)

include C in
/-- **The graph has no clique with `11 + q` vertices, and its complement has none with `11 + k`
vertices.** -/
theorem ramseyFree (H : D.RedInner q) (hR : D.Exc true (10 + q) excR)
    (hB : D.Exc false (10 + k) excB) :
    (graph V).CliqueFree (11 + q) ∧ (graph V)ᶜ.CliqueFree (11 + k) := by
  refine ⟨colG_cliqueFree V true (m := q) (fun _ hK _ ↦ C.red_const V H hK) fun _ hK hc ↦
      C.few V true hR (fun S _ hS ↦ ?_) C.red_items hK hc,
    colG_cliqueFree V false (m := k) (fun _ hK hc ↦ C.blue_const V hK hc) fun _ hK hc ↦
      C.few V false hB (fun S hS hm ↦ ?_) C.blue_items hK hc⟩
  · -- the candidates are empty
    rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp
    · have h1 := hS i hi
      rw [mem, side, Bool.cond_true, Nat.zero_testBit] at h1
      exact absurd h1 Bool.false_ne_true
  · exact below_all (C.good V false) (range_lt le_rfl) C.side_blue S hS hm

end Checks
end Data
end RamseyBlocks
