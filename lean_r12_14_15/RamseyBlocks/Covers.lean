/-
Cliques with few items: a recursion on covers, and its soundness.
-/
module

public import RamseyBlocks.Search

@[expose] public section

/-!
# Cliques that lose all their items when a few vertices are deleted

`item` is a symmetric relation on the vertices; it may hold for a single vertex (`item u u`).  For a
clique `S₁` in `U` and a clique `S₂` in `Q`, joined to each other, we want a set `X` of vertices of
`S₁` that meets every item in `S₁`, with `|X| + |S₂| ≤ k`.

`node` checks this for all such cliques at once.  It takes one set `X` and checks that a clique in
`Q` has at most `k - |X|` vertices.  Then only those `S₁` are left that contain an item `u v` which
does not meet `X`; for each such item it goes on with the common neighbours of `u` and `v`.  The set
`W` consists of the vertices of the items chosen so far, and `X` is a smallest set that meets all
items in `W`.  This choice makes the recursion short, but the proof does not depend on it.

`itemRow` starts the recursion for the cliques whose first vertex in an item is `u`.  So the whole
check can be done in parts.
-/

namespace RamseyBlocks
namespace Search

variable (p : ℕ) (row non bit up : ℕ → ℕ)

/-! ## The recursion -/

/-- `f r Y`, where `r` is the code of the lowest vertex of `X`, and `Y` is `X` without it. -/
def pop {α : Type} (X : ℕ) (f : ℕ → ℕ → α) : α :=
  strict (Nat.land X (Nat.sub X 0x10000000000000)) fun Y ↦
    strict (Nat.mod (Nat.xor X Y) p) fun r ↦ f r Y

/-- `found u v` for the first item `u v` in `W` with `u` in `Y`; `none` if there is no such item. -/
def firstItem (W : ℕ) (found : ℕ → ℕ → ℕ) (none : ℕ) (f : ℕ) : ℕ → ℕ :=
  Nat.rec (fun _ ↦ none)
    (fun _ next Y ↦ Bool.rec none
      (pop p Y fun u Y' ↦ strict (Nat.land (up u) W) fun I ↦
        Bool.rec (next Y') (pop p I fun v _ ↦ found u v) (Nat.ble 0x10000000000000 I))
      (Nat.ble 0x10000000000000 Y)) f

/-- A set of at most `d` vertices of `W` that meets every item in `W`, found by trying both ends of
the first item; `0` if there is none. -/
def pick (d : ℕ) : ℕ → ℕ :=
  Nat.rec (fun W ↦ firstItem p up W (fun _ _ ↦ 0) 1 1024 W)
    (fun _ next W ↦ firstItem p up W (fun u v ↦
      strict (next (Nat.xor W (bit u))) fun X ↦ Bool.rec (Nat.lor X (bit u))
        (strict (next (Nat.xor W (bit v))) fun X ↦ Bool.rec (Nat.lor X (bit v)) 0 (Nat.beq X 0))
        (Nat.beq X 0)) 1 1024 W) d

/-- The first set found by `pick d W`, `pick (d + 1) W`, …, with `m` attempts. -/
def cover (W : ℕ) (m : ℕ) : ℕ → ℕ :=
  Nat.rec (fun _ ↦ W)
    (fun _ next d ↦ strict (pick p bit up d W) fun X ↦
      Bool.rec X (next (Nat.succ d)) (Nat.beq X 0)) m

/-- The number of vertices of `X` and the size of any clique in `Q` add up to at most `k`. -/
def fits (k : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (fun X Q ↦ Bool.rec (noClique p row non bit 1 Q) false (Nat.ble 0x10000000000000 X))
    (fun k next X Q ↦ Bool.rec (noClique p row non bit (Nat.succ (Nat.succ k)) Q)
      (strict (Nat.land X (Nat.sub X 0x10000000000000)) fun Y ↦ next Y Q)
      (Nat.ble 0x10000000000000 X)) k

/-- The recursion.  If the set `X` is too large, the question is passed to `exc`. -/
def node (k : ℕ) (exc : ℕ → ℕ → ℕ → Bool) (f : ℕ) : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (fun _ _ _ ↦ false)
    (fun _ next U W Q ↦ strict (cover p bit up W (Nat.succ k) 0) fun X ↦
      Bool.rec (exc U W Q)
        (strict (Nat.xor U X) fun R ↦ all p (fun u ↦ all p (fun v ↦
          strict (Nat.land (Nat.land U (Nat.lor (row u) (bit u)))
              (Nat.lor (row v) (bit v))) fun U' ↦
            strict (Nat.lor (Nat.lor W (bit u)) (bit v)) fun W' ↦
              strict (Nat.land (Nat.land Q (row u)) (row v)) fun Q' ↦ next U' W' Q')
          1024 (Nat.land (up u) R)) 1024 R)
        (fits p row non bit k X Q)) f

/-- The recursion for the cliques whose first vertex in an item is `u`.  The candidates are the
positions below `b` for `S₁`, and `Q` for `S₂`. -/
def itemRow (k : ℕ) (exc : ℕ → ℕ → ℕ → Bool) (f b Q u : ℕ) : Bool :=
  strict (code p u) fun r ↦ strict (Nat.land (range u b) (Nat.lor (row r) (bit r))) fun U ↦
    all p (fun v ↦ strict (Nat.land U (Nat.lor (row v) (bit v))) fun U' ↦
      strict (Nat.lor (bit r) (bit v)) fun W ↦
        strict (Nat.land (Nat.land Q (row r)) (row v)) fun Q' ↦
          node p row non bit up k exc f U' W Q') 1024 (up r)

/-! ## Unfolding -/

theorem fits_zero (X Q : ℕ) : fits p row non bit 0 X Q = @Bool.rec (fun _ ↦ Bool)
    (noClique p row non bit 1 Q) false (Nat.ble 0x10000000000000 X) := rfl

theorem fits_succ (k X Q : ℕ) : fits p row non bit (k + 1) X Q = @Bool.rec (fun _ ↦ Bool)
    (noClique p row non bit (k + 2) Q)
    (fits p row non bit k (X &&& (X - 0x10000000000000)) Q) (Nat.ble 0x10000000000000 X) := by
  have e : fits p row non bit (k + 1) X Q = @Bool.rec (fun _ ↦ Bool)
    (noClique p row non bit (k + 2) Q)
    (strict (X &&& (X - 0x10000000000000)) fun Y ↦ fits p row non bit k Y Q)
    (Nat.ble 0x10000000000000 X) := rfl
  rw [e, strict_eq]

theorem node_succ (k : ℕ) (exc : ℕ → ℕ → ℕ → Bool) (f U W Q : ℕ) :
    ∃ X, node p row non bit up k exc (f + 1) U W Q = @Bool.rec (fun _ ↦ Bool) (exc U W Q)
      (all p (fun u ↦ all p (fun v ↦ node p row non bit up k exc f
          ((U &&& (row u ||| bit u)) &&& (row v ||| bit v)) ((W ||| bit u) ||| bit v)
          ((Q &&& row u) &&& row v)) 1024 (up u &&& (U ^^^ X))) 1024 (U ^^^ X))
      (fits p row non bit k X Q) := by
  refine ⟨cover p bit up W (k + 1) 0, ?_⟩
  have e : node p row non bit up k exc (f + 1) U W Q =
      strict (cover p bit up W (k + 1) 0) fun X ↦ @Bool.rec (fun _ ↦ Bool) (exc U W Q)
        (strict (U ^^^ X) fun R ↦ all p (fun u ↦ all p (fun v ↦
          strict ((U &&& (row u ||| bit u)) &&& (row v ||| bit v)) fun U' ↦
            strict ((W ||| bit u) ||| bit v) fun W' ↦
              strict ((Q &&& row u) &&& row v) fun Q' ↦ node p row non bit up k exc f U' W' Q')
          1024 (up u &&& R)) 1024 R)
        (fits p row non bit k X Q) := rfl
  rw [e, strict_eq, strict_eq]
  simp only [strict_eq]

/-! ## Soundness -/

variable {p row non bit up} {n : ℕ} {adj item : ℕ → ℕ → Prop}

theorem fits_sound (g : Good p row non bit n adj) {S₁ S₂ : Finset ℕ} (h₂ : Clique n adj S₂) :
    ∀ k X Q : ℕ, Q < 2 ^ (n + 52) → fits p row non bit k X Q = true →
      (∀ i ∈ S₂, mem Q i = true) → cnt S₁ X + S₂.card ≤ k
  | k, X, Q, hQ, h, hQ₂ => by
    have empty : ¬0x10000000000000 ≤ X → cnt S₁ X = 0 := fun hX ↦ by
      unfold cnt
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun i _ hi ↦ hX (le_of_mem hi)
    cases k with
    | zero =>
      rw [fits_zero] at h
      by_cases hX : 0x10000000000000 ≤ X
      · rw [ble_true hX] at h
        exact absurd h Bool.false_ne_true
      · rw [ble_false hX] at h
        have := noClique_sound g 1 Q hQ h S₂ h₂ hQ₂
        have := empty hX
        omega
    | succ k =>
      rw [fits_succ] at h
      by_cases hX : 0x10000000000000 ≤ X
      · rw [ble_true hX] at h
        have ih := fits_sound g (S₁ := S₁) h₂ k _ Q hQ h hQ₂
        obtain ⟨i₀, -, -, hrest⟩ := lowest hX
        have : cnt S₁ X ≤ cnt S₁ (X &&& (X - 0x10000000000000)) + 1 := by
          unfold cnt
          refine (Finset.card_le_card (t := insert i₀ (S₁.filter fun i ↦
            mem (X &&& (X - 0x10000000000000)) i = true)) fun i hi ↦ ?_).trans
            (Finset.card_insert_le _ _)
          rw [Finset.mem_filter] at hi
          rw [Finset.mem_insert, Finset.mem_filter, hrest, hi.2]
          by_cases hne : i = i₀
          · exact Or.inl hne
          · exact Or.inr ⟨hi.1, by simpa using hne⟩
        omega
      · rw [ble_false hX] at h
        have := noClique_sound g (k + 2) Q hQ h S₂ h₂ hQ₂
        have := empty hX
        omega

/-- `S₁` is a clique that contains `W`, its items are in `U`, `S₂` is a clique in `Q`, and the two
cliques are joined. -/
structure Joined (n : ℕ) (adj item : ℕ → ℕ → Prop) (U W Q : ℕ) (S₁ S₂ : Finset ℕ) : Prop where
  clique₁ : Clique n adj S₁
  clique₂ : Clique n adj S₂
  adj : ∀ i ∈ S₁, ∀ j ∈ S₂, adj i j
  sub₁ : ∀ i ∈ S₁, ∀ j ∈ S₁, item i j → mem U i = true
  sup : ∀ i < n, mem W i = true → i ∈ S₁
  sub₂ : ∀ i ∈ S₂, mem Q i = true

/-- `S₁` has a subset without items, and the vertices outside it are at most `k`, together with
`S₂`. -/
def Few (item : ℕ → ℕ → Prop) (k : ℕ) (S₁ S₂ : Finset ℕ) : Prop :=
  ∃ S ⊆ S₁, S₁.card + S₂.card ≤ S.card + k ∧ ∀ i ∈ S, ∀ j ∈ S, ¬item i j

/-- A clique lies in the closed neighbourhood of each of its vertices. -/
theorem mem_closed (g : Good p row non bit n adj) {S : Finset ℕ} (h : Clique n adj S) {w i : ℕ}
    (hw : w ∈ S) (hi : i ∈ S) : mem (row (code p w) ||| bit (code p w)) i = true := by
  have hin := h.lt i hi
  have hwn := h.lt w hw
  rw [mem, Nat.testBit_or, Bool.or_eq_true]
  by_cases hiw : i = w
  · right
    have := g.mem_bit w hwn i hin
    rw [mem] at this
    rw [this]
    exact decide_eq_true hiw
  · left
    exact g.mem_row w hwn i hin (h.adj w hw i hi (Ne.symm hiw))

/-- A position of the entry for the single vertex `w` is `w`. -/
theorem of_mem_bit (g : Good p row non bit n adj) {w i : ℕ} (hw : w < n) (hi : i < n)
    (h : (bit (code p w)).testBit (i + 52) = true) : i = w := by
  have := g.mem_bit w hw i hi
  rw [mem, h] at this
  exact of_decide_eq_true this.symm

/-- **Soundness of the recursion.** -/
theorem node_sound (g : Good p row non bit n adj) (symm : ∀ i j, item i j → item j i)
    (hup : ∀ i < n, ∀ j < n, i ≤ j → item i j → mem (up (code p i)) j = true) {k : ℕ}
    {exc : ℕ → ℕ → ℕ → Bool} {E : Finset ℕ → Finset ℕ → Prop}
    (hexc : ∀ U W Q, U < 2 ^ (n + 52) → Q < 2 ^ (n + 52) → exc U W Q = true →
      ∀ S₁ S₂, Joined n adj item U W Q S₁ S₂ → E S₁ S₂) :
    ∀ f U W Q, U < 2 ^ (n + 52) → Q < 2 ^ (n + 52) → node p row non bit up k exc f U W Q = true →
      ∀ S₁ S₂, Joined n adj item U W Q S₁ S₂ → Few item k S₁ S₂ ∨ E S₁ S₂
  | 0, _, _, _, _, _, h, _, _, _ => absurd h Bool.false_ne_true
  | f + 1, U, W, Q, hU, hQ, h, S₁, S₂, J => by
    obtain ⟨X, hX⟩ := node_succ p row non bit up k exc f U W Q
    rw [hX] at h
    cases hfits : fits p row non bit k X Q with
    | false =>
      rw [hfits] at h
      exact Or.inr (hexc U W Q hU hQ h S₁ S₂ J)
    | true =>
      rw [hfits] at h
      have hcnt := fits_sound g (S₁ := S₁) J.clique₂ k X Q hQ hfits J.sub₂
      by_cases hall : ∀ i ∈ S₁, ∀ j ∈ S₁, mem X i = false → mem X j = false → ¬item i j
      · -- `X` meets all items
        refine Or.inl ⟨S₁.filter fun i ↦ ¬mem X i = true, Finset.filter_subset _ _, ?_, ?_⟩
        · have := Finset.card_filter_add_card_filter_not (s := S₁) (fun i ↦ mem X i = true)
          unfold cnt at hcnt
          omega
        · intro i hi j hj
          rw [Finset.mem_filter, Bool.not_eq_true] at hi hj
          exact hall i hi.1 j hj.1 hi.2 hj.2
      · -- an item `u v` that does not meet `X`
        push Not at hall
        obtain ⟨u, hu, v, hv, huX, hvX, huv⟩ := hall
        wlog hle : u ≤ v generalizing u v
        · exact this v hv u hu hvX huX (symm u v huv) (by omega)
        have hun := J.clique₁.lt u hu
        have hvn := J.clique₁.lt v hv
        have h1 := all_sound p 1024 _ h u (by rw [mem_xor, J.sub₁ u hu v hv huv, huX]; rfl)
        have h2 := all_sound p 1024 _ h1 v (by
          rw [mem_and, mem_xor, J.sub₁ v hv u hu (symm u v huv), hvX, hup u hun v hvn hle huv]; rfl)
        refine node_sound g symm hup hexc f _ _ _ ?_ ?_ h2 S₁ S₂
          ⟨J.clique₁, J.clique₂, J.adj, ?_, ?_, ?_⟩
        · exact (Nat.and_le_left.trans Nat.and_le_left).trans_lt hU
        · exact (Nat.and_le_left.trans Nat.and_le_left).trans_lt hQ
        · intro i hi j hj hij
          rw [mem_and, mem_and, J.sub₁ i hi j hj hij, mem_closed g J.clique₁ hu hi,
            mem_closed g J.clique₁ hv hi]
          rfl
        · intro i hin hi
          rw [mem, Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true] at hi
          rcases hi with (hi | hi) | hi
          · exact J.sup i hin hi
          · rwa [of_mem_bit g hun hin hi]
          · rwa [of_mem_bit g hvn hin hi]
        · intro i hi
          have hin := J.clique₂.lt i hi
          rw [mem_and, mem_and, J.sub₂ i hi, g.mem_row u hun i hin (J.adj u hu i hi),
            g.mem_row v hvn i hin (J.adj v hv i hi)]
          rfl

/-- **All rows together.** -/
theorem rows_sound (g : Good p row non bit n adj) (symm : ∀ i j, item i j → item j i)
    (hup : ∀ i < n, ∀ j < n, i ≤ j → item i j → mem (up (code p i)) j = true) {k : ℕ}
    {exc : ℕ → ℕ → ℕ → Bool} {E : Finset ℕ → Finset ℕ → Prop}
    (hexc : ∀ U W Q, U < 2 ^ (n + 52) → Q < 2 ^ (n + 52) → exc U W Q = true →
      ∀ S₁ S₂, Joined n adj item U W Q S₁ S₂ → E S₁ S₂)
    {f a b Q : ℕ} (hb : b ≤ n) (hQ : Q < 2 ^ (n + 52))
    (h : Rows (itemRow p row non bit up k exc f b Q) a b) {S₁ S₂ : Finset ℕ}
    (h₁ : Clique n adj S₁) (h₂ : Clique n adj S₂) (h₁₂ : ∀ i ∈ S₁, ∀ j ∈ S₂, adj i j)
    (hitem : ∀ i ∈ S₁, ∀ j ∈ S₁, item i j → a ≤ i ∧ i < b) (hQ₂ : ∀ i ∈ S₂, mem Q i = true)
    (hk : S₂.card ≤ k) : Few item k S₁ S₂ ∨ E S₁ S₂ := by
  classical
  by_cases hno : ∀ i ∈ S₁, ∀ j ∈ S₁, ¬item i j
  · exact Or.inl ⟨S₁, Finset.Subset.refl _, by omega, hno⟩
  push Not at hno
  obtain ⟨i₀, hi₀, j₀, hj₀, h₀⟩ := hno
  -- the first vertex `u` in an item
  have hne : (S₁.filter fun i ↦ ∃ j ∈ S₁, item i j).Nonempty :=
    ⟨i₀, Finset.mem_filter.2 ⟨hi₀, j₀, hj₀, h₀⟩⟩
  have hu := Finset.min'_mem _ hne
  have hmin : ∀ i ∈ S₁, ∀ j ∈ S₁, item i j → (S₁.filter fun i ↦ ∃ j ∈ S₁, item i j).min' hne ≤ i :=
    fun i hi j hj hij ↦ Finset.min'_le _ _ (Finset.mem_filter.2 ⟨hi, j, hj, hij⟩)
  generalize (S₁.filter fun i ↦ ∃ j ∈ S₁, item i j).min' hne = u at hu hmin
  obtain ⟨hu, v, hv, huv⟩ := Finset.mem_filter.1 hu
  have hle : u ≤ v := hmin v hv u hu (symm u v huv)
  have hun := h₁.lt u hu
  have hvn := h₁.lt v hv
  have h1 := h u (hitem u hu v hv huv).2 (hitem u hu v hv huv).1
  rw [itemRow, strict_eq, strict_eq] at h1
  have h2 := all_sound p 1024 _ h1 v (hup u hun v hvn hle huv)
  rw [strict_eq, strict_eq, strict_eq] at h2
  refine node_sound g symm hup hexc f _ _ _ ?_ ?_ h2 S₁ S₂ ⟨h₁, h₂, h₁₂, ?_, ?_, ?_⟩
  · exact (Nat.and_le_left.trans Nat.and_le_left).trans_lt (range_lt hb)
  · exact (Nat.and_le_left.trans Nat.and_le_left).trans_lt hQ
  · intro i hi j hj hij
    show mem ((range u b &&& (row (code p u) ||| bit (code p u))) &&&
      (row (code p v) ||| bit (code p v))) i = true
    rw [mem_and, mem_and, mem_range (hmin i hi j hj hij) (hitem i hi j hj hij).2,
      mem_closed g h₁ hu hi, mem_closed g h₁ hv hi]
    rfl
  · intro i hin hi
    replace hi : (bit (code p u) ||| bit (code p v)).testBit (i + 52) = true := hi
    rw [Nat.testBit_or, Bool.or_eq_true] at hi
    rcases hi with hi | hi
    · rwa [of_mem_bit g hun hin hi]
    · rwa [of_mem_bit g hvn hin hi]
  · intro i hi
    have hin := h₂.lt i hi
    show mem ((Q &&& row (code p u)) &&& row (code p v)) i = true
    rw [mem_and, mem_and, hQ₂ i hi, g.mem_row u hun i hin (h₁₂ u hu i hi),
      g.mem_row v hvn i hin (h₁₂ v hv i hi)]
    rfl

end Search
end RamseyBlocks
