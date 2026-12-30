/-
R(12,13) ≥ 1707: the core, its tables, and the checks on items.
-/
module

public import R1213.Search
public import R1213.Tables
public import R1213.Cover

@[expose] public section

/-!
# The core and its items

Colour `true` is red, `false` is blue.  A core vertex `i` has a type `vt i`: towards the rest of the
graph it copies a sigma vertex (`vt i < 30`) or is constant red (`30`) or constant blue (`31`).

An *item* of colour `c` is one of the two things that keep a `c`-clique of the core from being the
copy of a `c`-clique of `M(797)`:

* a single vertex that is constant `c`;
* a pair of copies, joined in colour `c`, whose sigma vertices are equal or not joined in colour `c`
  in `M(797)`.

This file checks the tables against these definitions and proves (`cover`) that a red clique of the
core loses all its items when at most one vertex is deleted, and a blue clique when at most two are.
-/

namespace RamseyIncrement
namespace R1213

open Search

/-- The type of a constant vertex of colour `c`. -/
def constCode : Bool → ℕ
  | true => 30
  | false => 31

/-- Core vertices `i` and `j` are joined in colour `c`. -/
def adjB (c : Bool) (i j : ℕ) : Bool := i != j && (rowR i).testBit j == c

/-- Sigma vertices `p` and `q` are joined in colour `c` in `M(797)`. -/
def sigB (c : Bool) (p q : ℕ) : Bool := p != q && (sigR p).testBit q == c

/-- Items of colour `c`. -/
def itemB (c : Bool) (i j : ℕ) : Bool :=
  bif i == j then vt i == constCode c
  else decide (vt i < 30) && decide (vt j < 30) && adjB c i j && !sigB c (vt i) (vt j)

/-! ## The tables -/

/-- Neighbours in colour `c`, by code. -/
def nb : Bool → ℕ → ℕ
  | true => entry 192 redT
  | false => entry 192 blueT

/-- Single vertices, by code. -/
def bt : ℕ → ℕ := entry 192 bitT

/-- Items of colour `c`, by code. -/
def it : Bool → ℕ → ℕ
  | true => entry 192 itemRT
  | false => entry 192 itemBT

/-- Items `i j` of colour `c` with `i ≤ j`, by the code of `i`. -/
def up : Bool → ℕ → ℕ
  | true => entry 192 upRT
  | false => entry 192 upBT

/-- The constant vertices of colour `c`. -/
def cst : Bool → ℕ
  | true => constRT
  | false => constBT

/-- All 140 core vertices. -/
def full : ℕ := 2 ^ 192 - 1

-- check the lemmas one at a time: each `decide +kernel` holds a kernel cache
set_option Elab.async false

theorem rowR_symm_lt : ∀ i < 140, ∀ j < i, (rowR i).testBit j = (rowR j).testBit i := by
  decide +kernel

theorem rowR_symm (i : ℕ) (hi : i < 140) (j : ℕ) (hj : j < 140) :
    (rowR i).testBit j = (rowR j).testBit i := by
  rcases Nat.lt_trichotomy i j with h | rfl | h
  · exact (rowR_symm_lt j hj i h).symm
  · rfl
  · exact rowR_symm_lt i hi j h

theorem rowR_irrefl : ∀ i < 140, (rowR i).testBit i = false := by decide +kernel

theorem nb_row : ∀ c : Bool, ∀ i < 140, nb c (code 149 i) >>> 52 =
    bif c then rowR i else rowR i ^^^ (2 ^ 140 - 1) ^^^ 2 ^ i := by decide +kernel

theorem bt_row : ∀ i < 140, bt (code 149 i) >>> 52 = 2 ^ i := by decide +kernel

theorem up_row : ∀ c : Bool, ∀ i < 140,
    up c (code 149 i) >>> 52 = ((it c (code 149 i) >>> 52) >>> i) <<< i := by decide +kernel

/-- Rows `a, …, a + 69` of the table of items. -/
abbrev ItemRows (c : Bool) (a : ℕ) : Prop :=
  ∀ i < 70, ∀ j < 140, mem (it c (code 149 (a + i))) j = itemB c (a + i) j

theorem item_rows_1 : ItemRows true 0 := by decide +kernel

theorem item_rows_2 : ItemRows true 70 := by decide +kernel

theorem item_rows_3 : ItemRows false 0 := by decide +kernel

theorem item_rows_4 : ItemRows false 70 := by decide +kernel

theorem it_spec (c : Bool) (i : ℕ) (hi : i < 140) (j : ℕ) (hj : j < 140) :
    mem (it c (code 149 i)) j = itemB c i j := by
  have h : ItemRows c 0 ∧ ItemRows c 70 := by
    cases c
    · exact ⟨item_rows_3, item_rows_4⟩
    · exact ⟨item_rows_1, item_rows_2⟩
  by_cases h70 : i < 70
  · simpa using h.1 i h70 j hj
  · have := h.2 (i - 70) (by omega) j hj
    rwa [show 70 + (i - 70) = i by omega] at this

theorem mem_eq (X j : ℕ) : mem X j = (X >>> 52).testBit j := by
  rw [mem, Nat.testBit_shiftRight, Nat.add_comm]

theorem mask_bit {j : ℕ} (hj : j < 140) : (2 ^ 140 - 1).testBit j = true := by
  rw [Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hj

theorem nb_spec (c : Bool) (i : ℕ) (hi : i < 140) (j : ℕ) (hj : j < 140) :
    mem (nb c (code 149 i)) j = adjB c i j := by
  rw [mem_eq, nb_row c i hi, adjB]
  cases c
  · show (rowR i ^^^ (2 ^ 140 - 1) ^^^ 2 ^ i).testBit j = _
    rw [Nat.testBit_xor, Nat.testBit_xor, mask_bit hj, Nat.testBit_two_pow]
    by_cases hij : i = j
    · subst hij
      simp [rowR_irrefl i hi]
    · simp [hij]
  · show (rowR i).testBit j = _
    by_cases hij : i = j
    · subst hij
      simp [rowR_irrefl i hi]
    · simp [hij]

theorem bt_spec (i : ℕ) (hi : i < 140) (j : ℕ) (_ : j < 140) :
    mem (bt (code 149 i)) j = decide (j = i) := by
  rw [mem_eq, bt_row i hi, Nat.testBit_two_pow]
  exact decide_eq_decide.2 eq_comm

theorem up_spec (c : Bool) (i : ℕ) (hi : i < 140) (j : ℕ) (hj : j < 140) :
    mem (up c (code 149 i)) j = (decide (i ≤ j) && itemB c i j) := by
  rw [mem_eq, up_row c i hi, Nat.testBit_shiftLeft, ← it_spec c i hi j hj, mem_eq]
  by_cases hij : i ≤ j
  · rw [Nat.testBit_shiftRight, Nat.add_sub_cancel' hij]
  · simp [hij]

theorem cst_spec : ∀ c : Bool, ∀ j < 140, mem (cst c) j = (vt j == constCode c) := by
  decide +kernel

theorem cst_lt : ∀ c : Bool, cst c < 2 ^ (140 + 52) := by decide +kernel

theorem sigR_symm : ∀ p < 30, ∀ q < 30, (sigR p).testBit q = (sigR q).testBit p := by
  decide +kernel

theorem mem_full {i : ℕ} (hi : i < 140) : mem full i = true := by
  rw [mem, full, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true (by omega)

theorem full_lt : full < 2 ^ (140 + 52) := by decide +kernel

/-! ## The relations -/

/-- Joined in colour `c`, as a relation. -/
def adjP (c : Bool) (i j : ℕ) : Prop := adjB c i j = true

/-- Items of colour `c`, as a relation on the core vertices. -/
def itemP (c : Bool) (i j : ℕ) : Prop := i < 140 ∧ j < 140 ∧ itemB c i j = true

theorem adjB_symm (c : Bool) {i j : ℕ} (hi : i < 140) (hj : j < 140) :
    adjB c i j = adjB c j i := by
  rw [adjB, adjB, rowR_symm i hi j hj, bne_comm]

theorem sigB_symm (c : Bool) {p q : ℕ} (hp : p < 30) (hq : q < 30) :
    sigB c p q = sigB c q p := by
  rw [sigB, sigB, sigR_symm p hp q hq, bne_comm]

theorem itemB_self (c : Bool) (i : ℕ) : itemB c i i = (vt i == constCode c) := by
  simp [itemB]

theorem itemB_ne (c : Bool) {i j : ℕ} (h : i ≠ j) : itemB c i j =
    (decide (vt i < 30) && decide (vt j < 30) && adjB c i j && !sigB c (vt i) (vt j)) := by
  simp [itemB, h]

theorem itemP_symm (c : Bool) (i j : ℕ) (h : itemP c i j) : itemP c j i := by
  obtain ⟨hi, hj, h⟩ := h
  refine ⟨hj, hi, ?_⟩
  by_cases hij : i = j
  · subst hij
    exact h
  rw [itemB_ne c hij] at h
  rw [itemB_ne c (Ne.symm hij), adjB_symm c hj hi]
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  rw [sigB_symm c h.1.1.2 h.1.1.1]
  exact ⟨⟨⟨h.1.1.2, h.1.1.1⟩, h.1.2⟩, h.2⟩

/-- The tables serve both colours: the vertices that are not `c`-neighbours of `i` are its
neighbours in the other colour. -/
theorem core_good (c : Bool) : Good 149 (nb c) (nb !c) bt 140 (adjP c) where
  mem_row i hi j hj h := (nb_spec c i hi j hj).trans h
  mem_non i hi j hj h := by
    rw [nb_spec (!c) i hi j hj, adjB, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
    refine ⟨h.1, fun h' ↦ ?_⟩
    rw [adjP, adjB, Bool.and_eq_true, beq_iff_eq, h.2] at h'
    revert h'
    cases c <;> simp
  mem_bit := bt_spec
  bit_lt r := entry_lt 192 bitT r

/-! ## The checks -/

/-- `items c k P = true` means that no `c`-clique in `P` contains `k` pairwise disjoint items: for
each item `r s`, the common neighbours of `r` and `s` in `P` are checked for `k - 1` items. -/
def items (c : Bool) (k : ℕ) : ℕ → Bool :=
  Nat.rec (fun _ ↦ false)
    (fun _ sub P ↦ all 149 (fun r ↦ all 149 (fun s ↦
      strict (Nat.land (Nat.land (Nat.xor (Nat.xor P (bt r)) (bt s)) (nb c r)) (nb c s)) sub)
        256 (Nat.land (up c r) P)) 256 P) k

/-- The vertices `a, …, b - 1`. -/
def range (a b : ℕ) : ℕ := 2 ^ (b + 52) - 2 ^ (a + 52)

/-- The top level of `items c (k + 1) full`, for the items whose lower vertex is in `X`. -/
def itemsFrom (c : Bool) (k X : ℕ) : Bool :=
  all 149 (fun r ↦ all 149 (fun s ↦
    strict (Nat.land (Nat.land (Nat.xor (Nat.xor full (bt r)) (bt s)) (nb c r)) (nb c s))
      (items c k)) 256 (Nat.land (up c r) full)) 256 X

/-- No clique contains a triangle of items. -/
def triangles (c : Bool) : Bool :=
  all 149 (fun u ↦ all 149 (fun v ↦
    Nat.ble (Nat.land (Nat.land (it c u) (it c v)) (nb c u)) 0xfffffffffffff)
      256 (Nat.land (it c u) (nb c u))) 256 full

/-- No clique contains a pentagon `u v w x y` of items. -/
def pentagons (c : Bool) : Bool :=
  all 149 (fun u ↦ strict (Nat.land (it c u) (nb c u)) fun U ↦ all 149 (fun v ↦ all 149 (fun y ↦
    all 149 (fun w ↦
      Nat.ble (Nat.land (Nat.land (it c w) (it c y)) (Nat.land (nb c u) (nb c v))) 0xfffffffffffff)
      256 (Nat.land (Nat.land (it c v) (nb c v)) (Nat.land (nb c u) (nb c y))))
      256 (Nat.land U (nb c v))) 256 U) 256 full

theorem triangles_ok : ∀ c : Bool, triangles c = true := by decide +kernel

theorem pentagons_ok : ∀ c : Bool, pentagons c = true := by decide +kernel

/-- No red clique of the core contains two disjoint items. -/
theorem items_red : itemsFrom true 1 (range 0 140) = true := by decide +kernel

/-! No blue clique of the core contains three pairwise disjoint items. -/

theorem items_blue_1 : itemsFrom false 2 (range 0 26) = true := by decide +kernel

theorem items_blue_2 : itemsFrom false 2 (range 26 48) = true := by decide +kernel

theorem items_blue_3 : itemsFrom false 2 (range 48 140) = true := by decide +kernel

/-! ## What the checks say -/

variable {c : Bool} {K : Finset ℕ}

theorem items_succ (c : Bool) (k P : ℕ) : items c (k + 1) P =
    all 149 (fun r ↦ all 149 (fun s ↦
      strict (((P ^^^ bt r) ^^^ bt s) &&& nb c r &&& nb c s) (items c k))
        256 (up c r &&& P)) 256 P := rfl

/-- One step: if the clique contains the item `u v`, the check goes on with their common
neighbours. -/
theorem items_step {k P : ℕ} (sound : ∀ P' : ℕ, items c k P' = true → ∀ L : Finset ℕ,
      Clique 140 (adjP c) L → (∀ i ∈ L, mem P' i = true) → ¬Has (itemP c) k L)
    (hK : Clique 140 (adjP c) K) (hKP : ∀ i ∈ K, mem P i = true) {u v : ℕ} (hu : u ∈ K) (hv : v ∈ K)
    (hle : u ≤ v) (huv : itemP c u v)
    (h : all 149 (fun s ↦
      strict (((P ^^^ bt (code 149 u)) ^^^ bt s) &&& nb c (code 149 u) &&& nb c s) (items c k))
        256 (up c (code 149 u) &&& P) = true) :
    ¬Has (itemP c) k ((K.erase u).erase v) := by
  have h140u := hK.lt u hu
  have h140v := hK.lt v hv
  have h2 := all_sound 149 256 _ h v (by
    rw [mem_and, up_spec c u h140u v h140v, hKP v hv, huv.2.2]
    simpa using hle)
  rw [strict_eq] at h2
  refine sound _ h2 _
    (hK.subset ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))) fun j hj ↦ ?_
  simp only [Finset.mem_erase] at hj
  obtain ⟨hjv, hju, hjK⟩ := hj
  have h140j := hK.lt j hjK
  rw [mem_and, mem_and, mem_xor, mem_xor, bt_spec u h140u j h140j, bt_spec v h140v j h140j,
    nb_spec c u h140u j h140j, nb_spec c v h140v j h140j, hKP j hjK,
    hK.adj u hu j hjK (Ne.symm hju), hK.adj v hv j hjK (Ne.symm hjv)]
  simp [hjv, hju]

theorem items_sound (c : Bool) : ∀ k P : ℕ, items c k P = true →
    ∀ K : Finset ℕ, Clique 140 (adjP c) K → (∀ i ∈ K, mem P i = true) → ¬Has (itemP c) k K
  | 0, _, h, _, _, _ => absurd h Bool.false_ne_true
  | k + 1, P, h, K, hK, hKP => by
    rintro ⟨u, hu, v, hv, huv, hrest⟩
    wlog hle : u ≤ v generalizing u v
    · exact this v hv u hu (itemP_symm c u v huv) (by rwa [Finset.erase_right_comm]) (by omega)
    rw [items_succ] at h
    exact items_step (items_sound c k) hK hKP hu hv hle huv
      (all_sound 149 256 P h u (hKP u hu)) hrest

theorem mem_range {a b i : ℕ} (hab : a ≤ b) (ha : a ≤ i) (hb : i < b) :
    mem (range a b) i = true := by
  rw [mem, range, ← Nat.sub_add_cancel hab, show b - a + a + 52 = (b - a) + (a + 52) by omega,
    Nat.pow_add, ← Nat.sub_one_mul, Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one,
    decide_eq_true (show a + 52 ≤ i + 52 by omega),
    decide_eq_true (show i + 52 - (a + 52) < b - a by omega)]
  rfl

theorem itemsFrom_sound {k X : ℕ} (h : itemsFrom c k X = true) (hK : Clique 140 (adjP c) K)
    {u v : ℕ} (hu : u ∈ K) (hv : v ∈ K) (hle : u ≤ v) (huv : itemP c u v) (hX : mem X u = true) :
    ¬Has (itemP c) k ((K.erase u).erase v) :=
  items_step (items_sound c k) hK (fun i hi ↦ mem_full (hK.lt i hi)) hu hv hle huv
    (all_sound 149 256 X h u hX)

theorem no_two_red (hK : Clique 140 (adjP true) K) : ¬Has (itemP true) 2 K := by
  rintro ⟨u, hu, v, hv, huv, hrest⟩
  wlog hle : u ≤ v generalizing u v
  · exact this v hv u hu (itemP_symm true u v huv) (by rwa [Finset.erase_right_comm]) (by omega)
  exact itemsFrom_sound items_red hK hu hv hle huv
    (mem_range (by omega) (by omega) (hK.lt u hu)) hrest

theorem no_three_blue (hK : Clique 140 (adjP false) K) : ¬Has (itemP false) 3 K := by
  rintro ⟨u, hu, v, hv, huv, hrest⟩
  wlog hle : u ≤ v generalizing u v
  · exact this v hv u hu (itemP_symm false u v huv) (by rwa [Finset.erase_right_comm]) (by omega)
  have hu' := hK.lt u hu
  by_cases h1 : u < 26
  · exact itemsFrom_sound items_blue_1 hK hu hv hle huv
      (mem_range (by omega) (by omega) h1) hrest
  by_cases h2 : u < 48
  · exact itemsFrom_sound items_blue_2 hK hu hv hle huv
      (mem_range (by omega) (by omega) h2) hrest
  · exact itemsFrom_sound items_blue_3 hK hu hv hle huv
      (mem_range (by omega) (by omega) hu') hrest

theorem not_ble_of_mem {X i : ℕ} (h : mem X i = true) : Nat.ble X 0xfffffffffffff ≠ true :=
  fun h' ↦ by
    have h1 := le_of_mem h
    have h2 := Nat.le_of_ble_eq_true h'
    omega

theorem noTriangle (hK : Clique 140 (adjP c) K) : NoTriangle (itemP c) K := by
  intro u hu v hv w hw huv hvw huw i1 i2 i3
  have mu := hK.lt u hu
  have mv := hK.lt v hv
  have mw := hK.lt w hw
  have h1 := all_sound 149 256 full (triangles_ok c) u (mem_full mu)
  have h2 := all_sound 149 256 _ h1 v (by
    show mem (it c (code 149 u) &&& nb c (code 149 u)) v = true
    rw [mem_and, it_spec c u mu v mv, nb_spec c u mu v mv, i1.2.2, hK.adj u hu v hv huv]
    rfl)
  refine not_ble_of_mem (i := w) ?_ h2
  show mem (it c (code 149 u) &&& it c (code 149 v) &&& nb c (code 149 u)) w = true
  rw [mem_and, mem_and, it_spec c u mu w mw, it_spec c v mv w mw, nb_spec c u mu w mw, i3.2.2,
    i2.2.2, hK.adj u hu w hw huw]
  rfl

theorem noPentagon (hK : Clique 140 (adjP c) K) : NoPentagon (itemP c) K := by
  intro u hu v hv w hw x hx y hy hnd i1 i2 i3 i4 i5
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨huv, huw, hux, huy⟩, ⟨hvw, hvx, hvy⟩, ⟨hwx, hwy⟩, hxy, -⟩ := hnd
  have mu := hK.lt u hu
  have mv := hK.lt v hv
  have mw := hK.lt w hw
  have mx := hK.lt x hx
  have my := hK.lt y hy
  have h1 := all_sound 149 256 full (pentagons_ok c) u (mem_full mu)
  rw [strict_eq] at h1
  have h2 := all_sound 149 256 _ h1 v (by
    show mem (it c (code 149 u) &&& nb c (code 149 u)) v = true
    rw [mem_and, it_spec c u mu v mv, nb_spec c u mu v mv, i1.2.2, hK.adj u hu v hv huv]
    rfl)
  have h3 := all_sound 149 256 _ h2 y (by
    show mem (it c (code 149 u) &&& nb c (code 149 u) &&& nb c (code 149 v)) y = true
    rw [mem_and, mem_and, it_spec c u mu y my, nb_spec c u mu y my, nb_spec c v mv y my,
      (itemP_symm c y u i5).2.2, hK.adj u hu y hy huy, hK.adj v hv y hy hvy]
    rfl)
  have h4 := all_sound 149 256 _ h3 w (by
    show mem (it c (code 149 v) &&& nb c (code 149 v) &&&
      (nb c (code 149 u) &&& nb c (code 149 y))) w = true
    rw [mem_and, mem_and, mem_and, it_spec c v mv w mw, nb_spec c v mv w mw, nb_spec c u mu w mw,
      nb_spec c y my w mw, i2.2.2, hK.adj v hv w hw hvw, hK.adj u hu w hw huw,
      hK.adj y hy w hw (Ne.symm hwy)]
    rfl)
  refine not_ble_of_mem (i := x) ?_ h4
  show mem (it c (code 149 w) &&& it c (code 149 y) &&&
    (nb c (code 149 u) &&& nb c (code 149 v))) x = true
  rw [mem_and, mem_and, mem_and, it_spec c w mw x mx, it_spec c y my x mx, nb_spec c u mu x mx,
    nb_spec c v mv x mx, i3.2.2, (itemP_symm c x y i4).2.2, hK.adj u hu x hx hux,
    hK.adj v hv x hx hvx]
  rfl

/-- How many vertices may have to be deleted: one for red, two for blue. -/
def loss : Bool → ℕ
  | true => 1
  | false => 2

/-- After deleting at most `loss c` vertices, a `c`-clique of the core has no items. -/
theorem cover (hK : Clique 140 (adjP c) K) :
    ∃ S ⊆ K, K.card ≤ S.card + loss c ∧ ∀ i ∈ S, ∀ j ∈ S, ¬itemP c i j := by
  cases c
  · exact cover_two (itemP_symm false) (no_three_blue hK) (noTriangle hK) (noPentagon hK)
  · exact cover_one (itemP_symm true) (no_two_red hK) (noTriangle hK)

end R1213
end RamseyIncrement
