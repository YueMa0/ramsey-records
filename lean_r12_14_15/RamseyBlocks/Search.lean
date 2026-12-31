/-
A clique search on bitsets that is cheap for the kernel, and its soundness.
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Bitwise

@[expose] public section

/-!
# A clique search for the kernel

The proof needs a few exhaustive clique searches.  The kernel carries them out by evaluating a
Boolean function (`decide +kernel`); no compiled code is trusted.  The search is the usual one:
colour the candidates greedily with `t - 1` colours; a clique with `t` vertices contains a vertex
that is left over, so it is enough to branch on those.  Three things make it cheap for the kernel:

* The kernel has fast arithmetic for `Nat.land`, `Nat.xor`, `Nat.mod` and so on, but not for
  `Nat.log2`.  So the search always takes the lowest element of a set, with `X &&& (X - 1)`, and
  does not compute its position `i`.  Rows are looked up by the code `2 ^ i % p`, where `p` is a
  small prime for which these codes are different.
* The kernel evaluates lazily.  `strict` makes it evaluate a number before the number is used.
* The kernel hashes a numeral by its lowest 64 bits.  Taking lowest elements first clears just
  these bits, and most of the sets would collide.  So vertex `i` is bit `i + 52` of a set, and the
  lowest 52 bits are a tag.  Removing a vertex changes the tag by a fixed random number (it is part
  of the table `bit`).  Nothing in the proof refers to the tag.
-/

namespace RamseyBlocks
namespace Search

/-! ## The search -/

/-- `f n`, where the kernel evaluates `n` first. -/
def strict {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  Nat.rec (f 0) (fun m _ ↦ f (Nat.succ m)) n

/-- Vertex `i` belongs to the set `X`. -/
def mem (X i : ℕ) : Bool := X.testBit (i + 52)

/-- The code of vertex `i`. -/
def code (p i : ℕ) : ℕ := 2 ^ (i + 52) % p

/-- Entry number `r` of the table `T`, whose entries have `w` bits. -/
def entry (w T r : ℕ) : ℕ := Nat.land (Nat.shiftRight T (Nat.mul w r)) (Nat.sub (Nat.pow 2 w) 1)

variable (p : ℕ) (row non bit : ℕ → ℕ)

/-- One colour class.  Take the lowest vertex of `Q`, remove it from `U`, keep in `Q` only
vertices that are not adjacent to it, and repeat, at most `f` times.  The value is what is left of
`U`. -/
def colour (f : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (fun _ U ↦ U)
    (fun _ next Q U ↦ Bool.rec U
      (strict (Nat.land Q (Nat.sub Q 0x10000000000000)) fun Q' ↦
        strict (Nat.mod (Nat.xor Q Q') p) fun r ↦
          next (Nat.land Q' (non r)) (Nat.xor U (bit r)))
      (Nat.ble 0x10000000000000 Q)) f

/-- What is left of `U` after `c` colour classes. -/
def left (c : ℕ) : ℕ → ℕ :=
  Nat.rec (fun U ↦ U)
    (fun _ next U ↦ strict U fun U ↦
      Bool.rec U (next (colour p non bit 1024 U U)) (Nat.ble 0x10000000000000 U)) c

/-- For every vertex `i` of `B`, lowest first: check `sub` on the neighbours of `i` in `R`, then
remove `i` from `R`. -/
def branch (sub : ℕ → Bool) (f : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (fun _ _ ↦ false)
    (fun _ next R B ↦ Bool.rec true
      (strict (Nat.mod (Nat.xor B (Nat.land B (Nat.sub B 0x10000000000000))) p) fun r ↦
        Bool.rec false
          (strict (Nat.xor R (bit r)) fun R' ↦ strict (Nat.xor B (bit r)) fun B' ↦ next R' B')
          (sub (Nat.land R (row r))))
      (Nat.ble 0x10000000000000 B)) f

/-- `noClique t P = true` means that `P` contains no clique with `t` vertices. -/
def noClique (t : ℕ) : ℕ → Bool :=
  Nat.rec (fun _ ↦ false)
    (fun c sub P ↦ strict P fun P ↦ strict (left p non bit c P) fun B ↦
      branch p row bit sub 1024 P B) t

/-- The part of a search in which the first vertex of `B` in the clique is a position in `[a, b)`:
such a clique, a subset of `P`, has at most `t` vertices. -/
def chunk (t P B a b : ℕ) : Bool :=
  branch p row bit (noClique p row non bit t) 1024 (P ^^^ (B &&& (2 ^ (a + 52) - 1)))
    ((B &&& (2 ^ (b + 52) - 1)) ^^^ (B &&& (2 ^ (a + 52) - 1)))

/-- The part of the search `noClique (t + 1) P` in which the first vertex that is branched on is a
position in `[a, b)`. -/
def piece (t P a b : ℕ) : Bool :=
  strict P fun P ↦ strict (left p non bit t P) fun B ↦ chunk p row non bit t P B a b

/-- `test` holds for the codes of all vertices of `X`. -/
def all (test : ℕ → Bool) (f : ℕ) : ℕ → Bool :=
  Nat.rec (fun _ ↦ false)
    (fun _ next X ↦ Bool.rec true
      (strict (Nat.land X (Nat.sub X 0x10000000000000)) fun X' ↦
        strict (Nat.mod (Nat.xor X X') p) fun r ↦ Bool.rec false (next X') (test r))
      (Nat.ble 0x10000000000000 X)) f

/-! ## Unfolding -/

theorem strict_eq {α : Type} (n : ℕ) (f : ℕ → α) : strict n f = f n := by cases n <;> rfl

theorem ble_true {X : ℕ} (h : 0x10000000000000 ≤ X) : Nat.ble 0x10000000000000 X = true :=
  Nat.ble_eq_true_of_le h

theorem ble_false {X : ℕ} (h : ¬0x10000000000000 ≤ X) : Nat.ble 0x10000000000000 X = false := by
  rw [← Bool.not_eq_true]
  exact fun h' ↦ h (Nat.le_of_ble_eq_true h')

theorem colour_succ (f Q U : ℕ) (h : 0x10000000000000 ≤ Q) :
    colour p non bit (f + 1) Q U =
      colour p non bit f
        ((Q &&& (Q - 0x10000000000000)) &&&
          non ((Q ^^^ (Q &&& (Q - 0x10000000000000))) % p))
        (U ^^^ bit ((Q ^^^ (Q &&& (Q - 0x10000000000000))) % p)) := by
  have e : colour p non bit (f + 1) Q U = @Bool.rec (fun _ ↦ ℕ) U
      (strict (Q &&& (Q - 0x10000000000000)) fun Q' ↦ strict ((Q ^^^ Q') % p) fun r ↦
        colour p non bit f (Q' &&& non r) (U ^^^ bit r)) (Nat.ble 0x10000000000000 Q) := rfl
  rw [e, ble_true h, strict_eq, strict_eq]

theorem colour_empty (f Q U : ℕ) (h : ¬0x10000000000000 ≤ Q) :
    colour p non bit (f + 1) Q U = U := by
  have e : colour p non bit (f + 1) Q U = @Bool.rec (fun _ ↦ ℕ) U
      (strict (Q &&& (Q - 0x10000000000000)) fun Q' ↦ strict ((Q ^^^ Q') % p) fun r ↦
        colour p non bit f (Q' &&& non r) (U ^^^ bit r)) (Nat.ble 0x10000000000000 Q) := rfl
  rw [e, ble_false h]

theorem left_step (c U : ℕ) : left p non bit (c + 1) U = @Bool.rec (fun _ ↦ ℕ) U
    (left p non bit c (colour p non bit 1024 U U)) (Nat.ble 0x10000000000000 U) :=
  strict_eq U fun U ↦ @Bool.rec (fun _ ↦ ℕ) U (left p non bit c (colour p non bit 1024 U U))
    (Nat.ble 0x10000000000000 U)

theorem left_succ (c U : ℕ) (h : 0x10000000000000 ≤ U) :
    left p non bit (c + 1) U = left p non bit c (colour p non bit 1024 U U) := by
  rw [left_step, ble_true h]

theorem left_empty (c U : ℕ) (h : ¬0x10000000000000 ≤ U) : left p non bit (c + 1) U = U := by
  rw [left_step, ble_false h]

theorem branch_succ (sub : ℕ → Bool) (f R B : ℕ) (h : 0x10000000000000 ≤ B) :
    branch p row bit sub (f + 1) R B =
      (sub (R &&& row ((B ^^^ (B &&& (B - 0x10000000000000))) % p)) &&
        branch p row bit sub f (R ^^^ bit ((B ^^^ (B &&& (B - 0x10000000000000))) % p))
          (B ^^^ bit ((B ^^^ (B &&& (B - 0x10000000000000))) % p))) := by
  have e : branch p row bit sub (f + 1) R B = @Bool.rec (fun _ ↦ Bool) true
      (strict ((B ^^^ (B &&& (B - 0x10000000000000))) % p) fun r ↦ @Bool.rec (fun _ ↦ Bool) false
        (strict (R ^^^ bit r) fun R' ↦ strict (B ^^^ bit r) fun B' ↦ branch p row bit sub f R' B')
        (sub (R &&& row r))) (Nat.ble 0x10000000000000 B) := rfl
  rw [e, ble_true h, strict_eq, strict_eq, strict_eq]
  cases sub (R &&& row ((B ^^^ (B &&& (B - 0x10000000000000))) % p)) <;> rfl

theorem noClique_succ (t P : ℕ) :
    noClique p row non bit (t + 1) P =
      branch p row bit (noClique p row non bit t) 1024 P (left p non bit t P) := by
  have e : noClique p row non bit (t + 1) P = strict P fun P ↦ strict (left p non bit t P) fun B ↦
      branch p row bit (noClique p row non bit t) 1024 P B := rfl
  rw [e, strict_eq, strict_eq]

theorem all_succ (test : ℕ → Bool) (f X : ℕ) (h : 0x10000000000000 ≤ X) :
    all p test (f + 1) X =
      (test ((X ^^^ (X &&& (X - 0x10000000000000))) % p) &&
        all p test f (X &&& (X - 0x10000000000000))) := by
  have e : all p test (f + 1) X = @Bool.rec (fun _ ↦ Bool) true
      (strict (X &&& (X - 0x10000000000000)) fun X' ↦ strict ((X ^^^ X') % p) fun r ↦
        @Bool.rec (fun _ ↦ Bool) false (all p test f X') (test r))
      (Nat.ble 0x10000000000000 X) := rfl
  rw [e, ble_true h, strict_eq, strict_eq]
  cases test ((X ^^^ (X &&& (X - 0x10000000000000))) % p) <;> rfl

/-! ## The lowest vertex -/

/-- `S &&& (S - 1)` is `S` without its lowest bit. -/
theorem exists_lowest (S : ℕ) (h : S ≠ 0) : ∃ i, S.testBit i = true ∧
    ∀ j, (S &&& (S - 1)).testBit j = (S.testBit j && decide (j ≠ i)) := by
  induction S using Nat.strong_induction_on with
  | _ S ih =>
    rcases Nat.even_or_odd' S with ⟨T, rfl | rfl⟩
    · have hT : T ≠ 0 := by rintro rfl; exact h rfl
      obtain ⟨i, hi, hall⟩ := ih T (by omega) hT
      have h1 : 2 * T / 2 = T := by omega
      have h2 : (2 * T - 1) / 2 = T - 1 := by omega
      refine ⟨i + 1, ?_, fun j ↦ ?_⟩
      · rw [Nat.testBit_succ, h1]
        exact hi
      · cases j with
        | zero => simp [Nat.testBit_zero]
        | succ j =>
          rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ, h1, h2, ← Nat.testBit_and,
            hall j]
          simp
    · have h1 : (2 * T + 1) / 2 = T := by omega
      have h2 : (2 * T + 1 - 1) / 2 = T := by omega
      refine ⟨0, by simp [Nat.testBit_zero], fun j ↦ ?_⟩
      cases j with
      | zero => simp [Nat.testBit_zero]
      | succ j =>
        rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ, h1, h2]
        simp

/-- A nonempty set has a vertex `i` such that `X &&& (X - 2 ^ 52)` is `X` without `i`. -/
theorem lowest {X : ℕ} (h : 0x10000000000000 ≤ X) : ∃ i, mem X i = true ∧
    X ^^^ (X &&& (X - 0x10000000000000)) = 2 ^ (i + 52) ∧
    ∀ j, mem (X &&& (X - 0x10000000000000)) j = (mem X j && decide (j ≠ i)) := by
  obtain ⟨S, L, hS, hL, rfl⟩ : ∃ S L, S ≠ 0 ∧ L < 2 ^ 52 ∧ X = 2 ^ 52 * S + L :=
    ⟨X / 2 ^ 52, X % 2 ^ 52, by omega, Nat.mod_lt _ (Nat.two_pow_pos 52), by omega⟩
  have hsub : 2 ^ 52 * S + L - 0x10000000000000 = 2 ^ 52 * (S - 1) + L := by omega
  rw [hsub]
  obtain ⟨i, hi, hall⟩ := exists_lowest S hS
  have bitS : ∀ (A j : ℕ), (2 ^ 52 * A + L).testBit (j + 52) = A.testBit j := fun A j ↦ by
    rw [Nat.testBit_two_pow_mul_add _ hL, ite_eq_right (by omega), Nat.add_sub_cancel]
  have hand : ∀ j, mem ((2 ^ 52 * S + L) &&& (2 ^ 52 * (S - 1) + L)) j =
      (mem (2 ^ 52 * S + L) j && decide (j ≠ i)) := fun j ↦ by
    rw [mem, mem, Nat.testBit_and, bitS, bitS, ← Nat.testBit_and, hall j]
  refine ⟨i, by rw [mem, bitS]; exact hi, ?_, hand⟩
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases hk : k < 52
  · rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ hL, Nat.testBit_two_pow_mul_add _ hL,
      ite_eq_left hk, ite_eq_left hk]
    have : i + 52 ≠ k := by omega
    simp [this]
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 52 := ⟨k - 52, by omega⟩
    have := hand j
    rw [mem, mem] at this
    rw [this, bitS]
    by_cases hji : j = i
    · subst hji
      simp [hi]
    · have : ¬i = j := fun h ↦ hji h.symm
      simp [hji, this]

/-- A vertex is a position below `n` if the set has no higher bits. -/
theorem lt_of_mem {n X i : ℕ} (hX : X < 2 ^ (n + 52)) (h : mem X i = true) : i < n := by
  by_contra hi
  have : X < 2 ^ (i + 52) := hX.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
  rw [mem, Nat.testBit_lt_two_pow this] at h
  exact Bool.false_ne_true h

theorem le_of_mem {X i : ℕ} (h : mem X i = true) : 0x10000000000000 ≤ X := by
  by_contra hX
  have : X < 2 ^ (i + 52) := by
    calc X < 2 ^ 52 := by omega
      _ ≤ 2 ^ (i + 52) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [mem, Nat.testBit_lt_two_pow this] at h
  exact Bool.false_ne_true h

theorem mem_and (X Y i : ℕ) : mem (X &&& Y) i = (mem X i && mem Y i) := Nat.testBit_and X Y _

theorem mem_xor (X Y i : ℕ) : mem (X ^^^ Y) i = (mem X i ^^ mem Y i) := Nat.testBit_xor X Y _

theorem entry_lt (w T r : ℕ) : entry w T r < 2 ^ w :=
  Nat.lt_of_le_of_lt Nat.and_le_right (Nat.sub_lt (Nat.two_pow_pos w) Nat.one_pos)

/-- `all` really checks all vertices. -/
theorem all_sound {test : ℕ → Bool} : ∀ (f X : ℕ), all p test f X = true →
    ∀ i, mem X i = true → test (code p i) = true
  | 0, X, h, _, _ => absurd h Bool.false_ne_true
  | f + 1, X, h, i, hi => by
    have hX := le_of_mem hi
    rw [all_succ p test f X hX, Bool.and_eq_true] at h
    obtain ⟨i₀, -, hbit, hrest⟩ := lowest hX
    rw [hbit] at h
    by_cases hii : i = i₀
    · rw [hii]
      exact h.1
    · apply all_sound f _ h.2
      rw [hrest, hi]
      simpa using hii

/-! ## Soundness -/

/-- What the tables must satisfy, for a graph `adj` on the vertices `0, …, n - 1`. -/
structure Good (n : ℕ) (adj : ℕ → ℕ → Prop) : Prop where
  mem_row : ∀ i < n, ∀ j < n, adj i j → mem (row (code p i)) j = true
  mem_non : ∀ i < n, ∀ j < n, mem (non (code p i)) j = true → i ≠ j ∧ ¬adj i j
  mem_bit : ∀ i < n, ∀ j < n, mem (bit (code p i)) j = decide (j = i)
  bit_lt : ∀ r, bit r < 2 ^ (n + 52)

variable {p row non bit} {n : ℕ} {adj : ℕ → ℕ → Prop}

/-- `K` is a clique of the graph `adj` on the vertices `0, …, n - 1`. -/
structure Clique (n : ℕ) (adj : ℕ → ℕ → Prop) (K : Finset ℕ) : Prop where
  lt : ∀ i ∈ K, i < n
  adj : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → adj i j

theorem Clique.subset {K L : Finset ℕ} (h : Clique n adj K) (hL : L ⊆ K) : Clique n adj L :=
  ⟨fun i hi ↦ h.lt i (hL hi), fun i hi j hj ↦ h.adj i (hL hi) j (hL hj)⟩

/-- The number of vertices of `K` in the set `X`. -/
def cnt (K : Finset ℕ) (X : ℕ) : ℕ := (K.filter fun i ↦ mem X i = true).card

theorem cnt_congr {K : Finset ℕ} {X Y : ℕ} (h : ∀ i ∈ K, mem X i = mem Y i) :
    cnt K X = cnt K Y := by
  unfold cnt
  congr 1
  exact Finset.filter_congr fun i hi ↦ by rw [h i hi]

/-- A colour class contains at most one vertex of a clique `K`; and if `K` does not meet `Q`, it
contains none. -/
theorem colour_spec (g : Good p row non bit n adj) {K : Finset ℕ} (hK : Clique n adj K) :
    ∀ f Q U : ℕ, Q < 2 ^ (n + 52) → U < 2 ^ (n + 52) →
      colour p non bit f Q U < 2 ^ (n + 52) ∧
      ((∀ i ∈ K, mem Q i = false) → ∀ i ∈ K, mem (colour p non bit f Q U) i = mem U i) ∧
      cnt K U ≤ cnt K (colour p non bit f Q U) + 1
  | 0, Q, U, _, hU => ⟨hU, fun _ _ _ ↦ rfl, Nat.le_succ _⟩
  | f + 1, Q, U, hQ, hU => by
    by_cases h : 0x10000000000000 ≤ Q
    · rw [colour_succ p non bit f Q U h]
      obtain ⟨i₀, hi₀, hbit, hrest⟩ := lowest h
      rw [hbit]
      have hn := lt_of_mem hQ hi₀
      have hQ₁ : (Q &&& (Q - 0x10000000000000)) &&& non (code p i₀) < 2 ^ (n + 52) :=
        (Nat.and_le_left.trans Nat.and_le_left).trans_lt hQ
      have hU₁ : U ^^^ bit (code p i₀) < 2 ^ (n + 52) := Nat.xor_lt_two_pow hU (g.bit_lt _)
      obtain ⟨h1, h2, h3⟩ := colour_spec g hK f _ _ hQ₁ hU₁
      have hUbit : ∀ i ∈ K, i ≠ i₀ → mem (U ^^^ bit (code p i₀)) i = mem U i := fun i hi hne ↦ by
        rw [mem_xor, g.mem_bit i₀ hn i (hK.lt i hi)]
        simp [hne]
      refine ⟨h1, fun hKQ i hi ↦ ?_, ?_⟩
      · have hne : ∀ i ∈ K, i ≠ i₀ := fun i hi e ↦ by
          have := hKQ i hi
          rw [e, hi₀] at this
          exact Bool.false_ne_true this.symm
        have := h2 (fun i hi ↦ by rw [mem_and, hrest, hKQ i hi]; rfl) i hi
        exact this.trans (hUbit i hi (hne i hi))
      · by_cases hiK : i₀ ∈ K
        · -- the rest of the class avoids `K`
          have h2' := h2 fun i hi ↦ by
            by_contra hmem
            rw [Bool.not_eq_false, mem_and, Bool.and_eq_true] at hmem
            obtain ⟨hne, hnadj⟩ := g.mem_non i₀ hn i (hK.lt i hi) hmem.2
            exact hnadj (hK.adj i₀ hiK i hi hne)
          have h4 : cnt K U ≤ cnt K (U ^^^ bit (code p i₀)) + 1 := by
            unfold cnt
            refine (Finset.card_le_card (t := insert i₀
              (K.filter fun i ↦ mem (U ^^^ bit (code p i₀)) i = true)) fun i hi ↦ ?_).trans
              (Finset.card_insert_le _ _)
            rw [Finset.mem_filter] at hi
            rw [Finset.mem_insert, Finset.mem_filter]
            by_cases hne : i = i₀
            · exact Or.inl hne
            · exact Or.inr ⟨hi.1, by rw [hUbit i hi.1 hne]; exact hi.2⟩
          exact h4.trans (Nat.add_le_add_right (cnt_congr h2').ge 1)
        · have h4 : cnt K U = cnt K (U ^^^ bit (code p i₀)) :=
            cnt_congr fun i hi ↦ (hUbit i hi fun e ↦ hiK (e ▸ hi)).symm
          exact h4.le.trans h3
    · rw [colour_empty p non bit f Q U h]
      exact ⟨hU, fun _ _ _ ↦ rfl, Nat.le_succ _⟩

/-- `c` colour classes contain at most `c` vertices of a clique. -/
theorem left_spec (g : Good p row non bit n adj) {K : Finset ℕ} (hK : Clique n adj K) :
    ∀ c U : ℕ, U < 2 ^ (n + 52) →
      left p non bit c U < 2 ^ (n + 52) ∧ cnt K U ≤ cnt K (left p non bit c U) + c
  | 0, U, hU => ⟨hU, le_rfl⟩
  | c + 1, U, hU => by
    by_cases h : 0x10000000000000 ≤ U
    · rw [left_succ p non bit c U h]
      obtain ⟨h1, -, h2⟩ := colour_spec g hK 1024 U U hU hU
      obtain ⟨h3, h4⟩ := left_spec g hK c _ h1
      exact ⟨h3, by omega⟩
    · rw [left_empty p non bit c U h]
      exact ⟨hU, by omega⟩

/-- If `branch` succeeds and `K` is a clique in `R` that meets `B`, then `sub` holds on a set that
contains all but one of the vertices of `K`. -/
theorem branch_spec (g : Good p row non bit n adj) {K : Finset ℕ} (hK : Clique n adj K)
    {sub : ℕ → Bool} : ∀ f R B : ℕ, R < 2 ^ (n + 52) → B < 2 ^ (n + 52) →
      branch p row bit sub f R B = true → (∀ i ∈ K, mem R i = true) →
      (∃ i ∈ K, mem B i = true) →
      ∃ i ∈ K, ∃ X < 2 ^ (n + 52), sub X = true ∧ ∀ j ∈ K, j ≠ i → mem X j = true
  | 0, _, _, _, _, h, _, _ => absurd h Bool.false_ne_true
  | f + 1, R, B, hR, hB, h, hKR, ⟨i, hi, hiB⟩ => by
    have hB' := le_of_mem hiB
    rw [branch_succ p row bit sub f R B hB', Bool.and_eq_true] at h
    obtain ⟨i₀, hi₀, hbit, -⟩ := lowest hB'
    rw [hbit] at h
    have hn := lt_of_mem hB hi₀
    by_cases hiK : i₀ ∈ K
    · refine ⟨i₀, hiK, _, Nat.and_le_left.trans_lt hR, h.1, fun j hj hne ↦ ?_⟩
      rw [mem_and, hKR j hj, Bool.true_and]
      exact g.mem_row i₀ hn j (hK.lt j hj) (hK.adj i₀ hiK j hj hne.symm)
    · have hbit' : ∀ X, ∀ j ∈ K, mem (X ^^^ bit (2 ^ (i₀ + 52) % p)) j = mem X j :=
        fun X j hj ↦ by
          have := g.mem_bit i₀ hn j (hK.lt j hj)
          rw [code] at this
          have hne : j ≠ i₀ := fun e ↦ hiK (e ▸ hj)
          rw [mem_xor, this]
          simp [hne]
      exact branch_spec g hK f _ _ (Nat.xor_lt_two_pow hR (g.bit_lt _))
        (Nat.xor_lt_two_pow hB (g.bit_lt _)) h.2 (fun j hj ↦ (hbit' R j hj).trans (hKR j hj))
        ⟨i, hi, (hbit' B i hi).trans hiB⟩

/-- **Soundness of the search.** -/
theorem noClique_sound (g : Good p row non bit n adj) : ∀ t P : ℕ, P < 2 ^ (n + 52) →
    noClique p row non bit t P = true → ∀ K : Finset ℕ, Clique n adj K →
      (∀ i ∈ K, mem P i = true) → K.card < t
  | 0, _, _, h, _, _, _ => absurd h Bool.false_ne_true
  | t + 1, P, hP, h, K, hK, hKP => by
    rw [noClique_succ] at h
    obtain ⟨hB, hcnt⟩ := left_spec g hK t P hP
    have hall : cnt K P = K.card := by
      unfold cnt
      rw [Finset.filter_true_of_mem hKP]
    by_contra hcard
    have hpos : 0 < cnt K (left p non bit t P) := by omega
    obtain ⟨i, hi⟩ := Finset.card_pos.1 hpos
    rw [Finset.mem_filter] at hi
    obtain ⟨i, hi, X, hX, hsub, hKX⟩ := branch_spec g hK 1024 P _ hP hB h hKP ⟨i, hi⟩
    have := noClique_sound g t X hX hsub (K.erase i) (hK.subset (Finset.erase_subset _ _))
      fun j hj ↦ hKX j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)
    rw [Finset.card_erase_of_mem hi] at this
    omega

/-- A search in parts: if cliques that meet `B` below `a` are done, and the part `[a, b)` succeeds,
then cliques that meet `B` below `b` are done. -/
theorem chunk_sound (g : Good p row non bit n adj) {t P B a b : ℕ} (hP : P < 2 ^ (n + 52))
    (hB : B < 2 ^ (n + 52)) (h : chunk p row non bit t P B a b = true)
    (done : ∀ K : Finset ℕ, Clique n adj K → (∀ i ∈ K, mem P i = true) →
      (∃ i ∈ K, mem B i = true ∧ i < a) → K.card ≤ t)
    (K : Finset ℕ) (hK : Clique n adj K) (hKP : ∀ i ∈ K, mem P i = true)
    (hKB : ∃ i ∈ K, mem B i = true ∧ i < b) : K.card ≤ t := by
  by_cases hlow : ∃ i ∈ K, mem B i = true ∧ i < a
  · exact done K hK hKP hlow
  push Not at hlow
  have hmask : ∀ c i, mem (B &&& (2 ^ (c + 52) - 1)) i = (mem B i && decide (i < c)) := fun c i ↦ by
    rw [mem_and, mem, mem, Nat.testBit_two_pow_sub_one]
    simp
  have hzero : ∀ i ∈ K, mem (B &&& (2 ^ (a + 52) - 1)) i = false := fun i hi ↦ by
    rw [hmask]
    cases hBi : mem B i
    · rfl
    · simpa using hlow i hi hBi
  obtain ⟨i, hi, hiB, hib⟩ := hKB
  obtain ⟨i, hi, X, hX, hsub, hKX⟩ := branch_spec g hK 1024 _ _
    (Nat.xor_lt_two_pow hP (Nat.and_le_left.trans_lt hB))
    (Nat.xor_lt_two_pow (Nat.and_le_left.trans_lt hB) (Nat.and_le_left.trans_lt hB)) h
    (fun j hj ↦ by rw [mem_xor, hzero j hj, hKP j hj]; rfl)
    ⟨i, hi, by rw [mem_xor, hzero i hi, hmask, hiB]; simpa using hib⟩
  have := noClique_sound g t X hX hsub (K.erase i) (hK.subset (Finset.erase_subset _ _))
    fun j hj ↦ hKX j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)
  rw [Finset.card_erase_of_mem hi] at this
  omega

/-- Cliques in `P` that contain a vertex to branch on below `x` have at most `t` vertices. -/
def Below (p : ℕ) (non bit : ℕ → ℕ) (n : ℕ) (adj : ℕ → ℕ → Prop) (t P x : ℕ) : Prop :=
  ∀ K : Finset ℕ, Clique n adj K → (∀ i ∈ K, mem P i = true) →
    (∃ i ∈ K, mem (left p non bit t P) i = true ∧ i < x) → K.card ≤ t

theorem below_zero (t P : ℕ) : Below p non bit n adj t P 0 :=
  fun _ _ _ ⟨_, _, _, hi⟩ ↦ absurd hi (Nat.not_lt_zero _)

theorem below_step (g : Good p row non bit n adj) {t P a b : ℕ} (hP : P < 2 ^ (n + 52))
    (h : piece p row non bit t P a b = true) (done : Below p non bit n adj t P a) :
    Below p non bit n adj t P b := by
  intro K hK hKP hKB
  have hB : left p non bit t P < 2 ^ (n + 52) := (left_spec g (K := ∅) ⟨by simp, by simp⟩ t P hP).1
  have h' : chunk p row non bit t P (left p non bit t P) a b = true := by
    rwa [piece, strict_eq, strict_eq] at h
  exact chunk_sound g hP hB h' done K hK hKP hKB

/-- All parts together: a clique in `P` has at most `t` vertices. -/
theorem below_all (g : Good p row non bit n adj) {t P : ℕ} (hP : P < 2 ^ (n + 52))
    (done : Below p non bit n adj t P n) (K : Finset ℕ) (hK : Clique n adj K)
    (hKP : ∀ i ∈ K, mem P i = true) : K.card ≤ t := by
  by_contra hcard
  obtain ⟨-, hcnt⟩ := left_spec g hK t P hP
  have hall : cnt K P = K.card := by
    unfold cnt
    rw [Finset.filter_true_of_mem hKP]
  have hpos : 0 < cnt K (left p non bit t P) := by omega
  obtain ⟨i, hi⟩ := Finset.card_pos.1 hpos
  rw [Finset.mem_filter] at hi
  exact hcard (done K hK hKP ⟨i, hi.1, hi.2, hK.lt i hi.1⟩)

/-! ## Sets of positions -/

theorem mem_eq (X j : ℕ) : mem X j = (X >>> 52).testBit j := by
  rw [mem, Nat.testBit_shiftRight, Nat.add_comm]

/-- The positions `x, …, y - 1`. -/
def range (x y : ℕ) : ℕ := 2 ^ (y + 52) - 2 ^ (x + 52)

theorem mem_range {x y i : ℕ} (hx : x ≤ i) (hy : i < y) : mem (range x y) i = true := by
  rw [mem, range, ← Nat.sub_add_cancel (show x ≤ y by omega),
    show y - x + x + 52 = (y - x) + (x + 52) by omega, Nat.pow_add, ← Nat.sub_one_mul,
    Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one,
    decide_eq_true (show x + 52 ≤ i + 52 by omega),
    decide_eq_true (show i + 52 - (x + 52) < y - x by omega)]
  rfl

theorem range_lt {x y n : ℕ} (hy : y ≤ n) : range x y < 2 ^ (n + 52) :=
  (Nat.sub_lt (Nat.two_pow_pos _) (Nat.two_pow_pos _)).trans_le
    (Nat.pow_le_pow_right (by omega) (by omega))

/-! ## Searches by the first vertex of the clique -/

/-- `test i` holds for `x ≤ i < y`. -/
abbrev Rows (test : ℕ → Bool) (x y : ℕ) : Prop := ∀ i < y, x ≤ i → test i = true

theorem Rows.trans {test : ℕ → Bool} {x y z : ℕ} (h₁ : Rows test x y) (h₂ : Rows test y z) :
    Rows test x z := fun i hi hx ↦
  if hy : i < y then h₁ i hy hx else h₂ i hi (Nat.not_lt.1 hy)

/-- The neighbours of `i` above `i`. -/
def above (p : ℕ) (row : ℕ → ℕ) (n i : ℕ) : ℕ := row (code p i) &&& range (i + 1) n

/-- The part of the search for a clique with `t + 1` vertices in `above i` in which the first vertex
to branch on is in `[x, y)`. -/
def rowPiece (p : ℕ) (row non bit : ℕ → ℕ) (n t x y i : ℕ) : Bool :=
  piece p row non bit t (above p row n i) x y

/-- Cliques in `above i` have at most `t` vertices, for `x ≤ i < y`. -/
def Done (p : ℕ) (row non bit : ℕ → ℕ) (n : ℕ) (adj : ℕ → ℕ → Prop) (t x y : ℕ) : Prop :=
  ∀ i, x ≤ i → i < y → Below p non bit n adj t (above p row n i) n

theorem Done.trans {t x y z : ℕ} (h₁ : Done p row non bit n adj t x y)
    (h₂ : Done p row non bit n adj t y z) : Done p row non bit n adj t x z := fun i hx hz ↦
  if hy : i < y then h₁ i hx hy else h₂ i (Nat.not_lt.1 hy) hz

theorem above_lt (hrow : ∀ r, row r < 2 ^ (n + 52)) (i : ℕ) :
    above p row n i < 2 ^ (n + 52) := Nat.and_le_left.trans_lt (hrow _)

/-- Several rows, each in one part. -/
theorem Done.of_rows (g : Good p row non bit n adj) (hrow : ∀ r, row r < 2 ^ (n + 52)) {t x y : ℕ}
    (h : Rows (rowPiece p row non bit n t 0 n) x y) : Done p row non bit n adj t x y :=
  fun i hx hy ↦ below_step g (above_lt hrow i) (h i hy hx) (below_zero _ _)

/-- One row in several parts. -/
theorem Done.of_below {t i : ℕ} (h : Below p non bit n adj t (above p row n i) n) :
    Done p row non bit n adj t i (i + 1) := fun j hx hy ↦ by
  obtain rfl : j = i := by omega
  exact h

theorem row_step (g : Good p row non bit n adj) (hrow : ∀ r, row r < 2 ^ (n + 52)) {t i x y : ℕ}
    (h : rowPiece p row non bit n t x y i = true)
    (done : Below p non bit n adj t (above p row n i) x) :
    Below p non bit n adj t (above p row n i) y := below_step g (above_lt hrow i) h done

/-- If the rows below `a` are done, then a clique with a vertex below `a` has at most `t + 1`
vertices. -/
theorem Done.card_le {t a : ℕ} (h : Done p row non bit n adj t 0 a) (g : Good p row non bit n adj)
    (hrow : ∀ r, row r < 2 ^ (n + 52)) {K : Finset ℕ} (hK : Clique n adj K)
    (ha : ∃ j ∈ K, j < a) : K.card ≤ t + 1 := by
  obtain ⟨z, hz, hza⟩ := ha
  -- the first vertex `i` of the clique
  have hne : K.Nonempty := ⟨z, hz⟩
  have hi := K.min'_mem hne
  have hmin : ∀ x ∈ K, K.min' hne ≤ x := fun x hx ↦ K.min'_le x hx
  generalize K.min' hne = i at hi hmin
  have h1 := below_all g (above_lt hrow i) (h i (Nat.zero_le i) ((hmin z hz).trans_lt hza))
    (K.erase i) (hK.subset (Finset.erase_subset _ _)) fun x hx ↦ by
      have hxK := Finset.mem_of_mem_erase hx
      have hxi := Finset.ne_of_mem_erase hx
      have := hmin x hxK
      show mem (row (code p i) &&& range (i + 1) n) x = true
      rw [mem_and, g.mem_row i (hK.lt i hi) x (hK.lt x hxK) (hK.adj i hi x hxK hxi.symm),
        mem_range (by omega) (hK.lt x hxK)]
      rfl
  rw [Finset.card_erase_of_mem hi] at h1
  omega

end Search
end RamseyBlocks
