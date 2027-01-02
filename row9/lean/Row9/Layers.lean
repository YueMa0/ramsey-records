/-
Independence numbers of layered graphs by a search over sets of columns.

The points of the base graph are divided into *columns*, numbered 0, 1, 2, ...; the columns of one layer follow each other.
Columns of different layers may be joined completely.  What happens inside a layer is known from a table: for every set of
its columns the largest number of points of an independent set there.  `tabs` checks such a table (for every set of columns
a search with `Plain.solve`).
An independent set `X` of the graph gives the set `K` of its columns, which contains no two joined columns.  The search runs
through the sets of columns, layer by layer.  At the beginning of every layer a cut: each layer that is left carries at
most the number in its table for the columns that are still free.  For the last two layers, whose columns are joined in
pairs (a complete matching), the cut is better: it uses the numbers of points that `i` columns of the one and `j` columns of
the other layer carry, with `i + j` at most the number of pairs with a free column.
-/
module

public import Row9.Plain
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Ring

@[expose] public section
namespace Row9.Layer

open Finset

/-! ### The search, written for the kernel -/

/-- the columns of one layer, one after the other: `rows` holds for every column the later columns joined to it (the bit
`i` belongs to the `i`-th column after it), `B` the blocked columns (bit 0: the next column), `S` the columns taken so far
(a binary number, one digit for every column) -/
noncomputable def scan (rows : List ℕ) (cont : ℕ → ℕ → Bool) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool) cont
    (fun r _ ih B S => Bool.rec (motive := fun _ => Bool) false
      (Nat.rec (motive := fun _ => Bool) (ih (Nat.shiftRight (Nat.lor B r) 1) (Nat.succ (Nat.mul 2 S))) (fun _ _ => true)
        (Nat.land B 1))
      (ih (Nat.shiftRight B 1) (Nat.mul 2 S))) rows

/-- entry `k` of a table with four binary digits for every entry -/
def tab4 (T k : ℕ) : ℕ := Nat.land (Nat.shiftRight T (Nat.mul 4 k)) 15

/-- the same with eight digits -/
def tab8 (T k : ℕ) : ℕ := Nat.land (Nat.shiftRight T (Nat.mul 8 k)) 255

/-- A layer with `w` columns; `M = 2 ^ w - 1`.  `V`: the largest number of points for a set of columns (given by `code`),
`W`: the same for all columns outside a set (given by `low`), `rows`: see `scan`. -/
structure Lay where
  (w M V W : ℕ)
  (rows : List ℕ)

/-- The last two layers, with `w` columns each, `c + i` joined to `c + w + i`.  `V`, `W` and `V'`, `W'` are their tables.
For a set `P` of blocked columns `C` gives the number of its class (one of `n`), and `G` the largest number of points in `i` free
columns for each class and each `i`; `C'`, `n'`, `G'` the same for the last layer.  `T`: the number of columns outside a
set.  `E`: the largest number of points in both layers, for two classes and the number of pairs with a free column. -/
structure Last where
  (w M V W V' W' T C n G C' n' G' E : ℕ)
  (rows : List ℕ)

/-- a bound for the last two layers; `P`, `Q` are their blocked columns -/
def rest (L : Last) (P Q : ℕ) : ℕ :=
  tab4 L.E (Nat.add (tab8 L.C P) (Nat.mul L.n (Nat.add (tab8 L.C' Q) (Nat.mul L.n' (tab4 L.T (Nat.land P Q))))))

/-- a bound for the points in all layers that are left -/
noncomputable def left (L : Last) (ls : List Lay) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun B => rest L (Nat.land B L.M) (Nat.land (Nat.shiftRight B L.w) L.M))
    (fun l _ ih B => Nat.add (tab4 l.W (Nat.land B l.M)) (ih (Nat.shiftRight B l.w))) ls

/-- at most `a` points, with `tot` of them in the layers before -/
noncomputable def cut (L : Last) (a : ℕ) (ls : List Lay) (B tot : ℕ) : Bool := Nat.ble (Nat.add tot (left L ls B)) a

/-- all layers -/
noncomputable def search (L : Last) (a : ℕ) (ls : List Lay) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun B tot => Bool.rec (motive := fun _ => Bool)
      (scan L.rows (fun B S => Nat.ble (Nat.add tot (Nat.add (tab4 L.V S) (tab4 L.W' (Nat.land B L.M)))) a) B 0) true
      (cut L a [] B tot))
    (fun l ls ih B tot => Bool.rec (motive := fun _ => Bool)
      (scan l.rows (fun B S => ih B (Nat.add tot (tab4 l.V S))) B 0) true (cut L a (l :: ls) B tot)) ls

/-- all sets of columns of one layer, whose points are the members of `ms`: `F` the points of the columns taken, `S` the
number of this set, `P` the set of the other columns, `p` the next binary place -/
noncomputable def tabs (leaf : ℕ → ℕ → ℕ → Bool) (ms : List ℕ) : ℕ → ℕ → ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → Bool) (fun F S P _ => leaf F S P)
    (fun m _ ih F S P p => Bool.rec (motive := fun _ => Bool) false
      (ih (Nat.lor F m) (Nat.succ (Nat.mul 2 S)) P (Nat.mul 2 p)) (ih F (Nat.mul 2 S) (Nat.add P p) (Nat.mul 2 p))) ms

/-- the check for one set of columns -/
noncomputable def leaf (row : ℕ → ℕ) (t fuel V W F S P : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (Nat.ble (tab4 V S) (tab4 W P)) (Plain.solve row (Plain.few t) fuel F (tab4 V S))

/-- all pairs of a set of used and a set of blocked columns without common members; `k`: how many are used -/
noncomputable def profs (leaf : ℕ → ℕ → ℕ → Bool) (w : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → Bool) (fun S P _ k => leaf S P k)
    (fun _ ih S P p k => Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false (ih (Nat.succ (Nat.mul 2 S)) P (Nat.mul 2 p) (Nat.succ k))
        (ih (Nat.mul 2 S) P (Nat.mul 2 p) k)) (ih (Nat.mul 2 S) (Nat.add P p) (Nat.mul 2 p) k)) w

def pleaf (V C n G S P k : ℕ) : Bool := Nat.ble (tab4 V S) (tab4 G (Nat.add (tab8 C P) (Nat.mul n k)))

/-! ### Sets of columns as numbers -/

/-- the set of the columns `c, ..., c + w - 1` with `f`, the first column is the highest digit -/
def code (f : ℕ → Bool) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | c, w + 1 => (bif f c then 2 ^ w else 0) + code f (c + 1) w

/-- the same, the first column is the lowest digit -/
def low (f : ℕ → Bool) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | c, w + 1 => (bif f c then 1 else 0) + 2 * low f (c + 1) w

/-- how many -/
def count (f : ℕ → Bool) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | c, w + 1 => (bif f c then 1 else 0) + count f (c + 1) w

/-- the points of these columns -/
def points (f : ℕ → Bool) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | c, m :: ms => (bif f c then m else 0) ||| points f (c + 1) ms

theorem code_step (f : ℕ → Bool) (c w S : ℕ) : S * 2 ^ (w + 1) + code f c (w + 1) =
    (bif f c then 2 * S + 1 else 2 * S) * 2 ^ w + code f (c + 1) w := by
  rw [code, pow_succ]; cases f c <;> simp only [Bool.cond_true, Bool.cond_false] <;> ring

theorem low_step (f : ℕ → Bool) (c w P p : ℕ) : P + p * low f c (w + 1) =
    (bif f c then P + p else P) + 2 * p * low f (c + 1) w := by
  rw [low]; cases f c <;> simp only [Bool.cond_true, Bool.cond_false] <;> ring

theorem low_congr {f g : ℕ → Bool} : ∀ w c, (∀ i < w, f (c + i) = g (c + i)) → low f c w = low g c w := by
  intro w
  induction w with
  | zero => exact fun _ _ => rfl
  | succ w ih =>
    intro c h
    have h0 := h 0 (by omega)
    rw [Nat.add_zero] at h0
    rw [low, low, h0, ih (c + 1) fun i hi => by
      have := h (i + 1) (by omega)
      rwa [show c + (i + 1) = c + 1 + i by omega] at this]

/-- the set of the columns whose digit in `B` is 1 is `B` -/
theorem low_testBit : ∀ w c B, B < 2 ^ w → low (fun d => B.testBit (d - c)) c w = B := by
  intro w
  induction w with
  | zero => intro c B h; rw [pow_zero] at h; rw [low]; omega
  | succ w ih =>
    intro c B h
    rw [pow_succ] at h
    have e : low (fun d => B.testBit (d - c)) (c + 1) w = low (fun d => (B / 2).testBit (d - (c + 1))) (c + 1) w :=
      low_congr w (c + 1) fun i _ => by
        change B.testBit (c + 1 + i - c) = (B / 2).testBit (c + 1 + i - (c + 1))
        rw [show c + 1 + i - c = i + 1 by omega, show c + 1 + i - (c + 1) = i by omega, Nat.testBit_succ]
    rw [low, e, ih (c + 1) (B / 2) (by omega)]
    change (bif B.testBit (c - c) then 1 else 0) + 2 * (B / 2) = B
    rw [Nat.sub_self, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one B with h2 | h2
    · rw [h2]; change 0 + _ = _; omega
    · rw [h2]; change 1 + _ = _; omega

theorem count_eq (f : ℕ → Bool) : ∀ w c, count f c w = ((range w).filter fun i => f (c + i) = true).card := by
  intro w
  induction w with
  | zero => exact fun _ => rfl
  | succ w ih =>
    intro c
    rw [count, ih (c + 1), card_filter, card_filter, sum_range_succ', Nat.add_zero, Nat.add_comm]
    congr 1
    · exact sum_congr rfl fun i _ => by rw [show c + (i + 1) = c + 1 + i by omega]
    · cases f c <;> rfl

theorem points_bit {f : ℕ → Bool} {p : ℕ} : ∀ (ms : List ℕ) (c i : ℕ), i < ms.length → f (c + i) = true →
    (ms.getD i 0).testBit p = true → (points f c ms).testBit p = true := by
  intro ms
  induction ms with
  | nil => exact fun _ _ h => absurd h (by simp)
  | cons m ms ih =>
    intro c i hi hf hp
    rw [points, Nat.testBit_or, Bool.or_eq_true]
    cases i with
    | zero => left; rw [Nat.add_zero] at hf; rw [hf]; simpa using hp
    | succ i =>
      right
      exact ih (c + 1) i (by simpa using hi) (by rwa [show c + 1 + i = c + (i + 1) by omega]) (by simpa using hp)

/-! ### The tables -/

theorem bool_and {a b : Bool} (h : Bool.rec (motive := fun _ => Bool) false b a = true) : a = true ∧ b = true := by
  cases a
  · exact absurd h (by simp)
  · exact ⟨rfl, h⟩

theorem tabs_sound {lf : ℕ → ℕ → ℕ → Bool} (f : ℕ → Bool) : ∀ (ms : List ℕ) (c F S P p : ℕ),
    tabs lf ms F S P p = true → lf (F ||| points f c ms) (S * 2 ^ ms.length + code f c ms.length)
      (P + p * low (fun d => !f d) c ms.length) = true := by
  intro ms
  induction ms with
  | nil => intro c F S P p h; simpa [points, code, low, tabs] using h
  | cons m ms ih =>
    intro c F S P p h
    obtain ⟨h1, h2⟩ := bool_and (a := tabs lf ms F (2 * S) (P + p) (2 * p))
      (b := tabs lf ms (F ||| m) (2 * S + 1) P (2 * p)) h
    rw [List.length_cons, code_step, low_step, points, ← Nat.lor_assoc]
    rcases hf : f c with _ | _
    · simpa [hf] using ih (c + 1) _ _ _ _ h1
    · simpa [hf] using ih (c + 1) _ _ _ _ h2

theorem profs_sound {lf : ℕ → ℕ → ℕ → Bool} (f g : ℕ → Bool) (hfg : ∀ d, f d = true → g d = false) : ∀ (w c S P p k : ℕ),
    profs lf w S P p k = true → lf (S * 2 ^ w + code f c w) (P + p * low g c w) (k + count f c w) = true := by
  intro w
  induction w with
  | zero => intro c S P p k h; simpa [code, low, count, profs] using h
  | succ w ih =>
    intro c S P p k h
    obtain ⟨h1, h2⟩ := bool_and (a := profs lf w (2 * S) (P + p) (2 * p) k)
      (b := Bool.rec (motive := fun _ => Bool) false (profs lf w (2 * S + 1) P (2 * p) (k + 1))
        (profs lf w (2 * S) P (2 * p) k)) h
    obtain ⟨h2, h3⟩ := bool_and (a := profs lf w (2 * S) P (2 * p) k) (b := profs lf w (2 * S + 1) P (2 * p) (k + 1)) h2
    rw [code_step, low_step, count, ← Nat.add_assoc]
    rcases hf : f c with _ | _
    · rcases hg : g c with _ | _
      · simpa using ih (c + 1) _ _ _ _ h2
      · simpa using ih (c + 1) _ _ _ _ h1
    · rw [hfg c hf]; simpa using ih (c + 1) _ _ _ _ h3

/-! ### The search is correct -/

/-- `T` holds the numbers of the columns outside a set -/
def FreeTable (w T : ℕ) : Prop := ∀ m < 2 ^ w, tab4 T m = ((range w).filter fun i => m.testBit i = false).card

/-- no column of `K` is blocked; the bit 0 of `B` belongs to the column `c` -/
def Open (K : Finset ℕ) (c B : ℕ) : Prop := ∀ d ∈ K, c ≤ d → B.testBit (d - c) = false

/-- no two columns of `K` are joined, as far as the rows of the columns `c, c + 1, ...` tell -/
def Rows (K : Finset ℕ) (rows : List ℕ) (c : ℕ) : Prop :=
  ∀ i < rows.length, c + i ∈ K → ∀ d ∈ K, c + i < d → (rows.getD i 0).testBit (d - (c + i)) = false

def mem (K : Finset ℕ) (d : ℕ) : Bool := decide (d ∈ K)

theorem scan_cons {r : ℕ} {rows : List ℕ} {cont : ℕ → ℕ → Bool} {B S : ℕ}
    (h : scan (r :: rows) cont B S = true) : scan rows cont (B >>> 1) (2 * S) = true ∧
      (B.testBit 0 = false → scan rows cont ((B ||| r) >>> 1) (2 * S + 1) = true) := by
  obtain ⟨h1, h⟩ := bool_and (a := scan rows cont (B >>> 1) (2 * S)) (b := Nat.rec (motive := fun _ => Bool)
    (scan rows cont ((B ||| r) >>> 1) (2 * S + 1)) (fun _ _ => true) (B &&& 1)) h
  refine ⟨h1, fun h0 => ?_⟩
  have h2 : B &&& 1 = 0 := by
    rw [Nat.and_one_is_mod]
    have : ¬ B % 2 = 1 := by simpa [Nat.testBit_zero] using h0
    omega
  rw [h2] at h
  exact h

theorem scan_sound {K : Finset ℕ} {cont : ℕ → ℕ → Bool} : ∀ (rows : List ℕ) (c B S : ℕ),
    scan rows cont B S = true → Rows K rows c → Open K c B →
    ∃ B', cont B' (S * 2 ^ rows.length + code (mem K) c rows.length) = true ∧ Open K (c + rows.length) B' := by
  intro rows
  induction rows with
  | nil => intro c B S h _ hB; exact ⟨B, by simpa [code, scan] using h, hB⟩
  | cons r rows ih =>
    intro c B S h hR hB
    obtain ⟨h1, h2⟩ := scan_cons h
    have hR' : Rows K rows (c + 1) := fun i hi hc d hd hl => by
      have e : c + (i + 1) = c + 1 + i := by omega
      have := hR (i + 1) (by simpa using hi) (e ▸ hc) d hd (by omega)
      rw [e] at this
      simpa using this
    have hB' : ∀ r', (∀ d ∈ K, c < d → r'.testBit (d - c) = false) → Open K (c + 1) ((B ||| r') >>> 1) :=
      fun r' hr d hd hl => by
        rw [Nat.testBit_shiftRight, show 1 + (d - (c + 1)) = d - c by omega, Nat.testBit_or, hB d hd (by omega),
          hr d hd (by omega)]; rfl
    rw [List.length_cons, code_step, show c + (rows.length + 1) = c + 1 + rows.length by omega]
    by_cases hc : c ∈ K
    · rw [show mem K c = true from decide_eq_true hc]
      exact ih (c + 1) _ _ (h2 (by simpa using hB c hc le_rfl)) hR' (hB' r fun d hd hl => by
        have := hR 0 (by simp) (by simpa using hc) d hd (by omega)
        simpa using this)
    · rw [show mem K c = false from decide_eq_false hc]
      exact ih (c + 1) _ _ h1 hR' (by simpa using hB' 0 fun d _ _ => Nat.zero_testBit _)

section
variable {n : ℕ} (D : Drawing n) (un : Fin n → ℕ)

/-- the columns joined according to `rows` are joined in the graph -/
def JoinOK (rows : List ℕ) (c : ℕ) : Prop := ∀ x : Fin n, c ≤ un x → un x < c + rows.length → ∀ y : Fin n,
  un x < un y → (rows.getD (un x - c) 0).testBit (un y - un x) = true → D.adj x y = true

/-- the columns `c + i` and `c + w + i` of the last two layers are joined -/
def PairOK (c w : ℕ) : Prop := ∀ x : Fin n, c ≤ un x → un x < c + w → ∀ y : Fin n, un y = un x + w → D.adj x y = true

/-- the tables of the layer `c, ..., c + w - 1` -/
def TabOK (V W c w : ℕ) : Prop := ∀ (f : ℕ → Bool) (X : Finset (Fin n)), (∀ x ∈ X, ∀ y ∈ X, D.adj x y = false) →
  (∀ x ∈ X, c ≤ un x ∧ un x < c + w ∧ f (un x) = true) →
  X.card ≤ tab4 V (code f c w) ∧ tab4 V (code f c w) ≤ tab4 W (low (fun d => !f d) c w)

/-- the points of the column `c + i` belong to the `i`-th member of `ms`; `pl x` is the place of `x` in its layer -/
def Cols (pl : Fin n → ℕ) (ms : List ℕ) (c : ℕ) : Prop := ∀ x : Fin n, c ≤ un x → un x < c + ms.length →
  (ms.getD (un x - c) 0).testBit (pl x) = true

/-- the points of one layer have different places, and the rows of these places hold only edges -/
def Inside (pl : Fin n → ℕ) (row : ℕ → ℕ) (c w : ℕ) : Prop := ∀ x : Fin n, c ≤ un x → un x < c + w →
  ∀ y : Fin n, c ≤ un y → un y < c + w →
    (pl x = pl y → x = y) ∧ ((row (Plain.key (pl x))).testBit (pl y) = true → D.adj x y = true)

/-- the bound for the last two layers is right -/
def BestOK (L : Last) : Prop := ∀ c < L.n, ∀ c' < L.n', ∀ u < L.w + 1, ∀ i < u + 1, ∀ j < u - i + 1,
  Nat.ble (tab4 L.G (c + L.n * i) + tab4 L.G' (c' + L.n' * j)) (tab4 L.E (c + L.n * (c' + L.n' * u))) = true

structure LastOK (L : Last) (c : ℕ) : Prop where
  mask : L.M = 2 ^ L.w - 1
  len : L.rows.length = L.w
  join : JoinOK D un L.rows c
  pair : PairOK D un c L.w
  lt : ∀ x, un x < c + L.w + L.w
  tab : TabOK D un L.V L.W c L.w
  tab' : TabOK D un L.V' L.W' (c + L.w) L.w
  free : FreeTable L.w L.T
  prof : profs (pleaf L.V L.C L.n L.G) L.w 0 0 1 0 = true
  prof' : profs (pleaf L.V' L.C' L.n' L.G') L.w 0 0 1 0 = true
  cls : ∀ m < 2 ^ L.w, tab8 L.C m < L.n
  cls' : ∀ m < 2 ^ L.w, tab8 L.C' m < L.n'
  best : BestOK L

def LayersOK (L : Last) : List Lay → ℕ → Prop
  | [], c => LastOK D un L c
  | l :: ls, c => l.M = 2 ^ l.w - 1 ∧ l.rows.length = l.w ∧ JoinOK D un l.rows c ∧ TabOK D un l.V l.W c l.w ∧
    LayersOK L ls (c + l.w)

instance (rows : List ℕ) (c : ℕ) : Decidable (JoinOK D un rows c) := by unfold JoinOK; infer_instance
instance (c w : ℕ) : Decidable (PairOK D un c w) := by unfold PairOK; infer_instance
instance (pl : Fin n → ℕ) (ms : List ℕ) (c : ℕ) : Decidable (Cols un pl ms c) := by unfold Cols; infer_instance
instance (pl : Fin n → ℕ) (row : ℕ → ℕ) (c w : ℕ) : Decidable (Inside D un pl row c w) := by unfold Inside; infer_instance
instance (w T : ℕ) : Decidable (FreeTable w T) := by unfold FreeTable; infer_instance
instance (L : Last) : Decidable (BestOK L) := by unfold BestOK; infer_instance

variable {D un} {X : Finset (Fin n)} (hX : ∀ x ∈ X, ∀ y ∈ X, D.adj x y = false)

/-- the tables of a layer from the check `tabs`.  (The places are counted from 0 in every layer: numbers above `2 ^ 64` with the
same last 64 binary digits have the same hash value, and the kernel would be slow.) -/
theorem tabOK_of {pl : Fin n → ℕ} {row : ℕ → ℕ} {t fuel V W c : ℕ} {ms : List ℕ}
    (hi : Inside D un pl row c ms.length) (hm : Cols un pl ms c)
    (h : tabs (leaf row t fuel V W) ms 0 0 0 1 = true) : TabOK D un V W c ms.length := fun f X hX hf => by
  have h1 := tabs_sound f ms c 0 0 0 1 h
  rw [Nat.zero_or, Nat.zero_mul, Nat.zero_add, Nat.zero_add, Nat.one_mul] at h1
  obtain ⟨h1, h2⟩ := bool_and (a := Plain.solve row (Plain.few t) fuel (points f c ms) (tab4 V (code f c ms.length)))
    (b := Nat.ble (tab4 V (code f c ms.length)) (tab4 W (low (fun d => !f d) c ms.length))) h1
  refine ⟨?_, Nat.le_of_ble_eq_true h2⟩
  have inj : Set.InjOn pl X := fun x hx y hy e => by
    obtain ⟨h3, h4, _⟩ := hf x hx
    obtain ⟨h5, h6, _⟩ := hf y hy
    exact (hi x h3 h4 y h5 h6).1 e
  rw [← card_image_of_injOn inj]
  refine Plain.solve_sound _ _ _ h1 _ (fun i hi' j hj => ?_) fun i hi' => ?_
  · obtain ⟨x, hx, rfl⟩ := mem_image.mp hi'
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hj
    obtain ⟨h3, h4, _⟩ := hf x hx
    obtain ⟨h5, h6, _⟩ := hf y hy
    by_contra h'
    have := (hi x h3 h4 y h5 h6).2 (by simpa using h')
    rw [hX x hx y hy] at this
    exact absurd this (by simp)
  · obtain ⟨x, hx, rfl⟩ := mem_image.mp hi'
    obtain ⟨h3, h4, h5⟩ := hf x hx
    exact points_bit ms c (un x - c) (by omega) (by rwa [show c + (un x - c) = un x by omega]) (hm x h3 h4)

/-- the points of `X` in the layer `c, ..., c + w - 1` -/
def pts (un : Fin n → ℕ) (X : Finset (Fin n)) (c w : ℕ) : Finset (Fin n) := X.filter fun x => c ≤ un x ∧ un x < c + w

include hX in
theorem pts_indep (c w : ℕ) : ∀ x ∈ pts un X c w, ∀ y ∈ pts un X c w, D.adj x y = false := fun x hx y hy =>
  hX x (mem_filter.mp hx).1 y (mem_filter.mp hy).1

include hX in
/-- the points in one layer, from the columns used there -/
theorem layer_le {V W c w : ℕ} (h : TabOK D un V W c w) :
    (pts un X c w).card ≤ tab4 V (code (mem (X.image un)) c w) :=
  (h (mem (X.image un)) _ (pts_indep hX c w) fun x hx => by
    obtain ⟨h1, h2, h3⟩ := mem_filter.mp hx
    exact ⟨h2, h3, decide_eq_true (mem_image_of_mem un h1)⟩).1

include hX in
/-- the points in one layer, from the blocked columns -/
theorem layer_free {V W M c w B : ℕ} (h : TabOK D un V W c w) (hM : M = 2 ^ w - 1) (hB : Open (X.image un) c B) :
    (pts un X c w).card ≤ tab4 W (B &&& M) := by
  have h1 := h (fun d => !(B &&& M).testBit (d - c)) _ (pts_indep hX c w) fun x hx => by
    obtain ⟨h1, h2, h3⟩ := mem_filter.mp hx
    refine ⟨h2, h3, ?_⟩
    change (!(B &&& M).testBit (un x - c)) = true
    rw [Nat.testBit_and, hB _ (mem_image_of_mem un h1) h2]; rfl
  have e : low (fun d => !(!(B &&& M).testBit (d - c))) c w = B &&& M := by
    simp only [Bool.not_not]
    exact low_testBit w c _ (lt_of_le_of_lt Nat.and_le_right (by rw [hM]; have := Nat.two_pow_pos w; omega))
  rw [e] at h1
  exact h1.1.trans h1.2

include hX in
theorem rows_of {rows : List ℕ} {c : ℕ} (h : JoinOK D un rows c) : Rows (X.image un) rows c := by
  intro i hi hc d hd hl
  obtain ⟨x, hx, ex⟩ := mem_image.mp hc
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hd
  by_contra hb
  have := h x (by omega) (by omega) y (by omega) (by
    rw [ex, Nat.add_sub_cancel_left]; simpa using hb)
  rw [hX x hx y hy] at this
  exact absurd this (by decide)

theorem and_lt {w M : ℕ} (hM : M = 2 ^ w - 1) (b : ℕ) : b &&& M < 2 ^ w :=
  lt_of_le_of_lt Nat.and_le_right (by rw [hM]; have := Nat.two_pow_pos w; omega)

theorem open_shift {K : Finset ℕ} {c B : ℕ} (hB : Open K c B) (w : ℕ) : Open K (c + w) (B >>> w) := fun d hd h => by
  rw [Nat.testBit_shiftRight, show w + (d - (c + w)) = d - c by omega]; exact hB d hd (by omega)

/-- the points from the column `c` on: those of the first layer, and the later ones -/
theorem split_layer (c k : ℕ) : (X.filter fun x => c ≤ un x).card ≤
    (pts un X c k).card + (X.filter fun x => c + k ≤ un x).card := by
  refine (card_le_card fun x hx => ?_).trans (card_union_le _ _)
  obtain ⟨hx, h7⟩ := mem_filter.mp hx
  by_cases h8 : un x < c + k
  · exact mem_union_left _ (mem_filter.mpr ⟨hx, h7, h8⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨hx, by omega⟩)

/-- the points in the last two layers -/
theorem split_last {c w : ℕ} (h : ∀ x, un x < c + w + w) : (X.filter fun x => c ≤ un x).card ≤
    (pts un X c w).card + (pts un X (c + w) w).card :=
  (split_layer c w).trans (Nat.add_le_add_left (card_le_card fun x hx => by
    obtain ⟨hx, h7⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx, h7, h x⟩) _)

/-- the profile of a class: points in the columns `f`, from the blocked columns -/
theorem prof_le {V C n' G c w B M : ℕ} {f : ℕ → Bool} (h : profs (pleaf V C n' G) w 0 0 1 0 = true) (hM : M = 2 ^ w - 1)
    (hf : ∀ d, f d = true → c ≤ d → B.testBit (d - c) = false) :
    tab4 V (code f c w) ≤ tab4 G (tab8 C (B &&& M) + n' * count f c w) := by
  have h1 := profs_sound (fun d => f d && decide (c ≤ d)) (fun d => (B &&& M).testBit (d - c)) (fun d hd => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hd
    rw [Nat.testBit_and, hf d h1 (of_decide_eq_true h2)]; rfl) w c 0 0 1 0 h
  have e1 : ∀ k c', c ≤ c' → code (fun d => f d && decide (c ≤ d)) c' k = code f c' k := by
    intro k
    induction k with
    | zero => exact fun _ _ => rfl
    | succ k ih => intro c' hc; rw [code, code, ih (c' + 1) (by omega), decide_eq_true hc, Bool.and_true]
  have e2 : ∀ k c', c ≤ c' → count (fun d => f d && decide (c ≤ d)) c' k = count f c' k := by
    intro k
    induction k with
    | zero => exact fun _ _ => rfl
    | succ k ih => intro c' hc; rw [count, count, ih (c' + 1) (by omega), decide_eq_true hc, Bool.and_true]
  rw [e1 w c le_rfl, e2 w c le_rfl, low_testBit w c _ (and_lt hM B), Nat.zero_mul, Nat.zero_add, Nat.zero_add,
    Nat.zero_add, Nat.one_mul] at h1
  exact Nat.le_of_ble_eq_true h1

include hX in
theorem rest_sound {L : Last} {c B : ℕ} (h : LastOK D un L c) (hB : Open (X.image un) c B) :
    (X.filter fun x => c ≤ un x).card ≤ rest L (B &&& L.M) ((B >>> L.w) &&& L.M) := by
  have hQ := open_shift hB L.w
  let f := mem (X.image un)
  have mf : ∀ d, f d = true → d ∈ X.image un := fun d h => of_decide_eq_true h
  have p1 := prof_le (c := c) (B := B) (f := f) h.prof h.mask fun d hd hc => hB d (mf d hd) hc
  have p2 := prof_le (c := c + L.w) (B := B >>> L.w) (f := f) h.prof' h.mask fun d hd hc => hQ d (mf d hd) hc
  have l1 : (pts un X c L.w).card ≤ tab4 L.V (code f c L.w) := layer_le hX h.tab
  have l2 : (pts un X (c + L.w) L.w).card ≤ tab4 L.V' (code f (c + L.w) L.w) := layer_le hX h.tab'
  have hu : count f c L.w + count f (c + L.w) L.w ≤ tab4 L.T ((B &&& L.M) &&& ((B >>> L.w) &&& L.M)) := by
    rw [count_eq, count_eq, h.free _ (lt_of_le_of_lt Nat.and_le_left (and_lt h.mask B)), ← card_union_of_disjoint]
    · refine card_le_card fun i hi => ?_
      rcases mem_union.mp hi with hi | hi
      · obtain ⟨h1, h2⟩ := mem_filter.mp hi
        refine mem_filter.mpr ⟨h1, ?_⟩
        have := hB _ (mf _ h2) (by omega)
        rw [Nat.add_sub_cancel_left] at this
        rw [Nat.testBit_and, Nat.testBit_and, this]; rfl
      · obtain ⟨h1, h2⟩ := mem_filter.mp hi
        refine mem_filter.mpr ⟨h1, ?_⟩
        have := hQ _ (mf _ h2) (by omega)
        rw [Nat.add_sub_cancel_left] at this
        rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_and, this, Bool.false_and, Bool.and_false]
    · rw [disjoint_left]
      intro i hi hj
      obtain ⟨h1, h2⟩ := mem_filter.mp hi
      obtain ⟨_, h3⟩ := mem_filter.mp hj
      obtain ⟨x, hx, ex⟩ := mem_image.mp (mf _ h2)
      obtain ⟨y, hy, ey⟩ := mem_image.mp (mf _ h3)
      have h1 := mem_range.mp h1
      have := h.pair x (by omega) (by omega) y (by omega)
      rw [hX x hx y hy] at this
      exact absurd this (by decide)
  have hw : tab4 L.T ((B &&& L.M) &&& ((B >>> L.w) &&& L.M)) ≤ L.w := by
    rw [h.free _ (lt_of_le_of_lt Nat.and_le_left (and_lt h.mask B))]
    exact (card_filter_le _ _).trans (card_range _).le
  have key := Nat.le_of_ble_eq_true (h.best _ (h.cls _ (and_lt h.mask B)) _ (h.cls' _ (and_lt h.mask (B >>> L.w)))
    (tab4 L.T ((B &&& L.M) &&& ((B >>> L.w) &&& L.M))) (by omega) (count f c L.w) (by omega)
    (count f (c + L.w) L.w) (by omega))
  have := split_last (X := X) h.lt
  change _ ≤ tab4 L.E (tab8 L.C (B &&& L.M) + L.n * (tab8 L.C' ((B >>> L.w) &&& L.M) +
    L.n' * tab4 L.T ((B &&& L.M) &&& ((B >>> L.w) &&& L.M))))
  omega

include hX in
theorem left_sound {L : Last} : ∀ (ls : List Lay) (c B : ℕ), LayersOK D un L ls c → Open (X.image un) c B →
    (X.filter fun x => c ≤ un x).card ≤ left L ls B := by
  intro ls
  induction ls with
  | nil => exact fun c B hl hB => rest_sound hX hl hB
  | cons l ls ih =>
    intro c B hl hB
    obtain ⟨h1, _, _, h2, h3⟩ := hl
    exact (split_layer c l.w).trans (Nat.add_le_add (layer_free hX h2 h1 hB) (ih _ _ h3 (open_shift hB l.w)))

include hX in
theorem cut_sound {L : Last} {a c B tot : ℕ} {ls : List Lay} (h : cut L a ls B tot = true) (hl : LayersOK D un L ls c)
    (hB : Open (X.image un) c B) : tot + (X.filter fun x => c ≤ un x).card ≤ a :=
  (Nat.add_le_add_left (left_sound hX ls c B hl hB) tot).trans (Nat.le_of_ble_eq_true h)

include hX in
theorem search_sound {L : Last} {a : ℕ} : ∀ (ls : List Lay) (c B tot : ℕ), search L a ls B tot = true →
    LayersOK D un L ls c → Open (X.image un) c B → tot + (X.filter fun x => c ≤ un x).card ≤ a := by
  intro ls
  induction ls with
  | nil =>
    intro c B tot h hl hB
    rcases hc : cut L a [] B tot with _ | _
    swap
    · exact cut_sound hX hc hl hB
    change Bool.rec (motive := fun _ => Bool) (scan L.rows (fun B S => Nat.ble (tot + (tab4 L.V S +
      tab4 L.W' (B &&& L.M))) a) B 0) true (cut L a [] B tot) = true at h
    rw [hc] at h
    have hl : LastOK D un L c := hl
    obtain ⟨B', h1, h2⟩ := scan_sound L.rows c B 0 h (rows_of hX hl.join) hB
    rw [hl.len] at h1 h2
    rw [Nat.zero_mul, Nat.zero_add] at h1
    have h1 := Nat.le_of_ble_eq_true h1
    have h3 := layer_le hX hl.tab
    have h4 := layer_free hX hl.tab' hl.mask h2
    have := split_last (X := X) hl.lt
    omega
  | cons l ls ih =>
    intro c B tot h hl hB
    rcases hc : cut L a (l :: ls) B tot with _ | _
    swap
    · exact cut_sound hX hc hl hB
    change Bool.rec (motive := fun _ => Bool) (scan l.rows (fun B S => search L a ls B (tot + tab4 l.V S)) B 0) true
      (cut L a (l :: ls) B tot) = true at h
    rw [hc] at h
    obtain ⟨_, h1, h2, h3, h4⟩ := hl
    obtain ⟨B', h5, h6⟩ := scan_sound l.rows c B 0 h (rows_of hX h2) hB
    rw [h1] at h5 h6
    rw [Nat.zero_mul, Nat.zero_add] at h5
    have := ih _ _ _ h5 h4 h6
    have := layer_le hX h3
    have := split_layer (X := X) (un := un) c l.w
    omega

/-- The independence number of a layered graph. -/
theorem indepLe_of {L : Last} {a : ℕ} {ls : List Lay} (hl : LayersOK D un L ls 0) (hs : search L a ls 0 0 = true) :
    D.IndepLe a := by
  intro X hX
  have := search_sound hX ls 0 0 0 hs hl fun d _ _ => Nat.zero_testBit _
  rw [Nat.zero_add, filter_true_of_mem fun x _ => Nat.zero_le _] at this
  exact this

end

/-! ### Splitting a search into several theorems -/

theorem scan_append (r r' : List ℕ) (cont : ℕ → ℕ → Bool) : scan (r ++ r') cont = scan r (scan r' cont) := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    rw [List.cons_append]
    change (fun B S => Bool.rec (motive := fun _ => Bool) false (Nat.rec (motive := fun _ => Bool)
      (scan (r ++ r') cont (Nat.shiftRight (Nat.lor B a) 1) (Nat.succ (Nat.mul 2 S))) (fun _ _ => true) (Nat.land B 1))
      (scan (r ++ r') cont (Nat.shiftRight B 1) (Nat.mul 2 S))) = _
    rw [ih]; rfl

theorem scan_mono {f g : ℕ → ℕ → Bool} (h : ∀ B S, f B S = true → g B S = true) :
    ∀ (rows : List ℕ) (B S : ℕ), scan rows f B S = true → scan rows g B S = true := by
  intro rows
  induction rows with
  | nil => exact h
  | cons r rows ih =>
    intro B S h1
    obtain ⟨h2, h3⟩ := scan_cons h1
    change Bool.rec (motive := fun _ => Bool) false
      (Nat.rec (motive := fun _ => Bool) (scan rows g ((B ||| r) >>> 1) (2 * S + 1)) (fun _ _ => true) (B &&& 1))
      (scan rows g (B >>> 1) (2 * S)) = true
    rw [ih _ _ h2]
    change Nat.rec (motive := fun _ => Bool) (scan rows g ((B ||| r) >>> 1) (2 * S + 1)) (fun _ _ => true) (B &&& 1) = true
    rcases h4 : B &&& 1 with _ | m
    · refine ih _ _ (h3 ?_)
      rw [Nat.and_one_is_mod] at h4
      simp [Nat.testBit_zero, h4]
    · rfl

/-- what follows after the first layer, with the table `V` -/
noncomputable def next (L : Last) (a V : ℕ) (ls : List Lay) (B S : ℕ) : Bool :=
  search L a ls B (Nat.add 0 (tab4 V S))

/-- The first layer is divided: the columns `r` lead to the states `l`, and each state is treated in one of several theorems. -/
theorem search_split {L : Last} {a w M V W : ℕ} {r r' : List ℕ} {ls : List Lay} (l : List (ℕ × ℕ))
    (h : scan r (fun B S => l.contains (B, S)) 0 0 = true)
    (h' : ∀ s ∈ l, scan r' (next L a V ls) s.1 s.2 = true) : search L a (⟨w, M, V, W, r ++ r'⟩ :: ls) 0 0 = true := by
  have e : scan (r ++ r') (next L a V ls) 0 0 = true := by
    rw [scan_append]
    exact scan_mono (fun B S hm => h' (B, S) (List.contains_iff_mem.mp hm)) r 0 0 h
  change Bool.rec (motive := fun _ => Bool) (scan (r ++ r') (next L a V ls) 0 0) true
    (cut L a (⟨w, M, V, W, r ++ r'⟩ :: ls) 0 0) = true
  rw [e]
  cases cut L a (⟨w, M, V, W, r ++ r'⟩ :: ls) 0 0 <;> rfl

theorem all_mem {α : Type*} {p : α → Bool} {l : List α} (h : l.all p = true) : ∀ s ∈ l, p s = true := List.all_eq_true.mp h

theorem all_append {α : Type*} {p : α → Bool} {l m : List α} (h : l.all p = true) (h' : ∀ s ∈ m, p s = true) :
    ∀ s ∈ l ++ m, p s = true := fun s hs => (List.mem_append.mp hs).elim (all_mem h s) (h' s)

end Row9.Layer
