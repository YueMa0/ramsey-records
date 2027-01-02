/-
The check of a complete placement (a leaf of the search tree) and what follows from it.

A word of nine relaxed labels is one number `w`, label `3*i+c` of the place `j` in the digit `j` (base 16).  For a
placement `x 0, ..., x 8` the check says: `x` is strictly increasing; the pairs that are not joined in the drawing and
go up in the first index only connect the nine places; the same for the second index; and some pair that is not joined
and goes up in both indices is thinned (`th`, any test for the thinned pairs).
-/
module

public import Row9.Engine

set_option exponentiation.threshold 4000

@[expose] public section
namespace Row9.Blue

/-- the digit `j` of `c`, base 16 -/
def dig (c j : ℕ) : ℕ := Nat.land (Nat.shiftRight c (Nat.mul 4 j)) 15

/-- the digit `j` of `c`, base 256 -/
def byte (c j : ℕ) : ℕ := Nat.land (Nat.shiftRight c (Nat.mul 8 j)) 255

def bit (m k : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight m k) 1) 1

/-- the first index goes up by one -/
def up1 (p q : ℕ) : Bool := Nat.beq (Nat.mod (Nat.succ (Nat.div p 3)) 3) (Nat.div q 3)

/-- the second index goes up by one -/
def up2 (p q : ℕ) : Bool := Nat.beq (Nat.mod (Nat.succ p) 3) (Nat.mod q 3)

/-- the pairs of places -/
def pairs : List (ℕ × ℕ) := [(0,1), (0,2), (1,2), (0,3), (1,3), (2,3), (0,4), (1,4), (2,4), (3,4), (0,5), (1,5), (2,5),
  (3,5), (4,5), (0,6), (1,6), (2,6), (3,6), (4,6), (5,6), (0,7), (1,7), (2,7), (3,7), (4,7), (5,7), (6,7), (0,8), (1,8),
  (2,8), (3,8), (4,8), (5,8), (6,8), (7,8)]

def places : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8]

/-- the pairs with the property `P`, as a number -/
noncomputable def gather (P : ℕ → ℕ → Bool) (l : List (ℕ × ℕ)) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0
    (fun c _ ih => Nat.add (Bool.rec (motive := fun _ => ℕ) 0 1 (P c.1 c.2)) (Nat.mul 2 ih)) l

/-- numbers below 256 in one number -/
noncomputable def pack (f : ℕ → ℕ) (l : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun j _ ih => Nat.add (f j) (Nat.mul 256 ih)) l

/-- `f m`; the kernel computes `m` first -/
noncomputable def force (m : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f (Nat.succ m)) m

noncomputable def allOf (P : ℕ → Bool) (l : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun j _ ih => Bool.rec (motive := fun _ => Bool) false ih (P j)) l

/-- go through the pairs once and add to `S` what is joined to it by a pair of `I` -/
noncomputable def pass (l : List (ℕ × ℕ)) : ℕ → ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ S => S)
    (fun c _ ih I S => ih (Nat.div I 2) (Bool.rec (motive := fun _ => ℕ) S
      (Bool.rec (motive := fun _ => ℕ) (Bool.rec (motive := fun _ => ℕ) S (Nat.lor S (Nat.pow 2 c.1)) (bit S c.2))
        (Nat.lor S (Nat.pow 2 c.2)) (bit S c.1)) (bit I 0))) l

/-- the pairs of `I` connect the nine places -/
noncomputable def conn (I : ℕ) : Bool :=
  Nat.beq (pass pairs I (pass pairs I (pass pairs I (pass pairs I 1)))) 511

/-- some pair of `J` has the property `Q` -/
noncomputable def hit (Q : ℕ → ℕ → Bool) (l : List (ℕ × ℕ)) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
    (fun c _ ih J => Bool.rec (motive := fun _ => Bool) (ih (Nat.div J 2))
      (Bool.rec (motive := fun _ => Bool) (ih (Nat.div J 2)) true (Q c.1 c.2)) (bit J 0)) l

/-- the pairs of `m` that are not in `a` -/
def minus (m a : ℕ) : ℕ := Nat.xor m (Nat.land m a)

/-- the pairs of places that go up in the first index only, in the second index only, in both -/
noncomputable def only1 (w : ℕ) : ℕ :=
  gather (fun j k => Bool.and (up1 (dig w j) (dig w k)) (Bool.not (up2 (dig w j) (dig w k)))) pairs
noncomputable def only2 (w : ℕ) : ℕ :=
  gather (fun j k => Bool.and (up2 (dig w j) (dig w k)) (Bool.not (up1 (dig w j) (dig w k)))) pairs
noncomputable def dbl (w : ℕ) : ℕ :=
  gather (fun j k => Bool.and (up1 (dig w j) (dig w k)) (up2 (dig w j) (dig w k))) pairs

/-- the point whose record stands at the place `i` of `E` -/
def point (E i : ℕ) : ℕ :=
  Nat.log2 (Nat.land (Nat.shiftRight E (Nat.add (Nat.mul 576 i) 384)) (Nat.sub (Nat.pow 2 192) 1))

noncomputable def chk (th : ℕ → ℕ → Bool) (w r E : ℕ) : Bool :=
  force (pack (fun j => point E (dig r j)) places) fun X =>
    Bool.rec (motive := fun _ => Bool) false
      (force (gather (fun j k => bit E (Nat.add (Nat.mul 576 (dig r j)) (byte X k))) pairs) fun a =>
        Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
          (hit (fun j k => th (byte X j) (byte X k)) pairs (minus (dbl w) a))
          (force (minus (only2 w) a) conn)) (force (minus (only1 w) a) conn))
      (allOf (fun j => Nat.ble (Nat.succ (byte X j)) (byte X (Nat.succ j))) [0, 1, 2, 3, 4, 5, 6, 7])

/-! ### Small facts -/

theorem force_eq (m : ℕ) (f : ℕ → Bool) : force m f = f m := by cases m <;> rfl

theorem bit_eq (m k : ℕ) : bit m k = m.testBit k := by
  change Nat.beq ((m >>> k) &&& 1) 1 = _
  rw [Nat.testBit, Nat.and_comm 1, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one (m >>> k) with h | h <;> rw [h] <;> rfl

theorem dig_lt (c j : ℕ) : dig c j < 16 := lt_of_le_of_lt Nat.and_le_right (by decide)

theorem and_true_of {a b : Bool} (h : Bool.rec (motive := fun _ => Bool) false b a = true) : a = true ∧ b = true := by
  cases a
  · exact absurd h (by simp)
  · exact ⟨rfl, h⟩

theorem allOf_eq {P : ℕ → Bool} : ∀ {l : List ℕ}, allOf P l = true → ∀ j ∈ l, P j = true := by
  intro l
  induction l with
  | nil => intro _ j h; simp at h
  | cons i l ih =>
    intro h j hj
    obtain ⟨h1, h2⟩ := and_true_of (a := P i) (b := allOf P l) h
    rcases List.mem_cons.mp hj with e | e
    · rw [e]; exact h1
    · exact ih h2 j e

theorem gather_bit (P : ℕ → ℕ → Bool) : ∀ (l : List (ℕ × ℕ)) (b : ℕ),
    (gather P l).testBit b = (l[b]?.map fun c => P c.1 c.2).getD false := by
  intro l
  induction l with
  | nil => intro b; simp [gather]
  | cons c l ih =>
    intro b
    change (Bool.rec (motive := fun _ => ℕ) 0 1 (P c.1 c.2) + 2 * gather P l).testBit b = _
    cases b with
    | zero => rw [Nat.testBit_zero]; cases h : P c.1 c.2 <;> simp [h, Nat.add_mod]
    | succ b =>
      have : (Bool.rec (motive := fun _ => ℕ) 0 1 (P c.1 c.2) + 2 * gather P l) / 2 = gather P l := by
        cases P c.1 c.2 <;> simp; omega
      rw [Nat.testBit_succ, this, ih b]; simp

theorem minus_bit (m a b : ℕ) : (minus m a).testBit b = (m.testBit b && !a.testBit b) := by
  change (m ^^^ (m &&& a)).testBit b = _
  rw [Nat.testBit_xor, Nat.testBit_and]
  cases m.testBit b <;> cases a.testBit b <;> rfl

theorem pack_byte (f : ℕ → ℕ) : ∀ (l : List ℕ), (∀ j ∈ l, f j < 256) → ∀ i (h : i < l.length),
    byte (pack f l) i = f l[i] := by
  have key : ∀ c j, byte c j = c / 2 ^ (8 * j) % 2 ^ 8 := fun c j => by
    change (c >>> (8 * j)) &&& (2 ^ 8 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  intro l
  induction l with
  | nil => intro _ i h; simp at h
  | cons j l ih =>
    intro hf i hi
    have h0 : f j < 256 := hf j List.mem_cons_self
    change byte (f j + 256 * pack f l) i = _
    cases i with
    | zero => rw [key]; simp; omega
    | succ i =>
      have := ih (fun a ha => hf a (List.mem_cons_of_mem _ ha)) i (by simpa using hi)
      rw [key] at this ⊢
      rw [show 8 * (i+1) = 8 + 8 * i by omega, pow_add, ← Nat.div_div_eq_div_mul,
        show (f j + 256 * pack f l) / 2 ^ 8 = pack f l by omega, this]
      simp

theorem pass_sound (s : ℕ → Bool) : ∀ (l : List (ℕ × ℕ)) (I S : ℕ),
    (∀ b c, l[b]? = some c → I.testBit b = true → s c.1 = s c.2) → (∀ j, S.testBit j = true → s j = s 0) →
    ∀ j, (pass l I S).testBit j = true → s j = s 0 := by
  intro l
  induction l with
  | nil => intro I S _ h; exact h
  | cons c l ih =>
    intro I S h hS
    refine ih (Nat.div I 2) _ (fun b d hd hb => h (b+1) d (by simpa using hd) (by rw [Nat.testBit_succ]; exact hb)) ?_
    cases h0 : bit I 0 with
    | false => exact hS
    | true =>
      have e : s c.1 = s c.2 := h 0 c (by simp) (by rw [← bit_eq]; exact h0)
      cases h1 : bit S c.1 with
      | true =>
        intro j hj
        change (S ||| 2 ^ c.2).testBit j = true at hj
        rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at hj
        rcases hj with hj | hj
        · exact hS j hj
        · rw [← hj, ← e]; exact hS _ (by rw [← bit_eq]; exact h1)
      | false =>
        cases h2 : bit S c.2 with
        | false => exact hS
        | true =>
          intro j hj
          change (S ||| 2 ^ c.1).testBit j = true at hj
          rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at hj
          rcases hj with hj | hj
          · exact hS j hj
          · rw [← hj, e]; exact hS _ (by rw [← bit_eq]; exact h2)

theorem conn_sound {I : ℕ} (h : conn I = true) (s : ℕ → Bool)
    (hI : ∀ b c, pairs[b]? = some c → I.testBit b = true → s c.1 = s c.2) : ∀ j < 9, s j = s 0 := by
  intro j hj
  have h := Nat.eq_of_beq_eq_true h
  refine pass_sound s pairs I _ hI (pass_sound s pairs I _ hI (pass_sound s pairs I _ hI
    (pass_sound s pairs I 1 hI ?_))) j ?_
  · intro i hi
    rw [show (1 : ℕ) = 2 ^ 0 from rfl, Nat.testBit_two_pow, decide_eq_true_eq] at hi
    rw [← hi]
  · rw [h, show (511 : ℕ) = 2 ^ 9 - 1 from rfl, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hj

theorem hit_sound (Q : ℕ → ℕ → Bool) : ∀ (l : List (ℕ × ℕ)) (J : ℕ), hit Q l J = true →
    ∃ b c, l[b]? = some c ∧ J.testBit b = true ∧ Q c.1 c.2 = true := by
  intro l
  induction l with
  | nil => intro J h; exact absurd h (by simp [hit])
  | cons c l ih =>
    intro J h
    have next : hit Q l (Nat.div J 2) = true → ∃ b d, (c :: l)[b]? = some d ∧ J.testBit b = true ∧ Q d.1 d.2 = true := by
      intro h
      obtain ⟨b, d, h1, h2, h3⟩ := ih _ h
      exact ⟨b+1, d, by simpa using h1, by rw [Nat.testBit_succ]; exact h2, h3⟩
    change Bool.rec (motive := fun _ => Bool) (hit Q l (Nat.div J 2))
      (Bool.rec (motive := fun _ => Bool) (hit Q l (Nat.div J 2)) true (Q c.1 c.2)) (bit J 0) = true at h
    cases h0 : bit J 0 with
    | false => rw [h0] at h; exact next h
    | true =>
      rw [h0] at h
      cases h1 : Q c.1 c.2 with
      | false => rw [h1] at h; exact next h
      | true => exact ⟨0, c, by simp, by rw [← bit_eq]; exact h0, h1⟩

theorem pairs_mem : ∀ b < 36, ∃ c, pairs[b]? = some c ∧ c.1 < c.2 ∧ c.2 < 9 := by decide

theorem pairs_get {b : ℕ} {c : ℕ × ℕ} (h : pairs[b]? = some c) : c.1 < c.2 ∧ c.2 < 9 := by
  have hb : b < 36 := by
    by_contra hb
    rw [List.getElem?_eq_none (by simpa [pairs] using hb)] at h; simp at h
  obtain ⟨d, h1, h2⟩ := pairs_mem b hb
  rw [h1, Option.some.injEq] at h
  exact h ▸ h2

theorem log2_le : ∀ v < 192, Nat.log2 (2 ^ (v+1) - 1) = v := by decide +kernel

/-- thinned over the pairs with two colours; `C` has the colours as bits -/
def twoCol (C x y : ℕ) : Bool := Bool.xor (bit C x) (bit C y)

theorem twoCol_eq (C x y : ℕ) : twoCol C x y = (C.testBit x != C.testBit y) := by
  rw [twoCol, bit_eq, bit_eq]

/-- thinned over the pairs of the matrix `H` -/
def inMat (n H x y : ℕ) : Bool := bit H (Nat.add (Nat.mul n x) y)

theorem inMat_eq (n H x y : ℕ) : inMat n H x y = H.testBit (n * x + y) := bit_eq _ _

/-! ### What the check says -/

theorem chk_sound {n A w r E : ℕ} {th : ℕ → ℕ → Bool} {x : ℕ → ℕ} (hn : n ≤ 192) (hx : ∀ j < 9, x j < n)
    (hE : ∀ j < 9, ∀ b < 576, E.testBit (576 * dig r j + b) = (recd n A (x j)).testBit b)
    (h : chk th w r E = true) :
    (∀ j < 8, x j < x (j+1)) ∧
    (∀ s : ℕ → Bool, (∀ j k, j < k → k < 9 → up1 (dig w j) (dig w k) = true → up2 (dig w j) (dig w k) = false →
      (bitRow n A (x j)).testBit (x k) = false → s j = s k) → ∀ j < 9, s j = s 0) ∧
    (∀ s : ℕ → Bool, (∀ j k, j < k → k < 9 → up1 (dig w j) (dig w k) = false → up2 (dig w j) (dig w k) = true →
      (bitRow n A (x j)).testBit (x k) = false → s j = s k) → ∀ j < 9, s j = s 0) ∧
    ∃ j k, j < k ∧ k < 9 ∧ up1 (dig w j) (dig w k) = true ∧ up2 (dig w j) (dig w k) = true ∧
      (bitRow n A (x j)).testBit (x k) = false ∧ th (x j) (x k) = true := by
  have hp : ∀ j < 9, point E (dig r j) = x j := fun j hj => by
    have h1 : (E >>> (576 * dig r j + 384)) &&& (2 ^ 192 - 1) = 2 ^ (x j + 1) - 1 := by
      apply Nat.eq_of_testBit_eq
      intro y
      rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight]
      by_cases hy : y < 192
      · rw [Nat.add_assoc, hE j hj _ (by omega), recd_le hn hy]
        simp [hy]
      · have := hx j hj
        simp [hy, show ¬ y < x j + 1 by omega]
    change Nat.log2 ((E >>> (576 * dig r j + 384)) &&& (2 ^ 192 - 1)) = x j
    rw [h1]; exact log2_le _ (by have := hx j hj; omega)
  have hX : ∀ j < 9, byte (pack (fun j => point E (dig r j)) places) j = x j := fun j hj => by
    have mem : ∀ i ∈ places, i < 9 := by decide
    have get : ∀ i (h : i < 9), places[i]'(h) = i := by decide
    rw [pack_byte _ places (fun i hi => by rw [hp i (mem i hi)]; have := hx i (mem i hi); omega) j hj, get j hj, hp j hj]
  unfold chk at h
  rw [force_eq] at h
  obtain ⟨h0, h⟩ := and_true_of h
  rw [force_eq] at h
  obtain ⟨h1, h⟩ := and_true_of h
  obtain ⟨h2, h3⟩ := and_true_of h
  rw [force_eq] at h1 h2
  set X := pack (fun j => point E (dig r j)) places
  set a := gather (fun j k => bit E (Nat.add (Nat.mul 576 (dig r j)) (byte X k))) pairs with ha
  have hadj : ∀ b c, pairs[b]? = some c → a.testBit b = (bitRow n A (x c.1)).testBit (x c.2) := fun b c hc => by
    obtain ⟨h4, h5⟩ := pairs_get hc
    have := hx c.2 h5
    rw [ha, gather_bit, hc]
    change bit E (576 * dig r c.1 + byte X c.2) = _
    rw [bit_eq, hX _ h5, hE c.1 (by omega) _ (by omega), recd_adj (by omega)]
  refine ⟨fun j hj => ?_, fun s hs => conn_sound h1 s fun b c hc hb => ?_,
    fun s hs => conn_sound h2 s fun b c hc hb => ?_, ?_⟩
  · have := allOf_eq h0 j (by have : ∀ j < 8, j ∈ [0, 1, 2, 3, 4, 5, 6, 7] := by decide
                              exact this j hj)
    have := Nat.le_of_ble_eq_true this
    rw [hX j (by omega), hX (j+1) (by omega)] at this
    exact this
  · obtain ⟨h4, h5⟩ := pairs_get hc
    rw [minus_bit, hadj b c hc, only1, gather_bit, hc] at hb
    simp only [Option.map_some, Option.getD_some, Bool.and_eq_true, Bool.not_eq_true'] at hb
    exact hs c.1 c.2 h4 h5 hb.1.1 hb.1.2 hb.2
  · obtain ⟨h4, h5⟩ := pairs_get hc
    rw [minus_bit, hadj b c hc, only2, gather_bit, hc] at hb
    simp only [Option.map_some, Option.getD_some, Bool.and_eq_true, Bool.not_eq_true'] at hb
    exact hs c.1 c.2 h4 h5 hb.1.2 hb.1.1 hb.2
  · obtain ⟨b, c, hc, hb, hq⟩ := hit_sound _ _ _ h3
    obtain ⟨h4, h5⟩ := pairs_get hc
    rw [minus_bit, hadj b c hc, dbl, gather_bit, hc] at hb
    simp only [Option.map_some, Option.getD_some, Bool.and_eq_true, Bool.not_eq_true'] at hb
    rw [hX _ (by omega), hX _ h5] at hq
    exact ⟨c.1, c.2, h4, h5, hb.1.1, hb.1.2, hb.2, hq⟩

end Row9.Blue
