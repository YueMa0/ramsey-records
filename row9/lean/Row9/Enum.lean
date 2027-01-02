/-
Enumeration of the words of nine relaxed labels whose forced graph has no triangle and no bad pentagram.

The word grows letter by letter.  Matrices with rows and columns `0, ..., 8` are numbers, entry `(B, C)` in the bit
`9*B+C`.  `U` has the entry `(q, k)` if the label of the place `k` followed by the label `q` goes up in neither index;
`A` is the forced graph so far (`B < C`); `Q` has the entry `(B, C)`, `B < C`, if no later place may be joined to both
`B` and `C`: they are joined, or `a < B < C < D` exist with the joined pairs `aC`, `aD`, `BD`.
(The reduction of nine-cliques to label words and their number 1674 are due to J. A. Liu.)
-/
module

public import Row9.Check
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

set_option exponentiation.threshold 4000

@[expose] public section
namespace Row9.Blue

/-- a search tree of numbers -/
inductive WTree : Type
  | nil : WTree
  | node (v : ℕ) (l r : WTree) : WTree

noncomputable def memT (w : ℕ) (t : WTree) : Bool :=
  WTree.rec (motive := fun _ => Bool) false (fun v _ _ il ir => Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) ir il (Nat.ble w v)) true (Nat.beq w v)) t

noncomputable def allT (P : ℕ → Bool) (t : WTree) : Bool :=
  WTree.rec (motive := fun _ => Bool) true (fun v _ _ il ir => Bool.rec (motive := fun _ => Bool) false
    (Bool.rec (motive := fun _ => Bool) false ir il) (P v)) t

def InT (w : ℕ) : WTree → Prop
  | .nil => False
  | .node v l r => w = v ∨ InT w l ∨ InT w r

theorem memT_eq {w : ℕ} : ∀ {t : WTree}, memT w t = true → InT w t := by
  intro t
  induction t with
  | nil => intro h; exact absurd h (by simp [memT])
  | node v l r il ir =>
    intro h
    change Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (memT w r) (memT w l) (Nat.ble w v))
      true (Nat.beq w v) = true at h
    cases h1 : Nat.beq w v with
    | true => exact Or.inl (Nat.eq_of_beq_eq_true h1)
    | false =>
      rw [h1] at h
      cases h2 : Nat.ble w v with
      | true => rw [h2] at h; exact Or.inr (Or.inl (il h))
      | false => rw [h2] at h; exact Or.inr (Or.inr (ir h))

theorem allT_eq {P : ℕ → Bool} {w : ℕ} : ∀ {t : WTree}, allT P t = true → InT w t → P w = true := by
  intro t
  induction t with
  | nil => intro _ h; exact h.elim
  | node v l r il ir =>
    intro h hw
    obtain ⟨h1, h⟩ := and_true_of (a := P v) h
    obtain ⟨h2, h3⟩ := and_true_of (a := allT P l) (b := allT P r) h
    rcases hw with hw | hw | hw
    · rw [hw]; exact h1
    · exact il h2 hw
    · exact ir h3 hw

/-! ### The enumeration -/

noncomputable def forceN (m : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) (f 0) (fun m _ => f (Nat.succ m)) m

/-- the matrix with the entries `(B, C)`, `B` in `f`, `C` in `row` -/
noncomputable def spL (l : List ℕ) (f row : ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun B _ ih => Bool.rec (motive := fun _ => ℕ) ih
    (Nat.lor (Nat.shiftLeft row (Nat.mul 9 B)) ih) (bit f B)) l
noncomputable def sp (f row : ℕ) : ℕ := spL places f row

/-- the pairs `(B, C)` that are closed by a new place joined to `f`: some `a < B` in `f` is joined to `C` -/
noncomputable def bpL (l : List ℕ) (f A : ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun a _ ih => Bool.rec (motive := fun _ => ℕ) ih
    (Nat.lor (forceN (Nat.shiftLeft (Nat.shiftRight f (Nat.succ a)) (Nat.succ a)) fun g =>
      forceN (Nat.land (Nat.shiftRight A (Nat.mul 9 a)) 511) fun row => sp g row) ih) (bit f a)) l

/-- the entries `(B, C)` with `B < C` -/
def UT : ℕ := 0x8060381e0f87e3f9fe

/-- the labels `q'` that follow `q` without going up in one of the indices -/
noncomputable def miss (q : ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun p _ ih => Bool.rec (motive := fun _ => ℕ)
    (Bool.rec (motive := fun _ => ℕ) (Nat.lor (Nat.pow 2 p) ih) ih (up2 q p)) ih (up1 q p)) places

/-- the label with the two indices exchanged -/
def exch (q : ℕ) : ℕ := Nat.add (Nat.mul 3 (Nat.mod q 3)) (Nat.div q 3)

noncomputable def kid (next : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (d U A Q c e q : ℕ) : Bool :=
  force (Nat.land (Nat.shiftRight U (Nat.mul 9 q)) 511) fun f =>
    Nat.rec (motive := fun _ => Bool)
      (next (Nat.succ d) (Nat.lor U (sp (miss q) (Nat.pow 2 d))) (Nat.lor A (sp f (Nat.pow 2 d)))
        (Nat.lor Q (Nat.lor (sp f (Nat.pow 2 d)) (Nat.land (bpL places f A) UT)))
        (Nat.add c (Nat.mul q (Nat.pow 16 d))) (Nat.add e (Nat.mul (exch q) (Nat.pow 16 d))))
      (fun _ _ => true) (Nat.land Q (sp f f))

/-- `m` letters are missing; at the end the word or the exchanged word must be in the table `W` -/
noncomputable def enum (W : WTree) (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    (fun _ _ _ _ c e => Bool.rec (motive := fun _ => Bool) (memT e W) true (memT c W))
    (fun _ ih d U A Q c e => force U fun U => force A fun A => force Q fun Q =>
      allOf (fun q => kid ih d U A Q c e q) places) m

/-! ### Correctness -/

theorem forceN_eq (m : ℕ) (f : ℕ → ℕ) : forceN m f = f m := by cases m <;> rfl

theorem spL_bit {f row b : ℕ} : ∀ l : List ℕ, (spL l f row).testBit b = true →
    ∃ B ∈ l, f.testBit B = true ∧ 9 * B ≤ b ∧ row.testBit (b - 9 * B) = true := by
  intro l
  induction l with
  | nil => intro h; simp [spL] at h
  | cons B l ih =>
    intro h
    have next : (spL l f row).testBit b = true → ∃ B' ∈ B :: l, f.testBit B' = true ∧ 9 * B' ≤ b ∧
        row.testBit (b - 9 * B') = true := fun h => by
      obtain ⟨B', h1, h2⟩ := ih h
      exact ⟨B', List.mem_cons_of_mem _ h1, h2⟩
    change (Bool.rec (motive := fun _ => ℕ) (spL l f row) ((row <<< (9 * B)) ||| spL l f row) (bit f B)).testBit b
      = true at h
    cases h1 : bit f B with
    | false => rw [h1] at h; exact next h
    | true =>
      rw [h1] at h
      simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with h | h
      · exact ⟨B, List.mem_cons_self, by rw [← bit_eq]; exact h1, h.1, h.2⟩
      · exact next h

theorem sp_bit {f row b : ℕ} (hr : row < 512) (h : (sp f row).testBit b = true) :
    b / 9 < 9 ∧ f.testBit (b / 9) = true ∧ row.testBit (b % 9) = true := by
  obtain ⟨B, h1, h2, h3, h4⟩ := spL_bit _ h
  have h5 : b - 9 * B < 9 := by
    by_contra h5
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hr (Nat.pow_le_pow_right (n := 2) (i := 9) (by decide) (by omega)))] at h4
    simp at h4
  have mem : ∀ i ∈ places, i < 9 := by decide
  have := mem B h1
  rw [show b / 9 = B by omega, show b % 9 = b - 9 * B by omega]
  exact ⟨this, h2, h4⟩

theorem bpL_bit {f A b : ℕ} : ∀ l : List ℕ, (bpL l f A).testBit b = true →
    ∃ a, f.testBit a = true ∧ a < b / 9 ∧ f.testBit (b / 9) = true ∧ A.testBit (9 * a + b % 9) = true := by
  intro l
  induction l with
  | nil => intro h; simp [bpL] at h
  | cons a l ih =>
    intro h
    change (Bool.rec (motive := fun _ => ℕ) (bpL l f A) (forceN ((f >>> (a+1)) <<< (a+1)) (fun g =>
      forceN ((A >>> (9 * a)) &&& 511) fun row => sp g row) ||| bpL l f A) (bit f a)).testBit b = true at h
    cases h1 : bit f a with
    | false => rw [h1] at h; exact ih h
    | true =>
      rw [h1] at h
      simp only [forceN_eq, Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h | h
      · obtain ⟨_, h2, h3⟩ := sp_bit (lt_of_le_of_lt Nat.and_le_right (by decide)) h
        rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_shiftRight] at h2
        rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight] at h3
        refine ⟨a, by rw [← bit_eq]; exact h1, by omega, ?_, h3.1⟩
        rw [show b / 9 = a + 1 + (b / 9 - (a+1)) by omega]; exact h2.2
      · exact ih h

theorem UT_bit {b : ℕ} (h : UT.testBit b = true) : b / 9 < b % 9 := by
  by_cases hb : b < 81
  · have : ∀ b < 81, UT.testBit b = true → b / 9 < b % 9 := by decide +kernel
    exact this b hb h
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show UT < 2 ^ 81 by decide +kernel)
      (Nat.pow_le_pow_right (by decide) (by omega)))] at h
    simp at h

theorem miss_bit : ∀ q < 9, ∀ p < 9, (miss q).testBit p = true → up1 q p = false ∧ up2 q p = false := by
  decide +kernel

/-- the two places are joined in the forced graph -/
def Ed (r : ℕ → ℕ) (a b : ℕ) : Prop := up1 (r a) (r b) = false ∧ up2 (r a) (r b) = false

/-- a word of labels whose forced graph has no triangle and no bad pentagram -/
structure Clean (r : ℕ → ℕ) : Prop where
  lt : ∀ j < 9, r j < 9
  tri : ∀ a b c, a < b → b < c → c < 9 → Ed r a b → Ed r a c → Ed r b c → False
  penta : ∀ a b c d e, a < b → b < c → c < d → d < e → e < 9 → Ed r a c → Ed r a d → Ed r b d → Ed r b e →
    Ed r c e → False

/-- the number of the first `d` letters -/
def code (r : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 => code r d + r d * 16 ^ d

structure Inv (r : ℕ → ℕ) (d U A Q c e : ℕ) : Prop where
  hU : ∀ b, U.testBit b = true → b % 9 < d ∧ up1 (r (b % 9)) (b / 9) = false ∧ up2 (r (b % 9)) (b / 9) = false
  hA : ∀ b, A.testBit b = true → b % 9 < d ∧ Ed r (b / 9) (b % 9)
  hQ : ∀ b, Q.testBit b = true → b / 9 < b % 9 ∧ b % 9 < d ∧ (Ed r (b / 9) (b % 9) ∨
    ∃ a D, a < b / 9 ∧ b % 9 < D ∧ D < d ∧ Ed r a (b % 9) ∧ Ed r a D ∧ Ed r (b / 9) D)
  hc : c = code r d
  he : e = code (fun j => exch (r j)) d

theorem two_pow_bit {d i : ℕ} (h : (2 ^ d).testBit i = true) : i = d := by
  rw [Nat.testBit_two_pow, decide_eq_true_eq] at h; exact h.symm

theorem enum_sound {r : ℕ → ℕ} (hr : Clean r) {W : WTree} : ∀ m d U A Q c e, d + m = 9 → Inv r d U A Q c e →
    enum W m d U A Q c e = true → InT (code r 9) W ∨ InT (code (fun j => exch (r j)) 9) W := by
  intro m
  induction m with
  | zero =>
    intro d U A Q c e hd hi h
    have hd : d = 9 := by omega
    subst hd
    change Bool.rec (motive := fun _ => Bool) (memT e W) true (memT c W) = true at h
    rw [← hi.hc, ← hi.he]
    cases h1 : memT c W with
    | true => exact Or.inl (memT_eq h1)
    | false => rw [h1] at h; exact Or.inr (memT_eq h)
  | succ m ih =>
    intro d U A Q c e hd hi h
    change (force U fun U => force A fun A => force Q fun Q =>
      allOf (fun q => kid (enum W m) d U A Q c e q) places) = true at h
    rw [force_eq, force_eq, force_eq] at h
    have hq : r d < 9 := hr.lt d (by omega)
    have mem : ∀ i < 9, i ∈ places := by decide
    have h := allOf_eq h (r d) (mem _ hq)
    change (force ((U >>> (9 * r d)) &&& 511) fun f => Nat.rec (motive := fun _ => Bool)
      (enum W m (d+1) (U ||| sp (miss (r d)) (2 ^ d)) (A ||| sp f (2 ^ d))
        (Q ||| (sp f (2 ^ d) ||| (bpL places f A &&& UT))) (c + r d * 16 ^ d) (e + exch (r d) * 16 ^ d))
      (fun _ _ => true) (Q &&& sp f f)) = true at h
    rw [force_eq] at h
    set f := (U >>> (9 * r d)) &&& 511 with hf
    have f9 : f < 512 := lt_of_le_of_lt Nat.and_le_right (by decide)
    have d9 : 2 ^ d < 512 := lt_of_lt_of_le (Nat.pow_lt_pow_right (a := 2) (by decide) (show d < 9 by omega)) (by decide)
    have fbit : ∀ k, f.testBit k = true → k < d ∧ Ed r k d := fun k hk => by
      have k9 : k < 9 := by
        by_contra k9
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le f9 (Nat.pow_le_pow_right (n := 2) (i := 9) (by decide) (by omega)))] at hk
        simp at hk
      rw [hf, Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight] at hk
      have := hi.hU _ hk.1
      rw [show (9 * r d + k) % 9 = k by omega, show (9 * r d + k) / 9 = r d by omega] at this
      exact this
    rcases hz : Q &&& sp f f with _ | z
    · rw [hz] at h
      refine ih (d+1) _ _ _ _ _ (by omega) ⟨fun b hb => ?_, fun b hb => ?_, fun b hb => ?_, ?_, ?_⟩ h
      · rw [Nat.testBit_or, Bool.or_eq_true] at hb
        rcases hb with hb | hb
        · have := hi.hU b hb
          exact ⟨by omega, this.2⟩
        · obtain ⟨h1, h2, h3⟩ := sp_bit d9 hb
          rw [two_pow_bit h3]
          exact ⟨by omega, miss_bit _ hq _ h1 h2⟩
      · rw [Nat.testBit_or, Bool.or_eq_true] at hb
        rcases hb with hb | hb
        · have := hi.hA b hb
          exact ⟨by omega, this.2⟩
        · obtain ⟨h1, h2, h3⟩ := sp_bit d9 hb
          rw [two_pow_bit h3]
          exact ⟨by omega, (fbit _ h2).2⟩
      · rw [Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true] at hb
        rcases hb with hb | hb | hb
        · obtain ⟨h1, h2, h3⟩ := hi.hQ b hb
          refine ⟨h1, by omega, h3.imp_right ?_⟩
          rintro ⟨a, D, h4, h5, h6, h7⟩
          exact ⟨a, D, h4, h5, by omega, h7⟩
        · obtain ⟨h1, h2, h3⟩ := sp_bit d9 hb
          rw [two_pow_bit h3]
          exact ⟨(fbit _ h2).1, by omega, Or.inl (fbit _ h2).2⟩
        · rw [Nat.testBit_and, Bool.and_eq_true] at hb
          obtain ⟨a, h1, h2, h3, h4⟩ := bpL_bit _ hb.1
          have h5 := hi.hA _ h4
          rw [show (9 * a + b % 9) % 9 = b % 9 by omega, show (9 * a + b % 9) / 9 = a by omega] at h5
          exact ⟨UT_bit hb.2, by omega, Or.inr ⟨a, d, h2, h5.1, by omega, h5.2, (fbit _ h1).2, (fbit _ h3).2⟩⟩
      · rw [hi.hc]; rfl
      · rw [hi.he]; rfl
    · exfalso
      obtain ⟨b, hb⟩ := Nat.exists_testBit_of_ne_zero (show Q &&& sp f f ≠ 0 by rw [hz]; omega)
      rw [Nat.testBit_and, Bool.and_eq_true] at hb
      obtain ⟨h1, h2, h3⟩ := sp_bit f9 hb.2
      obtain ⟨h4, h5, h6⟩ := hi.hQ b hb.1
      obtain ⟨_, e1⟩ := fbit _ h2
      obtain ⟨_, e2⟩ := fbit _ h3
      rcases h6 with h6 | ⟨a, D, h7, h8, h9, e3, e4, e5⟩
      · exact hr.tri _ _ d h4 h5 (by omega) h6 e1 e2
      · exact hr.penta a _ _ D d h7 h4 h8 h9 (by omega) e3 e4 e5 e1 e2

theorem code_lt {r : ℕ → ℕ} : ∀ d, (∀ j < d, r j < 16) → code r d < 16 ^ d := by
  intro d
  induction d with
  | zero => intro _; simp [code]
  | succ d ih =>
    intro h
    have h1 := ih (fun j hj => h j (by omega))
    have h2 : r d * 16 ^ d ≤ 15 * 16 ^ d := Nat.mul_le_mul_right _ (by have := h d (by omega); omega)
    rw [code, pow_succ]
    omega

theorem code_dig {r : ℕ → ℕ} : ∀ d, (∀ j < d, r j < 16) → ∀ j < d, dig (code r d) j = r j := by
  have key : ∀ c j, dig c j = c / 16 ^ j % 16 := fun c j => by
    change (c >>> (4 * j)) &&& (2 ^ 4 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, pow_mul, show 2 ^ 4 = 16 from rfl]
  intro d
  induction d with
  | zero => intro _ j hj; omega
  | succ d ih =>
    intro h j hj
    have h1 := code_lt d (fun j hj => h j (by omega))
    have h2 := h d (by omega)
    rw [key, code]
    by_cases e : j = d
    · subst e
      rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt h1, Nat.zero_add, Nat.mod_eq_of_lt h2]
    · have h3 := ih (fun j hj => h j (by omega)) j (by omega)
      rw [key] at h3
      obtain ⟨k, hk⟩ : ∃ k, d = j + (k + 1) := ⟨d - j - 1, by omega⟩
      rw [show r d * 16 ^ d = (r d * 16 ^ k * 16) * 16 ^ j by rw [hk]; ring, Nat.add_mul_div_right _ _ (by positivity),
        Nat.add_mul_mod_self_right, h3]

end Row9.Blue
